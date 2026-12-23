(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * VersionMonotonicity: Upgrades as a Standing Charter

    A machine's DEPLOYED VERSION only ever moves forward along its
    promoted chain, every move is an event on the evolution ledger
    (Inv 8), and this is a STEP invariant: it holds after every
    append, which is exactly the shape a [maintain] charter states
    and the runtime machine is held to.

    The implementation modelled:
    - MachineVersion.version_number, "auto-incrementing per machine":
      RecordMachineVersion.next_version_number = latest + 1
    - PromotionPipeline.stage_promote -> Ledger.record_promotion_executed:
      the promote event is appended to the per-machine evolution chain
      (LedgerCompleteness.EvolutionLedger, EvolutionEventData with
      evo_from_ver / evo_to_ver)

    Key results (over LedgerCompleteness.EvolutionEventData histories):
    1. deployed_step_monotone: one forward promote never lowers the
       deployed version (the per-step charter invariant:
       holds_when deployed_after >= deployed_before)
    2. deployed_prefix_monotone: along any well-formed history the
       deployed version is non-decreasing over prefixes
    3. promote_strictly_increases: every promote in a well-formed
       history strictly raises the deployed version, and it never
       falls below that version afterwards
    4. deployed_only_by_recorded_promotion (Inv 8): a deployed version
       is the genesis version or the target of a recorded promote event
    5. well_formed_append: appending a forward, contiguous promote
       keeps the history well-formed and cannot lower the deployed
       version (the charter is PRESERVED by every step)
    6. implementation_step_well_formed: the +1 rule the code uses is a
       forward, contiguous step, and it deploys exactly S current
    7. same_head_same_deployed: two valid evolution hash chains with
       the same head hash carry the same deployed version, so the
       version history is tamper-evident through the chain head
       (needs head_determines_chain: under an injective event hash
       whose genesis is fresh, the head hash determines the chain)

    Non-promote phases (propose, verify, approve, publish) carry no
    version transition, so they never move the deployed version: the
    only mover is a recorded promotion.

    Dependencies: Prelude, HashChainSpec, LedgerCompleteness *)

From MashinGov Require Import Prelude.
From MashinGov Require Import HashChainSpec.
From MashinGov Require Import LedgerCompleteness.
Require Import Coq.Lists.List.
Require Import Coq.Arith.PeanoNat.
Require Import Lia.
Import ListNotations.

(* ================================================================= *)
(* The deployed version as a fold over recorded events                *)
(* ================================================================= *)

Definition is_promote (d : EvolutionEventData) : bool :=
  match evo_phase d with
  | EvoPromote => true
  | _ => false
  end.

(** One recorded event moves the deployed version only if it is a
    promotion; every other phase leaves it where it was. *)
Definition step_deployed (cur : Version) (d : EvolutionEventData) : Version :=
  if is_promote d then evo_to_ver d else cur.

Definition deployed_from (cur : Version) (ds : list EvolutionEventData) : Version :=
  fold_left step_deployed ds cur.

(** The deployed version after a history, from the genesis version 0. *)
Definition deployed (ds : list EvolutionEventData) : Version :=
  deployed_from 0 ds.

(* ================================================================= *)
(* Well-formed histories: forward and contiguous promotions           *)
(* ================================================================= *)

(** A promote event is FORWARD and CONTIGUOUS at [cur]: it starts from
    the currently deployed version and strictly raises it. *)
Definition forward_at (cur : Version) (d : EvolutionEventData) : Prop :=
  is_promote d = true -> evo_from_ver d = cur /\ cur < evo_to_ver d.

Fixpoint well_formed_from (cur : Version) (ds : list EvolutionEventData) : Prop :=
  match ds with
  | [] => True
  | d :: rest => forward_at cur d /\ well_formed_from (step_deployed cur d) rest
  end.

Definition well_formed (ds : list EvolutionEventData) : Prop :=
  well_formed_from 0 ds.

(* ================================================================= *)
(* 1. The per-step charter invariant                                  *)
(* ================================================================= *)

Theorem deployed_step_monotone :
  forall cur d, forward_at cur d -> cur <= step_deployed cur d.
Proof.
  intros cur d Hf. unfold step_deployed.
  destruct (is_promote d) eqn:Hp.
  - destruct (Hf Hp) as [_ Hlt]. lia.
  - lia.
Qed.

Lemma deployed_from_monotone :
  forall ds cur, well_formed_from cur ds -> cur <= deployed_from cur ds.
Proof.
  induction ds as [|d rest IH]; intros cur Hwf; unfold deployed_from in *; simpl in *.
  - lia.
  - destruct Hwf as [Hf Hrest].
    apply Nat.le_trans with (m := step_deployed cur d).
    + apply deployed_step_monotone. exact Hf.
    + apply IH. exact Hrest.
Qed.

Lemma well_formed_from_app :
  forall ds1 ds2 cur,
    well_formed_from cur (ds1 ++ ds2) <->
    well_formed_from cur ds1 /\ well_formed_from (deployed_from cur ds1) ds2.
Proof.
  induction ds1 as [|d rest IH]; intros ds2 cur; unfold deployed_from in *; simpl.
  - tauto.
  - rewrite (IH ds2 (step_deployed cur d)). tauto.
Qed.

(* ================================================================= *)
(* 2. Monotone over prefixes                                          *)
(* ================================================================= *)

Theorem deployed_prefix_monotone :
  forall ds1 ds2,
    well_formed (ds1 ++ ds2) -> deployed ds1 <= deployed (ds1 ++ ds2).
Proof.
  intros ds1 ds2 Hwf.
  unfold well_formed in Hwf. apply well_formed_from_app in Hwf.
  destruct Hwf as [_ H2].
  unfold deployed, deployed_from in *. rewrite fold_left_app.
  apply deployed_from_monotone. exact H2.
Qed.

(* ================================================================= *)
(* 3. Every promotion strictly raises the deployed version            *)
(* ================================================================= *)

Theorem promote_strictly_increases :
  forall ds1 d ds2,
    well_formed (ds1 ++ d :: ds2) ->
    is_promote d = true ->
    deployed ds1 < evo_to_ver d /\ evo_to_ver d <= deployed (ds1 ++ d :: ds2).
Proof.
  intros ds1 d ds2 Hwf Hp.
  unfold well_formed in Hwf. apply well_formed_from_app in Hwf.
  destruct Hwf as [_ Hrest]. simpl in Hrest. destruct Hrest as [Hf Hafter].
  destruct (Hf Hp) as [_ Hlt].
  unfold deployed, deployed_from in *. split.
  - exact Hlt.
  - rewrite fold_left_app. simpl.
    unfold step_deployed in *. rewrite Hp in *.
    apply deployed_from_monotone. exact Hafter.
Qed.

(* ================================================================= *)
(* 4. Inv 8: deployed only by a recorded promotion                    *)
(* ================================================================= *)

Lemma deployed_from_source :
  forall ds cur v,
    deployed_from cur ds = v ->
    v = cur \/ exists d, In d ds /\ is_promote d = true /\ evo_to_ver d = v.
Proof.
  induction ds as [|d rest IH]; intros cur v Hv; unfold deployed_from in *; simpl in *.
  - left. symmetry. exact Hv.
  - specialize (IH (step_deployed cur d) v Hv).
    destruct IH as [Heq | [d' [Hin [Hp' Hto]]]].
    + unfold step_deployed in Heq. destruct (is_promote d) eqn:Hp.
      * right. exists d. split; [left; reflexivity | split; [exact Hp | symmetry; exact Heq]].
      * left. exact Heq.
    + right. exists d'. split; [right; exact Hin | split; assumption].
Qed.

Theorem deployed_only_by_recorded_promotion :
  forall ds v,
    deployed ds = v ->
    v = 0 \/ exists d, In d ds /\ is_promote d = true /\ evo_to_ver d = v.
Proof.
  intros ds v Hv. unfold deployed in Hv.
  apply deployed_from_source. exact Hv.
Qed.

(* ================================================================= *)
(* 5. The charter is preserved by every step (the maintain shape)     *)
(* ================================================================= *)

Theorem well_formed_append :
  forall ds d,
    well_formed ds ->
    forward_at (deployed ds) d ->
    well_formed (ds ++ [d]) /\ deployed ds <= deployed (ds ++ [d]).
Proof.
  intros ds d Hwf Hf.
  assert (Hwf' : well_formed (ds ++ [d])).
  { unfold well_formed in *. apply well_formed_from_app.
    split; [exact Hwf |]. simpl. split; [exact Hf | exact I]. }
  split; [exact Hwf' |].
  apply deployed_prefix_monotone. exact Hwf'.
Qed.

(* ================================================================= *)
(* 6. The implementation's step is a well-formed step                 *)
(* ================================================================= *)

(** RecordMachineVersion.next_version_number: latest + 1. *)
Definition impl_promote (cur : Version) (evidence : string) : EvolutionEventData :=
  mk_evo_event EvoPromote cur (S cur) evidence.

Theorem implementation_step_well_formed :
  forall ds ev,
    well_formed ds ->
    well_formed (ds ++ [impl_promote (deployed ds) ev]) /\
    deployed (ds ++ [impl_promote (deployed ds) ev]) = S (deployed ds).
Proof.
  intros ds ev Hwf.
  assert (Hf : forward_at (deployed ds) (impl_promote (deployed ds) ev)).
  { unfold forward_at, impl_promote. simpl. intros _. split; [reflexivity | lia]. }
  destruct (well_formed_append ds _ Hwf Hf) as [Hwf' _].
  split; [exact Hwf' |].
  unfold deployed, deployed_from. rewrite fold_left_app. simpl. reflexivity.
Qed.

(* ================================================================= *)
(* 7. Tamper-evidence lifted to the deployed version                  *)
(* ================================================================= *)

Section TamperEvidentVersions.
  Variable Hash : Type.
  Variable genesis_hash : Hash.
  Variable compute_evo_hash : EvolutionEventData -> Hash -> Hash.

  (** The same injectivity LedgerCompleteness.EvolutionLedger assumes. *)
  Hypothesis evo_hash_injective :
    forall d1 d2 p1 p2,
      compute_evo_hash d1 p1 = compute_evo_hash d2 p2 ->
      d1 = d2 /\ p1 = p2.

  (** The genesis anchor is not the hash of any event. Without this an
      empty chain and a one-event chain could share a head. *)
  Hypothesis genesis_fresh :
    forall d p, compute_evo_hash d p <> genesis_hash.

  Definition EChain := list (ChainEvent Hash EvolutionEventData).

  Definition evalid (c : EChain) (h : Hash) : Prop :=
    chain_valid Hash genesis_hash EvolutionEventData compute_evo_hash c h.

  (** The recorded history: the event data along the chain. *)
  Definition history (c : EChain) : list EvolutionEventData :=
    map (@ce_data Hash EvolutionEventData) c.

  Lemma evalid_nil_head : forall h, evalid nil h -> h = genesis_hash.
  Proof.
    intros h H. unfold evalid in H. inversion H.
    - reflexivity.
    - destruct rest; discriminate.
  Qed.

  Lemma evalid_snoc :
    forall l e h,
      evalid (l ++ e :: nil) h ->
      h = @ce_hash Hash EvolutionEventData e /\
      @ce_hash Hash EvolutionEventData e =
        compute_evo_hash (@ce_data Hash EvolutionEventData e)
                         (@ce_prev_hash Hash EvolutionEventData e) /\
      evalid l (@ce_prev_hash Hash EvolutionEventData e).
  Proof.
    intros l e h H. unfold evalid in *.
    assert (Hlast := H). apply chain_valid_last_correct in Hlast.
    destruct Hlast as [Hh Hwf].
    assert (Hpre := H). apply chain_valid_prefix in Hpre.
    unfold event_well_formed in Hwf.
    split; [exact Hh | split; [exact Hwf | exact Hpre]].
  Qed.

  Theorem head_determines_chain :
    forall c1 c2 h, evalid c1 h -> evalid c2 h -> c1 = c2.
  Proof.
    induction c1 as [|e1 l1 IH] using rev_ind; intros c2 h H1 H2;
      generalize dependent h;
      induction c2 as [|e2 l2 IH2] using rev_ind; intros h H1 H2.
    - (* nil / nil *)
      reflexivity.
    - (* nil / snoc: the snoc head would have to be genesis *)
      apply evalid_nil_head in H1. subst h.
      apply evalid_snoc in H2. destruct H2 as [Hh [Hwf _]].
      exfalso.
      apply (genesis_fresh (@ce_data Hash EvolutionEventData e2)
                           (@ce_prev_hash Hash EvolutionEventData e2)).
      rewrite <- Hwf. symmetry. exact Hh.
    - (* snoc / nil: symmetric *)
      apply evalid_nil_head in H2. subst h.
      apply evalid_snoc in H1. destruct H1 as [Hh1 [Hwf1 _]].
      exfalso.
      apply (genesis_fresh (@ce_data Hash EvolutionEventData e1)
                           (@ce_prev_hash Hash EvolutionEventData e1)).
      rewrite <- Hwf1. symmetry. exact Hh1.
    - (* snoc / snoc: same head, injective hash, so same last event and same prefix *)
      apply evalid_snoc in H1. destruct H1 as [Hh1 [Hwf1 Hpre1]].
      apply evalid_snoc in H2. destruct H2 as [Hh2 [Hwf2 Hpre2]].
      assert (Heq :
        compute_evo_hash (@ce_data Hash EvolutionEventData e1)
                         (@ce_prev_hash Hash EvolutionEventData e1) =
        compute_evo_hash (@ce_data Hash EvolutionEventData e2)
                         (@ce_prev_hash Hash EvolutionEventData e2)).
      { rewrite <- Hwf1, <- Hwf2, <- Hh1, <- Hh2. reflexivity. }
      apply evo_hash_injective in Heq. destruct Heq as [Hd Hp].
      rewrite <- Hp in Hpre2.
      specialize (IH l2 _ Hpre1 Hpre2). subst l2.
      f_equal. f_equal.
      destruct e1 as [d1 p1 h1], e2 as [d2 p2 h2]. simpl in *.
      subst. reflexivity.
  Qed.

  Theorem same_head_same_history :
    forall c1 c2 h, evalid c1 h -> evalid c2 h -> history c1 = history c2.
  Proof.
    intros c1 c2 h H1 H2. rewrite (head_determines_chain c1 c2 h H1 H2). reflexivity.
  Qed.

  Theorem same_head_same_deployed :
    forall c1 c2 h,
      evalid c1 h -> evalid c2 h ->
      deployed (history c1) = deployed (history c2).
  Proof.
    intros c1 c2 h H1 H2. rewrite (same_head_same_history c1 c2 h H1 H2). reflexivity.
  Qed.
End TamperEvidentVersions.
