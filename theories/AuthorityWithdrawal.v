(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * AuthorityWithdrawal: the withdrawal half of Law V (GAP-5202)

    Law V says how authority is CONFERRED: computation never creates it, only an explicit,
    recorded grant does (AuthorityNonAmplification), and a delegate holds at most the
    intersection of what its delegator holds (DelegationNonEscalation). This file proves how it is
    WITHDRAWN, over a model of the kernel deciding a record of requests:

    | Theorem                              | What it says                                          |
    |--------------------------------------|-------------------------------------------------------|
    | [withdrawal_is_prompt]               | after a withdrawal at record index n, no directive    |
    |                                      | admitted at any index above n rests on the withdrawn  |
    |                                      | grant (unless an appeal restored it in between)       |
    | [withdrawal_refusal_names_it]        | ...and the next such directive is refused NAMING the  |
    |                                      | withdrawal's record index                             |
    | [recall_reaches_delegates]           | a recall of a conferred authority withdraws every     |
    |                                      | authority delegated from it (over                     |
    |                                      | DelegationNonEscalation's intersection)               |
    | [withdrawal_is_recorded]             | every withdrawal and every appeal is a recorded       |
    |                                      | decision at the index of its request, whatever its    |
    |                                      | verdict (Inv 4), and the record is append-only        |
    | [appeal_never_amplifies]             | an appeal restores at most what was withdrawn (a      |
    |                                      | refinement, never a grant: AuthorityNonAmplification),|
    |                                      | and never undoes a higher authority's withdrawal      |
    | [no_withdrawal_without_authority]    | only the grantor, a grantor of a grant it was         |
    |                                      | delegated from, or the organization can withdraw or   |
    |                                      | restore it                                            |

    THE MODEL. A request is a grant (a principal confers a capability set on a holder, possibly
    delegated from a grant the conferrer holds), a withdrawal request ([WithdrawalVocab]: revoke,
    recall, appeal to restore, appeal to confirm) or a directive (a holder asks to exercise one
    capability under one grant). The kernel ([decide_event]) decides each request over the record
    as it stands, and the record is the requests' decisions in order ([run]). A grant's status is
    a fold over the record ([status]); its effective authority ([eff]) is its own held set
    intersected with its delegator's effective authority, which is how a withdrawal reaches every
    delegate without being copied to them. The withdrawal decision itself is
    [WithdrawalVocab.wd_decide], the function whose graph the runtime decides with.

    Semantics chosen (stated here so it cannot be read as more): withdrawal is PROSPECTIVE. It
    refuses every LATER admission resting on the grant; it does not unsay an admission recorded
    before it, and a directive already admitted and performing is outside this model (the runtime
    re-asks at every admission, so the next directive is the first refused one).

    Dependencies: Prelude, TrustSpec, EffectAlgebra, DelegationNonEscalation,
    AuthorityNonAmplification, WithdrawalVocab. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import EffectAlgebra.
From MashinGov Require Import DelegationNonEscalation.
From MashinGov Require Import AuthorityNonAmplification.
From MashinGov Require Import WithdrawalVocab.

From Coq Require Import List Bool Arith Lia.
Import ListNotations.

(* ================================================================= *)
(* The model: grants, requests, the record                             *)
(* ================================================================= *)

(** Principals and grant identities are numbers; the organization is a distinguished principal
    the kernel is given. *)
Record Grant := mk_grant {
  g_id      : nat;
  g_grantor : nat;
  g_holder  : nat;
  g_caps    : CapSet;
  g_parent  : option nat;   (* the grant this one was delegated from *)
}.

Inductive Request :=
  | RqGrant    (g : Grant)
  | RqWithdraw (k : WRequestKind) (who : nat) (gid : nat) (restore : CapSet)
  | RqDirective (holder : nat) (gid : nat) (c : Capability).

(** Why a directive was refused: the record index of the withdrawal that took its authority away,
    or "not held" (no such grant, the wrong holder, or a capability it never conferred). *)
Inductive RefusalCause := RCWithdrawn (at_ : nat) | RCNotHeld.

Inductive Event :=
  | EvGranted      (g : Grant)
  | EvGrantRefused (g : Grant)
  | EvWithdrawal   (k : WRequestKind) (who : nat) (gid : nat) (st : Standing)
                   (restore : CapSet) (v : WVerdict)
  | EvAdmitted     (holder gid : nat) (c : Capability)
  | EvRefused      (holder gid : nat) (c : Capability) (why : RefusalCause).

(** A grant's status: holding a set, or withdrawn (what it held, the withdrawer's standing, the
    index of the withdrawal). *)
Inductive GStatus :=
  | Holding   (A : CapSet)
  | Withdrawn (was : CapSet) (by_ : Standing) (at_ : nat).

Definition status_caps (s : GStatus) : CapSet :=
  match s with Holding A => A | Withdrawn A _ _ => A end.

(** One event's effect on one grant's status, the event being at record index [i]. A restore is
    [auth_step A (AERefine R)]: AuthorityNonAmplification's refinement move, never its grant. *)
Definition upd (gid i : nat) (s : option GStatus) (e : Event) : option GStatus :=
  match e with
  | EvGranted g =>
      if Nat.eqb (g_id g) gid
      then match s with None => Some (Holding (g_caps g)) | Some _ => s end
      else s
  | EvWithdrawal _ _ g' st R v =>
      if Nat.eqb g' gid then
        match v, s with
        | WVWithdrawn, Some (Holding A) => Some (Withdrawn A st i)
        | WVRestored, Some (Withdrawn A _ _) => Some (Holding (auth_step A (AERefine R)))
        | _, _ => s
        end
      else s
  | _ => s
  end.

Fixpoint status_from (gid i : nat) (s : option GStatus) (l : list Event) : option GStatus :=
  match l with
  | [] => s
  | e :: rest => status_from gid (S i) (upd gid i s e) rest
  end.

Definition status (l : list Event) (gid : nat) : option GStatus := status_from gid 0 None l.

Fixpoint find_grant (l : list Event) (gid : nat) : option Grant :=
  match l with
  | [] => None
  | EvGranted g :: rest => if Nat.eqb (g_id g) gid then Some g else find_grant rest gid
  | _ :: rest => find_grant rest gid
  end.

(** Is [who] the grantor of a grant this one descends from (within [fuel] steps)? *)
Fixpoint upstream (fuel : nat) (l : list Event) (p : option nat) (who : nat) : bool :=
  match fuel with
  | 0 => false
  | S f =>
      match p with
      | None => false
      | Some pid =>
          match find_grant l pid with
          | None => false
          | Some pg => Nat.eqb (g_grantor pg) who || upstream f l (g_parent pg) who
          end
      end
  end.

(** The asker's standing toward a grant, highest first. *)
Definition standing_of (org : nat) (l : list Event) (who gid : nat) : Standing :=
  match find_grant l gid with
  | None => SNone
  | Some g =>
      if Nat.eqb who org then SOrganization
      else if upstream (length l) l (g_parent g) who then SUpstream
      else if Nat.eqb who (g_grantor g) then SGrantor
      else SNone
  end.

Definition grant_state (l : list Event) (gid : nat) : GrantState :=
  match find_grant l gid, status l gid with
  | Some _, Some (Holding _) => GSHeld
  | Some _, Some (Withdrawn _ st _) => GSWithdrawnBy st
  | _, _ => GSUnknown
  end.

(** Effective authority: the grant's held set, intersected with its delegator's effective
    authority (DelegationNonEscalation's ceiling). A withdrawn grant has none. *)
Fixpoint eff (fuel : nat) (l : list Event) (gid : nat) : CapSet :=
  match fuel with
  | 0 => cap_empty
  | S f =>
      match find_grant l gid, status l gid with
      | Some g, Some (Holding A) =>
          match g_parent g with
          | None => A
          | Some p => cap_intersection (eff f l p) A
          end
      | _, _ => cap_empty
      end
  end.

(** The withdrawal a refusal names: the grant's own, else its delegator's, up the chain. *)
Fixpoint withdrawn_cause (fuel : nat) (l : list Event) (gid : nat) : option nat :=
  match fuel with
  | 0 => None
  | S f =>
      match status l gid with
      | Some (Withdrawn _ _ i) => Some i
      | Some (Holding _) =>
          match find_grant l gid with
          | Some g => match g_parent g with Some p => withdrawn_cause f l p | None => None end
          | None => None
          end
      | None => None
      end
  end.

(** THE KERNEL'S DECISION of one request over the record as it stands. *)
Definition decide_event (org : nat) (l : list Event) (rq : Request) : Event :=
  match rq with
  | RqGrant g =>
      match find_grant l (g_id g) with
      | Some _ => EvGrantRefused g
      | None =>
          match g_parent g with
          | None => EvGranted g
          | Some p =>
              match find_grant l p with
              | Some pg =>
                  if Nat.eqb (g_holder pg) (g_grantor g) then EvGranted g else EvGrantRefused g
              | None => EvGrantRefused g
              end
          end
      end
  | RqWithdraw k who gid R =>
      let st := standing_of org l who gid in
      EvWithdrawal k who gid st R (wd_decide k st (grant_state l gid))
  | RqDirective h gid c =>
      let held := match find_grant l gid with
                  | Some g => Nat.eqb (g_holder g) h
                  | None => false
                  end in
      if held && eff (S (length l)) l gid c then EvAdmitted h gid c
      else EvRefused h gid c
             (match withdrawn_cause (S (length l)) l gid with
              | Some i => RCWithdrawn i
              | None => RCNotHeld
              end)
  end.

Definition step (org : nat) (l : list Event) (rq : Request) : list Event :=
  l ++ [decide_event org l rq].

Definition run (org : nat) (rqs : list Request) : list Event := fold_left (step org) rqs [].

(* ================================================================= *)
(* Record lemmas                                                       *)
(* ================================================================= *)

Lemma status_from_app :
  forall gid l1 l2 i s,
    status_from gid i s (l1 ++ l2) = status_from gid (i + length l1) (status_from gid i s l1) l2.
Proof.
  intros gid l1. induction l1 as [| e l1 IH]; intros l2 i s; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. replace (i + S (length l1)) with (S i + length l1) by lia. reflexivity.
Qed.

Lemma status_snoc :
  forall l e gid, status (l ++ [e]) gid = upd gid (length l) (status l gid) e.
Proof. intros. unfold status. rewrite status_from_app. reflexivity. Qed.

Lemma find_grant_snoc :
  forall l e gid,
    find_grant (l ++ [e]) gid =
    match find_grant l gid with
    | Some g => Some g
    | None => match e with
              | EvGranted g => if Nat.eqb (g_id g) gid then Some g else None
              | _ => None
              end
    end.
Proof.
  intros l e gid. induction l as [| a l IH]; simpl.
  - destruct e; reflexivity.
  - destruct a; try exact IH. destruct (Nat.eqb (g_id g) gid); [reflexivity | exact IH].
Qed.

Lemma run_snoc :
  forall org rqs rq, run org (rqs ++ [rq]) = step org (run org rqs) rq.
Proof. intros. unfold run. rewrite fold_left_app. reflexivity. Qed.

Lemma run_length : forall org rqs, length (run org rqs) = length rqs.
Proof.
  intros org rqs. induction rqs as [| rq rqs IH] using rev_ind; [reflexivity |].
  rewrite run_snoc. unfold step. rewrite !app_length. simpl. rewrite IH. reflexivity.
Qed.

Lemma firstn_snoc_self : forall {A} (l : list A) e, firstn (length l) (l ++ [e]) = l.
Proof.
  intros A l e. rewrite firstn_app, firstn_all, Nat.sub_diag. simpl. apply app_nil_r.
Qed.

Lemma firstn_snoc_lt :
  forall {A} (l : list A) e m, m <= length l -> firstn m (l ++ [e]) = firstn m l.
Proof.
  intros A l e m Hm. rewrite firstn_app.
  replace (m - length l) with 0 by lia. simpl. apply app_nil_r.
Qed.

Lemma firstn_S_snoc :
  forall {A} (l : list A) j e, nth_error l j = Some e -> firstn (S j) l = firstn j l ++ [e].
Proof.
  intros A l. induction l as [| a l IH]; intros j e H.
  - destruct j; discriminate H.
  - destruct j as [| j]; simpl in H.
    + injection H as ->. reflexivity.
    + change (a :: firstn (S j) l = a :: (firstn j l ++ [e])). rewrite (IH j e H). reflexivity.
Qed.

(** Every recorded event is the kernel's decision of the request at its index, over the record
    before it: the record says nothing the kernel did not decide. *)
Lemma run_events_decided :
  forall org rqs m ev,
    nth_error (run org rqs) m = Some ev ->
    exists rq, nth_error rqs m = Some rq /\ ev = decide_event org (firstn m (run org rqs)) rq.
Proof.
  intros org rqs. induction rqs as [| x rqs IH] using rev_ind; intros m ev H.
  - destruct m; discriminate H.
  - rewrite run_snoc in *. unfold step in *.
    pose proof (run_length org rqs) as Hlen.
    destruct (Nat.lt_ge_cases m (length (run org rqs))) as [Hlt | Hge].
    + rewrite nth_error_app1 in H by exact Hlt.
      destruct (IH m ev H) as [rq [Hrq Hev]].
      exists rq. split.
      * rewrite nth_error_app1 by lia. exact Hrq.
      * rewrite firstn_snoc_lt by lia. exact Hev.
    + rewrite nth_error_app2 in H by exact Hge.
      destruct (m - length (run org rqs)) as [| d] eqn:Hd; simpl in H;
        [| destruct d; discriminate H].
      injection H as <-.
      assert (m = length (run org rqs)) as -> by lia.
      exists x. split.
      * rewrite nth_error_app2 by lia. rewrite Hlen, Nat.sub_diag. reflexivity.
      * rewrite firstn_snoc_self. reflexivity.
Qed.

(** And conversely: the request at index i is decided at index i. *)
Lemma run_nth :
  forall org rqs i rq,
    nth_error rqs i = Some rq ->
    nth_error (run org rqs) i = Some (decide_event org (firstn i (run org rqs)) rq).
Proof.
  intros org rqs. induction rqs as [| x rqs IH] using rev_ind; intros i rq H.
  - destruct i; discriminate H.
  - rewrite run_snoc. unfold step.
    pose proof (run_length org rqs) as Hlen.
    destruct (Nat.lt_ge_cases i (length rqs)) as [Hlt | Hge].
    + rewrite nth_error_app1 in H by exact Hlt.
      rewrite nth_error_app1 by lia. rewrite firstn_snoc_lt by lia. exact (IH i rq H).
    + rewrite nth_error_app2 in H by exact Hge.
      destruct (i - length rqs) as [| d] eqn:Hd; simpl in H; [| destruct d; discriminate H].
      injection H as <-.
      assert (i = length (run org rqs)) as -> by lia.
      rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. simpl.
      rewrite firstn_snoc_self. reflexivity.
Qed.

(** A withdrawn status was put there by a withdrawal recorded at exactly that index. *)
Lemma status_withdrawn_recorded :
  forall l gid A st i,
    status l gid = Some (Withdrawn A st i) ->
    exists k who R, nth_error l i = Some (EvWithdrawal k who gid st R WVWithdrawn).
Proof.
  intros l gid. induction l as [| e l IH] using rev_ind; intros A st i H.
  - discriminate H.
  - rewrite status_snoc in H.
    assert (Hold : status l gid = Some (Withdrawn A st i) ->
                   exists k who R, nth_error (l ++ [e]) i
                                   = Some (EvWithdrawal k who gid st R WVWithdrawn)).
    { intro Hs. destruct (IH A st i Hs) as [k [who [R Hn]]].
      exists k, who, R. rewrite nth_error_app1; [exact Hn |].
      apply nth_error_Some. rewrite Hn. discriminate. }
    destruct e as [g | g | k who g' st' R v | h g' c | h g' c why]; simpl in H;
      try (apply Hold; exact H).
    + destruct (Nat.eqb (g_id g) gid); [| apply Hold; exact H].
      destruct (status l gid); [apply Hold; exact H | discriminate H].
    + destruct (Nat.eqb g' gid) eqn:Eg; [| apply Hold; exact H].
      apply Nat.eqb_eq in Eg. subst g'.
      destruct v; destruct (status l gid) as [[A0 | A0 st0 i0] |] eqn:Es;
        try (apply Hold; exact H); try discriminate H.
      injection H as <- <- <-.
      exists k, who, R. rewrite nth_error_app2 by lia. rewrite Nat.sub_diag. reflexivity.
Qed.

(** A grant has a status exactly when the record holds its grant event. *)
Lemma status_none_iff :
  forall l gid, status l gid = None <-> find_grant l gid = None.
Proof.
  intros l gid. induction l as [| e l IH] using rev_ind; [split; reflexivity |].
  rewrite status_snoc, find_grant_snoc.
  destruct (status l gid) as [s0 |] eqn:Es; destruct (find_grant l gid) as [g0 |] eqn:Ef.
  - split; intro H; [| discriminate H].
    destruct e as [g | g | k who gx st1 R v | h gx c | h gx c why]; simpl in H;
      try discriminate H.
    + destruct (Nat.eqb (g_id g) gid); discriminate H.
    + destruct (Nat.eqb gx gid); [| discriminate H].
      destruct v; destruct s0; discriminate H.
  - exfalso. assert (Some s0 = None) by (apply IH; reflexivity). discriminate.
  - exfalso. assert (Some g0 = None) by (apply IH; reflexivity). discriminate.
  - destruct e as [g | g | k who gx st1 R v | h gx c | h gx c why]; simpl;
      try (split; reflexivity).
    + destruct (Nat.eqb (g_id g) gid); split; intro H; try discriminate H; reflexivity.
    + destruct (Nat.eqb gx gid); [destruct v |]; split; reflexivity.
Qed.

(** Whatever a grant's status holds, it holds within what the grant CONFERRED: no withdrawal and
    no appeal ever makes a grant hold more than its grant event gave. *)
Lemma status_within_conferred :
  forall l gid s,
    status l gid = Some s ->
    exists g, find_grant l gid = Some g /\ cap_subseteq (status_caps s) (g_caps g).
Proof.
  intros l gid. induction l as [| e l IH] using rev_ind; intros s H.
  - discriminate H.
  - rewrite status_snoc in H. rewrite find_grant_snoc.
    destruct (status l gid) as [s0 |] eqn:Es.
    + destruct (IH s0 eq_refl) as [g [Hf Hsub]]. rewrite Hf. exists g. split; [reflexivity |].
      destruct e as [g1 | g1 | k who gx st1 R v | h gx c | h gx c why]; simpl in H;
        try (injection H as <-; exact Hsub).
      * destruct (Nat.eqb (g_id g1) gid); injection H as <-; exact Hsub.
      * destruct (Nat.eqb gx gid); [| injection H as <-; exact Hsub].
        destruct v; destruct s0 as [A0 | A0 st0 i0]; injection H as <-; try exact Hsub.
        intros c Hc. apply Hsub. simpl.
        exact (auth_step_non_grant_sub A0 (AERefine R) c eq_refl Hc).
    + assert (Hf : find_grant l gid = None) by (apply status_none_iff; exact Es).
      rewrite Hf.
      destruct e as [g1 | g1 | k who gx st1 R v | h gx c | h gx c why]; simpl in H;
        try discriminate H.
      * destruct (Nat.eqb (g_id g1) gid); [| discriminate H].
        injection H as <-. exists g1. split; [reflexivity | apply cap_subseteq_refl].
      * destruct (Nat.eqb gx gid); [destruct v |]; discriminate H.
Qed.

(* ================================================================= *)
(* Effective authority                                                 *)
(* ================================================================= *)

(** A withdrawn grant has no effective authority, at any depth of the chain. *)
Lemma eff_withdrawn_empty :
  forall l p A st i,
    status l p = Some (Withdrawn A st i) -> forall fuel c, eff fuel l p c = false.
Proof.
  intros l p A st i Hs fuel c. destruct fuel as [| f]; [reflexivity |].
  simpl. rewrite Hs. destruct (find_grant l p); reflexivity.
Qed.

(** [descends k l g p]: grant [g] was delegated from [p], directly or through [k - 1] grants. *)
Fixpoint descends (k : nat) (l : list Event) (g p : nat) : Prop :=
  match k with
  | 0 => False
  | S k' =>
      exists gr, find_grant l g = Some gr
                 /\ (g_parent gr = Some p \/ exists q, g_parent gr = Some q /\ descends k' l q p)
  end.

(** The capability-algebra view (DelegationNonEscalation): a delegate's effective authority is
    within its delegator's, by the intersection ceiling. *)
Theorem delegate_within_delegator :
  forall l g gr p f,
    find_grant l g = Some gr -> g_parent gr = Some p ->
    cap_subseteq (eff (S f) l g) (eff f l p).
Proof.
  intros l g gr p f Hf Hp c H. simpl in H. rewrite Hf in H.
  destruct (status l g) as [[A | A st i] |]; try discriminate H.
  rewrite Hp in H. exact (cap_intersection_sub_l (eff f l p) A c H).
Qed.

(** And within what it was conferred: effective authority never exceeds the grant. *)
Theorem eff_within_conferred :
  forall l g gr f, find_grant l g = Some gr -> cap_subseteq (eff f l g) (g_caps gr).
Proof.
  intros l g gr f Hf c H. destruct f as [| f]; [discriminate H |].
  simpl in H. rewrite Hf in H.
  destruct (status l g) as [[A | A st i] |] eqn:Es; try discriminate H.
  destruct (status_within_conferred l g (Holding A) Es) as [gr' [Hf' Hsub]].
  rewrite Hf in Hf'. injection Hf' as <-. apply Hsub.
  destruct (g_parent gr) as [p |]; [exact (cap_intersection_sub_r _ A c H) | exact H].
Qed.

(** A withdrawal of [p] empties the effective authority of every grant delegated from it. *)
Lemma eff_descendant_empty :
  forall l p A st i,
    status l p = Some (Withdrawn A st i) ->
    forall k g, descends k l g p -> forall fuel c, eff fuel l g c = false.
Proof.
  intros l p A st i Hs k. induction k as [| k IH]; intros g Hd fuel c; [destruct Hd |].
  destruct Hd as [gr [Hf Hpar]].
  destruct fuel as [| f]; [reflexivity |].
  simpl. rewrite Hf.
  destruct (status l g) as [[A0 | A0 st0 i0] |]; try reflexivity.
  destruct Hpar as [Hp | [q [Hq Hd]]].
  - rewrite Hp. unfold cap_intersection. rewrite (eff_withdrawn_empty l p A st i Hs f c).
    reflexivity.
  - rewrite Hq. unfold cap_intersection. rewrite (IH q Hd f c). reflexivity.
Qed.

(** The withdrawal a refusal names is a recorded withdrawal. *)
Lemma withdrawn_cause_sound :
  forall f l g j,
    withdrawn_cause f l g = Some j -> exists g' A st, status l g' = Some (Withdrawn A st j).
Proof.
  intro f. induction f as [| f IH]; intros l g j H; [discriminate H |].
  simpl in H. destruct (status l g) as [[A | A st i] |] eqn:Es; try discriminate H.
  - destruct (find_grant l g) as [gr |]; [| discriminate H].
    destruct (g_parent gr) as [p |]; [exact (IH l p j H) | discriminate H].
  - injection H as <-. exists g, A, st. exact Es.
Qed.

(** ...and a delegate of a withdrawn grant has one to name, given the depth. *)
Lemma withdrawn_cause_found :
  forall l p A st i,
    status l p = Some (Withdrawn A st i) ->
    forall k g, descends k l g p -> forall f, k <= f -> exists j, withdrawn_cause (S f) l g = Some j.
Proof.
  intros l p A st i Hs k. induction k as [| k IH]; intros g Hd f Hk; [destruct Hd |].
  destruct Hd as [gr [Hf Hpar]].
  destruct f as [| f]; [lia |].
  change (withdrawn_cause (S (S f)) l g) with
    (match status l g with
     | Some (Withdrawn _ _ i0) => Some i0
     | Some (Holding _) =>
         match find_grant l g with
         | Some g0 => match g_parent g0 with Some p0 => withdrawn_cause (S f) l p0 | None => None end
         | None => None
         end
     | None => None
     end).
  destruct (status l g) as [[A0 | A0 st0 i0] |] eqn:Es.
  - rewrite Hf. destruct Hpar as [Hp | [q [Hq Hd]]].
    + rewrite Hp. exists i. simpl. rewrite Hs. reflexivity.
    + rewrite Hq. apply (IH q Hd f). lia.
  - exists i0. reflexivity.
  - exfalso. apply status_none_iff in Es. rewrite Hf in Es. discriminate Es.
Qed.

(* ================================================================= *)
(* The kernel's step, read back                                        *)
(* ================================================================= *)

Lemma decide_event_admitted :
  forall org P rq h g c,
    decide_event org P rq = EvAdmitted h g c ->
    rq = RqDirective h g c
    /\ eff (S (length P)) P g c = true.
Proof.
  intros org P rq h g c H. destruct rq as [g0 | k0 who0 gid0 R0 | h0 gid0 c0]; simpl in H.
  - destruct (find_grant P (g_id g0)); [discriminate H |].
    destruct (g_parent g0) as [p |]; [| discriminate H].
    destruct (find_grant P p) as [pg |]; [| discriminate H].
    destruct (Nat.eqb (g_holder pg) (g_grantor g0)); discriminate H.
  - discriminate H.
  - destruct (_ && _) eqn:E; [| discriminate H].
    injection H as -> -> ->. split; [reflexivity |].
    apply andb_prop in E. exact (proj2 E).
Qed.

(** A withdrawal recorded as [WVWithdrawn] took a HELD grant to withdrawn, at its own index. *)
Lemma withdrawal_takes_effect :
  forall org rqs n k who g st R,
    nth_error (run org rqs) n = Some (EvWithdrawal k who g st R WVWithdrawn) ->
    exists A, status (firstn n (run org rqs)) g = Some (Holding A)
              /\ status (firstn (S n) (run org rqs)) g = Some (Withdrawn A st n).
Proof.
  intros org rqs n k who g st R H.
  destruct (run_events_decided org rqs n _ H) as [rq [_ Hev]].
  set (P := firstn n (run org rqs)) in *.
  destruct rq as [g0 | k0 who0 gid0 R0 | h0 gid0 c0]; simpl in Hev.
  - destruct (find_grant P (g_id g0)); [discriminate Hev |].
    destruct (g_parent g0) as [p |]; [| discriminate Hev].
    destruct (find_grant P p) as [pg |]; [| discriminate Hev].
    destruct (Nat.eqb (g_holder pg) (g_grantor g0)); discriminate Hev.
  - injection Hev as Hk Hwho Hg Hst HR Hv. subst k0 who0 gid0 R0.
    symmetry in Hv. apply wd_withdrawn_iff in Hv. destruct Hv as [Hgs _].
    unfold grant_state in Hgs.
    destruct (find_grant P g); [| discriminate Hgs].
    destruct (status P g) as [[A | A0 st0 i0] |] eqn:Es; try discriminate Hgs.
    exists A. split; [reflexivity |].
    unfold P. rewrite (firstn_S_snoc _ _ _ H). rewrite status_snoc. fold P.
    rewrite Es. simpl. rewrite Nat.eqb_refl.
    assert (length P = n) as ->.
    { unfold P. apply firstn_length_le. apply Nat.lt_le_incl. apply nth_error_Some.
      rewrite H. discriminate. }
    rewrite Hst. reflexivity.
  - destruct (_ && _); discriminate Hev.
Qed.

(** No appeal restored grant [g] strictly between record indices [n] and [m]. *)
Definition no_restore_between (L : list Event) (n m g : nat) : Prop :=
  forall i k who st R, n < i -> i < m -> nth_error L i <> Some (EvWithdrawal k who g st R WVRestored).

Lemma withdrawn_persists :
  forall L g A st n d,
    status (firstn (S n) L) g = Some (Withdrawn A st n) ->
    S n + d <= length L ->
    no_restore_between L n (S n + d) g ->
    status (firstn (S n + d) L) g = Some (Withdrawn A st n).
Proof.
  intros L g A st n d Hs. induction d as [| d IH]; intros Hlen Hnr.
  - rewrite Nat.add_0_r. exact Hs.
  - assert (Hm : S n + d < length L) by lia.
    destruct (nth_error L (S n + d)) as [e |] eqn:He;
      [| apply nth_error_None in He; lia].
    rewrite Nat.add_succ_r. rewrite (firstn_S_snoc _ _ _ He). rewrite status_snoc.
    rewrite IH by (lia || (intros i k who st1 R Hi1 Hi2; apply Hnr; lia)).
    destruct e as [g1 | g1 | k who gx st1 R v | h gx c | h gx c why]; simpl; try reflexivity.
    + destruct (Nat.eqb (g_id g1) g); reflexivity.
    + destruct (Nat.eqb gx g) eqn:Eg; [| reflexivity].
      apply Nat.eqb_eq in Eg. subst gx.
      destruct v; try reflexivity.
      exfalso. exact (Hnr (S n + d) k who st1 R ltac:(lia) ltac:(lia) He).
Qed.

(* ================================================================= *)
(* 1. withdrawal_is_prompt                                             *)
(* ================================================================= *)

(** After a withdrawal at record index [n], no directive admitted at any index above [n] rests on
    the withdrawn grant (unless a recorded appeal restored it in between). Prompt: the very next
    admission is already refused; nothing waits for a cache, a session or a restart. *)
Theorem withdrawal_is_prompt :
  forall org rqs n m k who g st R h c,
    nth_error (run org rqs) n = Some (EvWithdrawal k who g st R WVWithdrawn) ->
    n < m ->
    no_restore_between (run org rqs) n m g ->
    nth_error (run org rqs) m <> Some (EvAdmitted h g c).
Proof.
  intros org rqs n m k who g st R h c Hw Hnm Hnr Hadm.
  set (L := run org rqs) in *.
  assert (Hm : m < length L) by (apply nth_error_Some; rewrite Hadm; discriminate).
  destruct (withdrawal_takes_effect org rqs n k who g st R Hw) as [A [_ Hs]].
  fold L in Hs.
  pose proof (withdrawn_persists L g A st n (m - S n) Hs ltac:(lia)
                ltac:(intros i k1 w1 s1 R1 Hi1 Hi2; apply Hnr; lia)) as Hp.
  replace (S n + (m - S n)) with m in Hp by lia.
  destruct (run_events_decided org rqs m _ Hadm) as [rq [_ Hev]]. fold L in Hev.
  symmetry in Hev. apply decide_event_admitted in Hev. destruct Hev as [_ He].
  rewrite (eff_withdrawn_empty _ g A st n Hp) in He. discriminate He.
Qed.

(** ...and the next directive resting on it is refused NAMING the withdrawal: the refusal carries
    the record index of the withdrawal that took the authority away. *)
Theorem withdrawal_refusal_names_it :
  forall org rqs n m k who g st R h c,
    nth_error (run org rqs) n = Some (EvWithdrawal k who g st R WVWithdrawn) ->
    n < m ->
    no_restore_between (run org rqs) n m g ->
    nth_error rqs m = Some (RqDirective h g c) ->
    nth_error (run org rqs) m = Some (EvRefused h g c (RCWithdrawn n)).
Proof.
  intros org rqs n m k who g st R h c Hw Hnm Hnr Hrq.
  set (L := run org rqs) in *.
  assert (Hm : m < length L).
  { unfold L. rewrite run_length. apply nth_error_Some. rewrite Hrq. discriminate. }
  destruct (withdrawal_takes_effect org rqs n k who g st R Hw) as [A [_ Hs]].
  fold L in Hs.
  pose proof (withdrawn_persists L g A st n (m - S n) Hs ltac:(lia)
                ltac:(intros i k1 w1 s1 R1 Hi1 Hi2; apply Hnr; lia)) as Hp.
  replace (S n + (m - S n)) with m in Hp by lia.
  unfold L. rewrite (run_nth org rqs m _ Hrq). fold L.
  set (P := firstn m L) in *. cbn [decide_event].
  rewrite (eff_withdrawn_empty P g A st n Hp). rewrite andb_false_r.
  cbn [withdrawn_cause]. rewrite Hp. reflexivity.
Qed.

(* ================================================================= *)
(* 2. recall_reaches_delegates                                         *)
(* ================================================================= *)

(** A recall (or any withdrawal) of a conferred authority withdraws every authority delegated
    from it: after the withdrawal of [p] at index [n], no directive resting on a grant delegated
    from [p] is admitted at any later index. Nothing is copied to the delegates; their authority
    is the intersection with [p]'s (DelegationNonEscalation), so it goes when [p]'s goes. *)
Theorem recall_reaches_delegates :
  forall org rqs n m k who p st R h g c d,
    nth_error (run org rqs) n = Some (EvWithdrawal k who p st R WVWithdrawn) ->
    n < m ->
    no_restore_between (run org rqs) n m p ->
    descends d (firstn m (run org rqs)) g p ->
    nth_error (run org rqs) m <> Some (EvAdmitted h g c).
Proof.
  intros org rqs n m k who p st R h g c d Hw Hnm Hnr Hd Hadm.
  set (L := run org rqs) in *.
  assert (Hm : m < length L) by (apply nth_error_Some; rewrite Hadm; discriminate).
  destruct (withdrawal_takes_effect org rqs n k who p st R Hw) as [A [_ Hs]].
  fold L in Hs.
  pose proof (withdrawn_persists L p A st n (m - S n) Hs ltac:(lia)
                ltac:(intros i k1 w1 s1 R1 Hi1 Hi2; apply Hnr; lia)) as Hp.
  replace (S n + (m - S n)) with m in Hp by lia.
  destruct (run_events_decided org rqs m _ Hadm) as [rq [_ Hev]]. fold L in Hev.
  symmetry in Hev. apply decide_event_admitted in Hev. destruct Hev as [_ He].
  rewrite (eff_descendant_empty _ p A st n Hp d g Hd) in He. discriminate He.
Qed.

(** ...and the delegate's refusal names a recorded withdrawal too (the delegator's, or an
    intermediate delegate's if that was withdrawn as well), for a delegation chain no deeper than
    the record. *)
Theorem recall_refusal_names_a_withdrawal :
  forall org rqs n m k who p st R h g c d,
    nth_error (run org rqs) n = Some (EvWithdrawal k who p st R WVWithdrawn) ->
    n < m ->
    no_restore_between (run org rqs) n m p ->
    descends d (firstn m (run org rqs)) g p ->
    d <= m ->
    nth_error rqs m = Some (RqDirective h g c) ->
    exists j k' who' g' st' R',
      nth_error (run org rqs) m = Some (EvRefused h g c (RCWithdrawn j))
      /\ nth_error (firstn m (run org rqs)) j = Some (EvWithdrawal k' who' g' st' R' WVWithdrawn).
Proof.
  intros org rqs n m k who p st R h g c d Hw Hnm Hnr Hd Hdm Hrq.
  set (L := run org rqs) in *.
  assert (Hm : m < length L).
  { unfold L. rewrite run_length. apply nth_error_Some. rewrite Hrq. discriminate. }
  destruct (withdrawal_takes_effect org rqs n k who p st R Hw) as [A [_ Hs]].
  fold L in Hs.
  pose proof (withdrawn_persists L p A st n (m - S n) Hs ltac:(lia)
                ltac:(intros i k1 w1 s1 R1 Hi1 Hi2; apply Hnr; lia)) as Hp.
  replace (S n + (m - S n)) with m in Hp by lia.
  set (P := firstn m L) in *.
  assert (HlenP : length P = m) by (unfold P; apply firstn_length_le; lia).
  destruct (withdrawn_cause_found P p A st n Hp d g Hd (length P) ltac:(lia)) as [j Hj].
  destruct (withdrawn_cause_sound _ P g j Hj) as [g' [A' [st' Hs']]].
  destruct (status_withdrawn_recorded P g' A' st' j Hs') as [k' [who' [R' Hrec]]].
  exists j, k', who', g', st', R'. split; [| exact Hrec].
  unfold L. rewrite (run_nth org rqs m _ Hrq). fold L. fold P. cbn [decide_event].
  rewrite (eff_descendant_empty P p A st n Hp d g Hd). rewrite andb_false_r.
  rewrite Hj. reflexivity.
Qed.

(* ================================================================= *)
(* 3. withdrawal_is_recorded                                           *)
(* ================================================================= *)

(** Every withdrawal request and every appeal is a recorded decision (Inv 4): the record holds,
    at the request's own index, a withdrawal row naming the kind, the asker, the grant, the
    asker's standing and the verdict, and the verdict is the kernel's [wd_decide] over the record
    before it. Refusals are recorded exactly as withdrawals are. *)
Theorem withdrawal_is_recorded :
  forall org rqs i k who g R,
    nth_error rqs i = Some (RqWithdraw k who g R) ->
    exists st v,
      nth_error (run org rqs) i = Some (EvWithdrawal k who g st R v)
      /\ st = standing_of org (firstn i (run org rqs)) who g
      /\ v = wd_decide k st (grant_state (firstn i (run org rqs)) g).
Proof.
  intros org rqs i k who g R H.
  rewrite (run_nth org rqs i _ H). simpl.
  eexists; eexists. split; [reflexivity | split; reflexivity].
Qed.

(** The record is append-only: deciding more requests never rewrites what is recorded. *)
Theorem record_is_append_only :
  forall org rqs more, exists suffix, run org (rqs ++ more) = run org rqs ++ suffix.
Proof.
  intros org rqs more. induction more as [| x more IH] using rev_ind.
  - exists []. rewrite !app_nil_r. reflexivity.
  - destruct IH as [suffix Hs]. rewrite app_assoc, run_snoc. unfold step. rewrite Hs.
    eexists. rewrite <- app_assoc. reflexivity.
Qed.

(* ================================================================= *)
(* 4. appeal_never_amplifies                                           *)
(* ================================================================= *)

(** One appeal, read as AuthorityNonAmplification reads it: a restore is a refinement of what was
    withdrawn, never a grant. *)
Theorem appeal_is_a_refinement :
  forall A R, cap_subseteq (auth_step A (AERefine R)) A.
Proof. intros A R c H. exact (auth_step_non_grant_sub A (AERefine R) c eq_refl H). Qed.

(** An appeal restores at most what was withdrawn, and never undoes a withdrawal by a principal
    of higher standing than the appellant's: a recorded restore at index [n] found the grant
    withdrawn (holding [A], by standing [w] no higher than the appellant's), and left it holding a
    subset of [A]. *)
Theorem appeal_never_amplifies :
  forall org rqs n k who g st R,
    nth_error (run org rqs) n = Some (EvWithdrawal k who g st R WVRestored) ->
    exists A w j A',
      status (firstn n (run org rqs)) g = Some (Withdrawn A w j)
      /\ status (firstn (S n) (run org rqs)) g = Some (Holding A')
      /\ cap_subseteq A' A
      /\ standing_rank w <= standing_rank st
      /\ k = RKAppealRestore.
Proof.
  intros org rqs n k who g st R H.
  destruct (run_events_decided org rqs n _ H) as [rq [_ Hev]].
  set (P := firstn n (run org rqs)) in *.
  destruct rq as [g0 | k0 who0 gid0 R0 | h0 gid0 c0]; simpl in Hev.
  - destruct (find_grant P (g_id g0)); [discriminate Hev |].
    destruct (g_parent g0) as [p |]; [| discriminate Hev].
    destruct (find_grant P p) as [pg |]; [| discriminate Hev].
    destruct (Nat.eqb (g_holder pg) (g_grantor g0)); discriminate Hev.
  - injection Hev as Hk Hwho Hg Hst HR Hv. subst k0 who0 gid0 R0.
    symmetry in Hv. apply wd_restored_iff in Hv.
    destruct Hv as [Hk [_ [w [Hgs Hw]]]].
    unfold grant_state in Hgs.
    destruct (find_grant P g); [| discriminate Hgs].
    destruct (status P g) as [[A0 | A st0 j] |] eqn:Es; try discriminate Hgs.
    injection Hgs as Hw0. subst w.
    exists A, st0, j, (auth_step A (AERefine R)).
    split; [reflexivity |]. split.
    + unfold P. rewrite (firstn_S_snoc _ _ _ H). rewrite status_snoc. fold P.
      rewrite Es. simpl. rewrite Nat.eqb_refl. reflexivity.
    + split; [apply appeal_is_a_refinement | split; [rewrite Hst; exact Hw | exact Hk]].
  - destruct (_ && _); discriminate Hev.
Qed.

(** Over the whole record: nothing a withdrawal or an appeal does ever leaves a grant holding
    more than its grant event conferred. *)
Theorem withdrawal_and_appeal_never_exceed_the_grant :
  forall org rqs g s,
    status (run org rqs) g = Some s ->
    exists gr, find_grant (run org rqs) g = Some gr /\ cap_subseteq (status_caps s) (g_caps gr).
Proof. intros. apply status_within_conferred. assumption. Qed.

(* ================================================================= *)
(* 5. no_withdrawal_without_authority                                  *)
(* ================================================================= *)

(** Only a principal who could have conferred the authority, or its grantor, can withdraw or
    restore it: the grantor, a grantor of a grant it was delegated from (who conferred a superset:
    [delegate_within_delegator]), or the organization. Anyone else is refused, and the refusal is
    recorded ([withdrawal_is_recorded]). *)
Theorem no_withdrawal_without_authority :
  forall org rqs n k who g st R v,
    nth_error (run org rqs) n = Some (EvWithdrawal k who g st R v) ->
    v = WVWithdrawn \/ v = WVRestored ->
    exists gr,
      find_grant (firstn n (run org rqs)) g = Some gr
      /\ (who = org
          \/ upstream (length (firstn n (run org rqs))) (firstn n (run org rqs)) (g_parent gr) who
             = true
          \/ who = g_grantor gr).
Proof.
  intros org rqs n k who g st R v H Hv.
  destruct (run_events_decided org rqs n _ H) as [rq [_ Hev]].
  set (P := firstn n (run org rqs)) in *.
  destruct rq as [g0 | k0 who0 gid0 R0 | h0 gid0 c0]; simpl in Hev.
  - destruct (find_grant P (g_id g0)); [discriminate Hev |].
    destruct (g_parent g0) as [p |]; [| discriminate Hev].
    destruct (find_grant P p) as [pg |]; [| discriminate Hev].
    destruct (Nat.eqb (g_holder pg) (g_grantor g0)); discriminate Hev.
  - injection Hev as Hk Hwho Hg Hst HR Hvv. subst k0 who0 gid0 R0.
    assert (Hns : st <> SNone).
    { intro E. rewrite E in Hst. destruct (wd_no_standing_changes_nothing k (grant_state P g)) as [N1 N2].
      rewrite Hst in N1, N2. destruct Hv; subst v; [apply N1 | apply N2]; symmetry; exact Hvv. }
    rewrite Hst in Hns. unfold standing_of in Hns.
    destruct (find_grant P g) as [gr |]; [| contradiction].
    exists gr. split; [reflexivity |].
    destruct (Nat.eqb who org) eqn:E1; [left; apply Nat.eqb_eq; exact E1 |].
    destruct (upstream (length P) P (g_parent gr) who) eqn:E2; [right; left; reflexivity |].
    destruct (Nat.eqb who (g_grantor gr)) eqn:E3; [right; right; apply Nat.eqb_eq; exact E3 |].
    contradiction.
  - destruct (_ && _); discriminate Hev.
Qed.

(** A revocation (as opposed to a recall) is the grantor's alone. *)
Theorem revocation_is_the_grantors :
  forall org rqs n who g st R,
    nth_error (run org rqs) n = Some (EvWithdrawal RKRevoke who g st R WVWithdrawn) ->
    st = SGrantor
    /\ exists gr, find_grant (firstn n (run org rqs)) g = Some gr /\ who = g_grantor gr.
Proof.
  intros org rqs n who g st R H.
  destruct (run_events_decided org rqs n _ H) as [rq [_ Hev]].
  set (P := firstn n (run org rqs)) in *.
  destruct rq as [g0 | k0 who0 gid0 R0 | h0 gid0 c0]; simpl in Hev.
  - destruct (find_grant P (g_id g0)); [discriminate Hev |].
    destruct (g_parent g0) as [p |]; [| discriminate Hev].
    destruct (find_grant P p) as [pg |]; [| discriminate Hev].
    destruct (Nat.eqb (g_holder pg) (g_grantor g0)); discriminate Hev.
  - injection Hev as Hk Hwho Hg Hst HR Hvv. subst k0 who0 gid0 R0.
    symmetry in Hvv. apply wd_withdrawn_iff in Hvv.
    destruct Hvv as [_ [[_ Hs] | [Hk2 _]]]; [| discriminate Hk2].
    rewrite Hst. split; [exact Hs |].
    unfold standing_of in Hs.
    destruct (find_grant P g) as [gr |]; [| discriminate Hs].
    exists gr. split; [reflexivity |].
    destruct (Nat.eqb who org); [discriminate Hs |].
    destruct (upstream (length P) P (g_parent gr) who); [discriminate Hs |].
    destruct (Nat.eqb who (g_grantor gr)) eqn:E3; [apply Nat.eqb_eq; exact E3 | discriminate Hs].
  - destruct (_ && _); discriminate Hev.
Qed.

(* ================================================================= *)
(* Non-vacuity                                                         *)
(* ================================================================= *)

(** A witness record (organization = principal 0): principal 10 grants 20 [machine.call] (grant
    1); 20 delegates it to 30 (grant 2); 30's directive under grant 2 is ADMITTED; a stranger
    (99) tries to recall grant 1 and is REFUSED for standing; the organization recalls grant 1;
    30's next directive under grant 2 is REFUSED naming the recall (index 4); the organization's
    appeal restores grant 1; 30's directive is admitted again. *)
Definition witness_caps : CapSet := cap_singleton CapMachineCall.

Definition witness_requests : list Request :=
  [ RqGrant (mk_grant 1 10 20 witness_caps None);
    RqGrant (mk_grant 2 20 30 witness_caps (Some 1));
    RqDirective 30 2 CapMachineCall;
    RqWithdraw RKRecall 99 1 cap_empty;
    RqWithdraw RKRecall 0 1 cap_empty;
    RqDirective 30 2 CapMachineCall;
    RqWithdraw RKAppealRestore 0 1 cap_full;
    RqDirective 30 2 CapMachineCall ].

Definition witness_shape (e : option Event) : nat :=
  match e with
  | Some (EvGranted _) => 1
  | Some (EvAdmitted _ _ _) => 2
  | Some (EvWithdrawal _ _ _ _ _ WVRefusedNoStanding) => 3
  | Some (EvWithdrawal _ _ _ _ _ WVWithdrawn) => 4
  | Some (EvRefused _ _ _ (RCWithdrawn 4)) => 5
  | Some (EvWithdrawal _ _ _ _ _ WVRestored) => 6
  | _ => 0
  end.

Theorem authority_withdrawal_witness :
  map (fun i => witness_shape (nth_error (run 0 witness_requests) i)) (seq 0 8)
  = [1; 1; 2; 3; 4; 5; 6; 2].
Proof. vm_compute. reflexivity. Qed.
