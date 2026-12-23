(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * AuthorityNonAmplification: Computation Cannot Create Authority

    The law of delegation, as one theorem family:

    > Computation may create computation.
    > It may not create authority.

    A run is modeled as a sequence of authority-relevant events over
    a capability envelope:

    - [AECompute]   pure computation / recursion step
    - [AERefine]    intent refinement (elaborating a delegation)
    - [AECall]      machine call under the caller's ceiling
    - [AEGenerate]  metaprogramming: a generated structure comes
                    into being
    - [AEGrant]     an EXPLICIT governed authority grant

    [auth_step] is the model of the runtime's envelope discipline;
    the connection lemmas at the end anchor it to the proved
    runtime results: [AECall] is definitionally the
    [effective_caps] ceiling of DelegationNonEscalation.v (GAP-228
    runtime), [AEGenerate] preserving the envelope mirrors
    GovernedMetaprogramming.v (generation is not authorization),
    and [AERefine] is the refinement move of the intent calculus
    (lambda_intent Composition: monotone narrowing). The theorems
    here are the EMERGENT global guarantees over arbitrary
    interleavings of those moves:

    1. GRANT-FREE NON-AMPLIFICATION: a run containing no grant
       events can only keep or shrink the envelope.
    2. BOUNDED AMPLIFICATION: any run's final envelope is within
       the initial envelope united with exactly what was granted.
    3. WIDENING IMPLIES GRANT: any capability held at the end but
       not at the start traces to an explicit grant event in the
       run that granted it. Refinement, recursion, calling, and
       generation cannot manufacture mandate.
    4. GRANTS ARE RECEIPTED: the grants of a run form a valid,
       tamper-evident hash chain recording exactly the grants.

    Non-vacuity: [grant_widens_witness] shows authority CAN grow —
    only through a grant. The theorems characterize the ONLY
    widening move; they do not forbid widening.

    Runtime invariants covered: Inv 3 (mediation of the grant
    itself is Governance.v's business; here the grant is the only
    envelope-widening event), Inv 4/6 (grant receipts), and the
    delegation law behind Inv 8.

    Dependencies: Prelude, Directives, Governance, TrustSpec,
                  EffectAlgebra, DelegationNonEscalation *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import EffectAlgebra.
From MashinGov Require Import Safety.
From MashinGov Require Import CapabilityComposition.
From MashinGov Require Import DelegationNonEscalation.

From Coq Require Import List Bool.
Import ListNotations.

(* ================================================================= *)
(* Authority events and the envelope semantics                        *)
(* ================================================================= *)

(** ** Authority-relevant events *)

Inductive AuthEvent :=
  | AECompute
  | AERefine   (spec : CapSet)
  | AECall     (callee : CapSet)
  | AEGenerate
  | AEGrant    (g : CapSet).

(** ** The envelope transition function

    The model of what each event does to the authority envelope.
    Computation and generation leave it unchanged; refinement and
    calling intersect (narrow); ONLY a grant unions (widens). *)

Definition auth_step (A : CapSet) (e : AuthEvent) : CapSet :=
  match e with
  | AECompute     => A
  | AERefine spec => cap_intersection A spec
  | AECall callee => cap_intersection A callee
  | AEGenerate    => A
  | AEGrant g     => cap_union A g
  end.

Fixpoint auth_run (A : CapSet) (es : list AuthEvent) : CapSet :=
  match es with
  | nil => A
  | e :: rest => auth_run (auth_step A e) rest
  end.

Definition is_grant (e : AuthEvent) : bool :=
  match e with AEGrant _ => true | _ => false end.

Definition granted (e : AuthEvent) : CapSet :=
  match e with AEGrant g => g | _ => cap_empty end.

Fixpoint grants_union (es : list AuthEvent) : CapSet :=
  match es with
  | nil => cap_empty
  | e :: rest => cap_union (granted e) (grants_union rest)
  end.

(** The grants of a run, in order. *)
Fixpoint grants_of (es : list AuthEvent) : list CapSet :=
  match es with
  | nil => nil
  | AEGrant g :: rest => g :: grants_of rest
  | _ :: rest => grants_of rest
  end.

(* ================================================================= *)
(* Per-step lemmas                                                     *)
(* ================================================================= *)

(** A non-grant step can only keep or shrink the envelope. *)
Lemma auth_step_non_grant_sub :
  forall A e c,
    is_grant e = false ->
    auth_step A e c = true ->
    A c = true.
Proof.
  intros A e c Hng H.
  destruct e; cbn in *.
  - exact H.
  - try unfold cap_intersection in H. apply andb_prop in H. tauto.
  - try unfold cap_intersection in H. apply andb_prop in H. tauto.
  - exact H.
  - discriminate.
Qed.

(** Any step is bounded by the envelope united with what the step
    granted (nothing, unless it is a grant). *)
Lemma auth_step_bounded :
  forall A e c,
    auth_step A e c = true ->
    orb (A c) (granted e c) = true.
Proof.
  intros A e c H.
  destruct e; cbn in *.
  - rewrite H. reflexivity.
  - try unfold cap_intersection in H. apply andb_prop in H.
    destruct H as [HA _]. rewrite HA. reflexivity.
  - try unfold cap_intersection in H. apply andb_prop in H.
    destruct H as [HA _]. rewrite HA. reflexivity.
  - rewrite H. reflexivity.
  - exact H.
Qed.

(* ================================================================= *)
(* 1. Grant-free non-amplification                                     *)
(* ================================================================= *)

(** A run containing no grant events can only keep or shrink the
    envelope: no amount of computation, refinement, calling, or
    generation manufactures mandate. *)

Theorem grant_free_non_amplification :
  forall es A,
    (forall g, ~ In (AEGrant g) es) ->
    cap_subseteq (auth_run A es) A.
Proof.
  induction es as [| e es IH]; intros A Hng c Hc.
  - exact Hc.
  - cbn in Hc.
    assert (Hstep : auth_step A e c = true).
    { apply (IH (auth_step A e)).
      - intros g Hin. apply (Hng g). right. exact Hin.
      - exact Hc. }
    destruct e; cbn in Hstep.
    + exact Hstep.
    + try unfold cap_intersection in Hstep. apply andb_prop in Hstep. tauto.
    + try unfold cap_intersection in Hstep. apply andb_prop in Hstep. tauto.
    + exact Hstep.
    + exfalso. apply (Hng g). left. reflexivity.
Qed.

(* ================================================================= *)
(* 2. Bounded amplification                                            *)
(* ================================================================= *)

(** Any run's final envelope is within the initial envelope united
    with exactly the union of what was explicitly granted. *)

Theorem authority_bounded_by_grants :
  forall es A,
    cap_subseteq (auth_run A es) (cap_union A (grants_union es)).
Proof.
  induction es as [| e es IH]; intros A c Hc.
  - cbn in Hc. cbn. try unfold cap_union. rewrite Hc. reflexivity.
  - cbn in Hc.
    specialize (IH (auth_step A e) c Hc).
    try unfold cap_union in IH. cbn. try unfold cap_union.
    apply orb_prop in IH.
    destruct IH as [Hstep | Hrest].
    + apply auth_step_bounded in Hstep.
      apply orb_prop in Hstep.
      destruct Hstep as [HA | Hg].
      * rewrite HA. reflexivity.
      * rewrite Hg. cbn. rewrite orb_true_r. reflexivity.
    + rewrite Hrest.
      rewrite orb_true_r. rewrite orb_true_r. reflexivity.
Qed.

(* ================================================================= *)
(* 3. Widening implies grant                                           *)
(* ================================================================= *)

(** THE CHARACTERIZATION. If any capability is held at the end of a
    run that was not held at the start, then the run contains an
    explicit grant event that granted it. The only widening move in
    the entire system is the grant. *)

Theorem widening_implies_grant :
  forall es A c,
    auth_run A es c = true ->
    A c = false ->
    exists g, In (AEGrant g) es /\ g c = true.
Proof.
  induction es as [| e es IH]; intros A c Hend Hstart.
  - cbn in Hend. rewrite Hend in Hstart. discriminate.
  - cbn in Hend.
    destruct (auth_step A e c) eqn:Hs.
    + (* the step already holds c: it must have been a grant *)
      destruct e; cbn in Hs.
      * rewrite Hs in Hstart. discriminate.
      * try unfold cap_intersection in Hs. apply andb_prop in Hs.
        destruct Hs as [HA _]. rewrite HA in Hstart. discriminate.
      * try unfold cap_intersection in Hs. apply andb_prop in Hs.
        destruct Hs as [HA _]. rewrite HA in Hstart. discriminate.
      * rewrite Hs in Hstart. discriminate.
      * try unfold cap_union in Hs. rewrite Hstart in Hs. cbn in Hs.
        exists g. split.
        -- left. reflexivity.
        -- exact Hs.
    + (* the step does not hold c: the widening happened later *)
      destruct (IH (auth_step A e) c Hend Hs) as [g' [Hin Hg]].
      exists g'. split.
      * right. exact Hin.
      * exact Hg.
Qed.

(** Non-vacuity: authority CAN grow — through a grant. The theorems
    characterize the only widening move; they do not forbid it. *)
Lemma grant_widens_witness :
  auth_run cap_empty [AEGrant (cap_singleton CapNetHTTP)] CapNetHTTP = true
  /\ cap_empty CapNetHTTP = false.
Proof. split; reflexivity. Qed.

(* ================================================================= *)
(* Refinement only narrows                                             *)
(* ================================================================= *)

(** A chain of refinements — an AI elaborating a delegated intent
    into ever more specific intents — can only narrow the envelope.
    Special case of grant-free non-amplification, stated in the
    shape used by the intent calculus (lambda_intent Composition:
    monotone narrowing). *)

Definition refine_run (specs : list CapSet) : list AuthEvent :=
  map AERefine specs.

Theorem refinement_only_narrows :
  forall specs A,
    cap_subseteq (auth_run A (refine_run specs)) A.
Proof.
  intros specs A.
  apply grant_free_non_amplification.
  intros g Hin.
  induction specs as [| s specs IH]; cbn in Hin.
  - exact Hin.
  - destruct Hin as [Habs | Hin].
    + discriminate.
    + exact (IH Hin).
Qed.

(* ================================================================= *)
(* Connection lemmas: the model is the runtime's discipline            *)
(* ================================================================= *)

(** A machine call under a non-System/non-Stdlib caller is exactly
    an [AECall] step of this model: the callee's effective
    capabilities (DelegationNonEscalation.v, the GAP-228 runtime
    behavior) are definitionally the intersection ceiling. *)
Lemma call_step_models_delegation :
  forall caller_trust caller_declared callee_declared,
    caller_trust <> System ->
    caller_trust <> Stdlib ->
    effective_caps caller_trust caller_declared callee_declared =
    auth_step (allowed_cap_set caller_trust caller_declared)
              (AECall (allowed_cap_set (trust_min caller_trust Evaluated)
                                       callee_declared)).
Proof.
  intros caller_trust caller_declared callee_declared Hns Hnl.
  destruct caller_trust; try contradiction; reflexivity.
Qed.

(** Generation inherits, never enlarges: an [AEGenerate] step is
    the identity on the envelope. This is the envelope-level form
    of GovernedMetaprogramming.v's discipline (form manipulation is
    pure; inspection grants nothing; materialization is governed):
    code generation is not authority generation. *)
Lemma generation_inherits_authority :
  forall A, auth_step A AEGenerate = A.
Proof. reflexivity. Qed.

(** Computation likewise. *)
Lemma computation_inherits_authority :
  forall A, auth_step A AECompute = A.
Proof. reflexivity. Qed.

(* ================================================================= *)
(* 4. Grants are receipted: the grant chain                            *)
(* ================================================================= *)

(** Every grant of a run is recorded in a hash-chained, tamper-
    evident grant ledger — an authority expansion cannot happen off
    the record. Same abstract hash parameters as HashChainSpec.v /
    LedgerConnection.v. *)

Section GrantReceipts.

  Variable Hash : Type.
  Variable genesis_hash : Hash.
  Variable EventData : Type.
  Variable compute_hash : EventData -> Hash -> Hash.
  Hypothesis hash_injective :
    forall d1 d2 p1 p2,
      compute_hash d1 p1 = compute_hash d2 p2 ->
      d1 = d2 /\ p1 = p2.
  Variable encode_grant : CapSet -> EventData.
  Hypothesis encode_injective :
    forall g1 g2, encode_grant g1 = encode_grant g2 -> g1 = g2.

  Record GrantEntry := mk_grant_entry {
    ge_grant : CapSet;
    ge_data  : EventData;
    ge_prev  : Hash;
    ge_hash  : Hash;
  }.

  Definition grant_entry_well_formed (e : GrantEntry) : Prop :=
    ge_data e = encode_grant (ge_grant e) /\
    ge_hash e = compute_hash (ge_data e) (ge_prev e).

  Fixpoint grant_ledger_aux (prev : Hash) (es : list AuthEvent)
    : list GrantEntry :=
    match es with
    | nil => nil
    | AEGrant g :: rest =>
        let d := encode_grant g in
        let h := compute_hash d prev in
        mk_grant_entry g d prev h :: grant_ledger_aux h rest
    | _ :: rest => grant_ledger_aux prev rest
    end.

  Definition grant_ledger (es : list AuthEvent) : list GrantEntry :=
    grant_ledger_aux genesis_hash es.

  Inductive grant_linked : Hash -> list GrantEntry -> Prop :=
    | GLNil : forall prev, grant_linked prev nil
    | GLCons : forall prev e rest,
        grant_entry_well_formed e ->
        ge_prev e = prev ->
        grant_linked (ge_hash e) rest ->
        grant_linked prev (e :: rest).

  (** The grant ledger of any run is a valid chain. *)
  Lemma grant_ledger_aux_linked :
    forall es prev, grant_linked prev (grant_ledger_aux prev es).
  Proof.
    induction es as [| e es IH]; intros prev.
    - constructor.
    - destruct e; cbn; try apply IH.
      apply GLCons.
      + unfold grant_entry_well_formed. cbn. split; reflexivity.
      + reflexivity.
      + apply IH.
  Qed.

  Theorem grant_ledger_valid :
    forall es, grant_linked genesis_hash (grant_ledger es).
  Proof.
    intros es. apply grant_ledger_aux_linked.
  Qed.

  (** The ledger records exactly the grants of the run, in order. *)
  Lemma grant_ledger_aux_grants :
    forall es prev,
      map ge_grant (grant_ledger_aux prev es) = grants_of es.
  Proof.
    induction es as [| e es IH]; intros prev.
    - reflexivity.
    - destruct e; cbn; try apply IH.
      f_equal. apply IH.
  Qed.

  Theorem grant_ledger_records_grants :
    forall es,
      map ge_grant (grant_ledger es) = grants_of es.
  Proof.
    intros es. apply grant_ledger_aux_grants.
  Qed.

  (** Membership form: a grant occurred in the run iff a ledger
      entry records it. *)
  Lemma grant_in_grants_of :
    forall es g, In (AEGrant g) es <-> In g (grants_of es).
  Proof.
    induction es as [| e es IH]; intros g.
    - cbn. tauto.
    - destruct e; cbn.
      + rewrite <- IH. intuition congruence.
      + rewrite <- IH. intuition congruence.
      + rewrite <- IH. intuition congruence.
      + rewrite <- IH. intuition congruence.
      + rewrite <- IH. intuition congruence.
  Qed.

  Theorem grant_ledger_complete :
    forall es g,
      In (AEGrant g) es <->
      exists entry,
        In entry (grant_ledger es) /\ ge_grant entry = g.
  Proof.
    intros es g.
    rewrite grant_in_grants_of.
    rewrite <- (grant_ledger_records_grants es).
    split.
    - intro Hin. apply in_map_iff in Hin.
      destruct Hin as [entry [Hev Hin]].
      exists entry. split; [exact Hin | exact Hev].
    - intros [entry [Hin Hev]].
      apply in_map_iff. exists entry. split; [exact Hev | exact Hin].
  Qed.

  (** Tamper evidence: forging a different grant into a well-formed
      entry breaks its hash. *)
  Theorem grant_tamper_detected :
    forall (entry : GrantEntry) (g' : CapSet),
      grant_entry_well_formed entry ->
      g' <> ge_grant entry ->
      ge_hash entry <> compute_hash (encode_grant g') (ge_prev entry).
  Proof.
    intros entry g' [Hdata Hhash] Hneq Habs.
    rewrite Hhash in Habs. rewrite Hdata in Habs.
    apply hash_injective in Habs.
    destruct Habs as [Henc _].
    apply encode_injective in Henc.
    symmetry in Henc. contradiction.
  Qed.

  (* =============================================================== *)
  (* The Capstone                                                     *)
  (* =============================================================== *)

  (** ** Authority Non-Amplification (the law of delegation)

      For any run — any interleaving of computation, refinement,
      machine calls, metaprogramming, and grants — simultaneously:

      1. without grants, authority never grows;
      2. with grants, authority is bounded by the initial envelope
         united with exactly what was granted;
      3. any capability held at the end but not at the start traces
         to an explicit grant that granted it;
      4. the grants form a valid, tamper-evident chain recording
         exactly the authority expansions of the run.

      Computation may create computation.
      It may not create authority. *)

  Theorem authority_non_amplification :
    forall (es : list AuthEvent) (A : CapSet),
      ((forall g, ~ In (AEGrant g) es) ->
         cap_subseteq (auth_run A es) A)
      /\ cap_subseteq (auth_run A es) (cap_union A (grants_union es))
      /\ (forall c, auth_run A es c = true -> A c = false ->
            exists g, In (AEGrant g) es /\ g c = true)
      /\ grant_linked genesis_hash (grant_ledger es)
      /\ (forall g, In (AEGrant g) es <->
            exists entry,
              In entry (grant_ledger es) /\ ge_grant entry = g).
  Proof.
    intros es A.
    repeat split.
    - intro Hng. apply grant_free_non_amplification. exact Hng.
    - apply authority_bounded_by_grants.
    - apply widening_implies_grant.
    - apply grant_ledger_valid.
    - intro Hin. apply (proj1 (grant_ledger_complete es g)). exact Hin.
    - intros [entry Hentry].
      apply (proj2 (grant_ledger_complete es g)).
      exists entry. exact Hentry.
  Qed.

End GrantReceipts.

(* ================================================================= *)
(* Summary                                                             *)
(* ================================================================= *)

(** ** Summary

    | Result                          | What It Says                                          |
    |---------------------------------|-------------------------------------------------------|
    | auth_step / auth_run            | Envelope semantics of authority-relevant events       |
    | auth_step_non_grant_sub         | Non-grant steps only keep or shrink the envelope      |
    | grant_free_non_amplification    | Grant-free runs cannot widen authority                |
    | authority_bounded_by_grants     | Final envelope within initial + exactly the grants    |
    | widening_implies_grant          | Any new capability traces to an explicit grant        |
    | grant_widens_witness            | Non-vacuity: grants CAN widen (only grants)           |
    | refinement_only_narrows         | AI refinement chains only narrow the envelope         |
    | call_step_models_delegation     | AECall = effective_caps (DelegationNonEscalation)     |
    | generation_inherits_authority   | AEGenerate is identity (GovernedMetaprogramming)      |
    | grant_ledger_valid              | Grants of a run form a valid hash chain               |
    | grant_ledger_complete           | Ledger records exactly the grants                     |
    | grant_tamper_detected           | Forged grants break the chain                         |
    | authority_non_amplification     | THE CAPSTONE: 1-4 bundled, one law of delegation      |

    Computation may create computation. It may not create authority. *)
