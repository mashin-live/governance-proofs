(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * ComputerFork: the proof obligations of a governed computer fork (computer-fork:12 (a))

    Founder ruling [computer-fork:12] (a), 2026-10-25, accepted with the whole computer-fork
    family (:2 to :12): MODEL FIRST, as ruled for perception on 2026-10-05. The vocabulary is in
    ForkVocab.v and the regions of Directives.v / RuntimeVocab.v that name it; the admission
    decision over the effect mode is [RuntimeVocab.rv_fork_admit]. This file states and proves,
    over the existing modules the ruling names, the obligations of the computer-fork ADR's D11
    (docs/architecture/2026-10-24_ADR_COMPUTER_FORK.md):

    | Obligation                    | Over                                                     |
    |-------------------------------|----------------------------------------------------------|
    | [fork_grants_bounded]         | AuthorityNonAmplification, DelegationNonEscalation,      |
    |                               | CapabilityComposition, ResourceRadius (+ RuntimeVocab)   |
    | [fork_grants_track_parent]    | the same                                                 |
    | [sealed_admits_no_world_effect] | EgressAdmission, RuntimeVocab, TraceSemantics          |
    | [sandboxed_within_radius]     | ResourceRadius (composition with the sandbox)            |
    | [mirrored_perception_complete]| PerceptionMediation, PerceptionCompleteness              |
    | [fork_lineage_verifies]       | HashChainSpec                                            |
    | [merge_only_through_promotion]| PromotionGate (FormalVerificationEvolution)              |

    The first two gate build step 2 of the ADR: no sealed fork ships before both are proved.

    What this file is NOT: it is the model. Nothing here is a runtime fork; the decision is not
    yet extracted to the NIF (that joins with the runtime build step the ruling gates), so every
    claim about a running fork stays "described, not proven" until that step is built and
    executed.

    Dependencies: Prelude, Directives, ForkVocab, TrustSpec, EffectAlgebra, CapabilityComposition,
    DelegationNonEscalation, AuthorityNonAmplification, ResourceRadius, RuntimeVocab. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import ForkVocab.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import EffectAlgebra.
From MashinGov Require Import CapabilityComposition.
From MashinGov Require Import DelegationNonEscalation.
From MashinGov Require Import AuthorityNonAmplification.
From MashinGov Require ResourceRadius.
From MashinGov Require Import RuntimeVocab.
From MashinGov Require Import TraceSemantics.
From MashinGov Require Import PerceptionMediation.
From MashinGov Require Import PerceptionCompleteness.
From MashinGov Require Import HashChainSpec.
From MashinGov Require Import FormalVerificationEvolution.
From MashinGov Require Import PromotionGate.
(* Required, not imported: its [covers] / [covered_by] would shadow the radius vocabulary. *)
From MashinGov Require EgressAdmission.
(* Required, not imported (computer-fork:13 (a)): the fork's model-call spend is bounded by the
   budget admission; qualified so its verdict names stay out of the fork vocabulary. *)
From MashinGov Require BudgetAdmission.

From Coq Require Import List Bool String.
Import ListNotations.
(* PerceptionCompleteness closes string_scope for its own [++]; the fork vocabulary needs it. *)
Open Scope string_scope.

(* ================================================================= *)
(* 1. fork_grants_bounded                                              *)
(* ================================================================= *)

(** ** At the kernel's decision (the string vocabulary the runtime governs)

    For EVERY directive the fork's kernel admits, the parent's kernel, at the same instant and
    over the parent's own grants, radius and ceiling, admits it too. Whatever the mode, the
    narrowing, the sandbox endpoints or the record. *)
Theorem fork_grants_bounded :
  forall mode tl declared radius ceiling narrowing sandbox recorded mocked tag res,
    RuntimeVocab.rv_fork_admit mode tl declared radius ceiling narrowing sandbox
      recorded mocked tag res = FVAdmitted ->
    RuntimeVocab.rv_parent_admits tl declared radius ceiling tag res = true.
Proof.
  intros mode tl declared radius ceiling narrowing sandbox recorded mocked tag res H.
  unfold RuntimeVocab.rv_fork_admit in H. unfold RuntimeVocab.rv_parent_admits.
  destruct (RuntimeVocab.rv_tag_verdict tag) as [cap | |]; [| reflexivity | discriminate H].
  destruct (negb (RuntimeVocab.rv_fork_grant tl declared narrowing cap)); [discriminate H |].
  destruct mode.
  - destruct (fork_sealed_live_tag tag).
    + destruct (RuntimeVocab.rv_radius_allowed tl cap declared radius ceiling res) eqn:E;
        [reflexivity | discriminate H].
    + destruct recorded; [discriminate H |]. destruct mocked; discriminate H.
  - destruct (RuntimeVocab.rv_radius_allowed tl cap declared radius ceiling res) eqn:E;
      [reflexivity | discriminate H].
  - destruct (RuntimeVocab.rv_radius_allowed tl cap declared radius ceiling res) eqn:E;
      [reflexivity | discriminate H].
Qed.

(** Nothing the fork answers for an effect directive, served from the record or a mock or
    withheld included, lies outside the parent's capability gate and the fork's narrowing: only
    a refusal does. A sealed fork cannot replay an answer the parent's grants no longer allow. *)
Theorem fork_answers_within_grants :
  forall mode tl declared radius ceiling narrowing sandbox recorded mocked tag res cap,
    RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap ->
    RuntimeVocab.rv_fork_admit mode tl declared radius ceiling narrowing sandbox
      recorded mocked tag res <> FVRefused ->
    RuntimeVocab.rv_capability_allowed tl cap declared = true
    /\ RuntimeVocab.rv_cap_granted cap narrowing = true.
Proof.
  intros mode tl declared radius ceiling narrowing sandbox recorded mocked tag res cap Ht H.
  unfold RuntimeVocab.rv_fork_admit in H. rewrite Ht in H.
  destruct (RuntimeVocab.rv_fork_grant tl declared narrowing cap) eqn:G.
  - unfold RuntimeVocab.rv_fork_grant in G. apply andb_prop in G. exact G.
  - exfalso. apply H. reflexivity.
Qed.

(** The radius side: for a resource-bearing directive a fork admits, the resource is within the
    parent's EFFECTIVE radius (its declared radius intersected with the tenant ceiling), by
    ResourceRadius's [effective_subset_declared] / [effective_subset_ceiling] reached through the
    parent's decision. *)
Theorem fork_admitted_resource_within_parent_radius :
  forall mode tl declared radius ceiling narrowing sandbox recorded mocked tag cap r,
    RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap ->
    RuntimeVocab.rv_fork_admit mode tl declared radius ceiling narrowing sandbox
      recorded mocked tag (Some r) = FVAdmitted ->
    RuntimeVocab.rv_within_radius radius r = true
    /\ RuntimeVocab.rv_within_radius ceiling r = true.
Proof.
  intros mode tl declared radius ceiling narrowing sandbox recorded mocked tag cap r Ht H.
  pose proof (fork_grants_bounded _ _ _ _ _ _ _ _ _ _ _ H) as Hp.
  unfold RuntimeVocab.rv_parent_admits in Hp. rewrite Ht in Hp.
  unfold RuntimeVocab.rv_radius_allowed, ResourceRadius.capability_allowed_rc in Hp.
  apply andb_prop in Hp. destruct Hp as [_ He].
  split.
  - exact (ResourceRadius.effective_subset_declared string RuntimeVocab.res_covers
             radius ceiling r He).
  - exact (ResourceRadius.effective_subset_ceiling string RuntimeVocab.res_covers
             radius ceiling r He).
Qed.

(** ** In the capability algebra (AuthorityNonAmplification, DelegationNonEscalation,
       CapabilityComposition)

    A fork's envelope is the parent's envelope intersected with the fork's narrowing: the
    capability-loan shape, DelegationNonEscalation's [cap_intersection]. *)
Definition fork_envelope (parent narrowing : CapSet) : CapSet :=
  cap_intersection parent narrowing.

Theorem fork_envelope_within_parent :
  forall parent narrowing, cap_subseteq (fork_envelope parent narrowing) parent.
Proof. intros. apply cap_intersection_sub_l. Qed.

Theorem fork_envelope_within_narrowing :
  forall parent narrowing, cap_subseteq (fork_envelope parent narrowing) narrowing.
Proof. intros. apply cap_intersection_sub_r. Qed.

(** Every program that runs within the fork's envelope runs within the parent's: no directive a
    fork's machine emits exceeds the parent's grants (CapabilityComposition's [within_caps]
    weakened along the intersection). *)
Theorem fork_program_within_parent :
  forall R parent narrowing (t : itree DirectiveE R),
    within_caps (fork_envelope parent narrowing) t -> within_caps parent t.
Proof.
  intros R parent narrowing t H.
  eapply within_caps_weaken; [apply fork_envelope_within_parent | exact H].
Qed.

(** The parent's envelope as the trust-tiered gate computes it (CapabilityComposition's
    [allowed_cap_set]): a fork of a parent at trust [tl] with declared caps never exceeds what
    [tl] and that declaration allow. *)
Theorem fork_within_parent_trust_gate :
  forall tl declared narrowing,
    cap_subseteq (fork_envelope (allowed_cap_set tl declared) narrowing)
                 (allowed_cap_set tl declared).
Proof. intros. apply fork_envelope_within_parent. Qed.

(** A machine a fork CALLS stays within the parent too: its effective caps are within the
    calling fork's (DelegationNonEscalation), and the fork's are within the parent's. *)
Theorem fork_call_within_parent :
  forall caller_trust caller_declared callee_declared narrowing,
    caller_trust <> System ->
    caller_trust <> Stdlib ->
    cap_subseteq
      (cap_intersection (effective_caps caller_trust caller_declared callee_declared) narrowing)
      (allowed_cap_set caller_trust caller_declared).
Proof.
  intros caller_trust caller_declared callee_declared narrowing Hs Hl.
  eapply cap_subseteq_trans.
  - apply cap_intersection_sub_l.
  - apply delegation_non_escalation; assumption.
Qed.

(** The fork's own run (computation, refinement, calls, generation) without a grant never
    exceeds the parent: AuthorityNonAmplification's grant-free non-amplification, started from
    the fork's envelope. *)
Theorem fork_run_within_parent :
  forall parent narrowing es,
    (forall g, ~ In (AEGrant g) es) ->
    cap_subseteq (auth_run (fork_envelope parent narrowing) es) parent.
Proof.
  intros parent narrowing es Hng.
  eapply cap_subseteq_trans.
  - apply grant_free_non_amplification. exact Hng.
  - apply fork_envelope_within_parent.
Qed.

(** And the only way a fork holds a capability its parent does not is an explicit grant in the
    fork's run, which the fork records naming the grantor ([computer-fork:4] (a), the rule of
    [kit-perception-widening-regrant:1]): AuthorityNonAmplification's [widening_implies_grant]. *)
Theorem fork_widening_needs_grant :
  forall parent narrowing es c,
    auth_run (fork_envelope parent narrowing) es c = true ->
    parent c = false ->
    exists g, In (AEGrant g) es /\ g c = true.
Proof.
  intros parent narrowing es c Hend Hp.
  apply (widening_implies_grant es (fork_envelope parent narrowing) c Hend).
  unfold fork_envelope, cap_intersection. rewrite Hp. reflexivity.
Qed.

(** Non-vacuity: a live fork does admit, inside its grants. *)
Theorem fork_grants_bounded_witness :
  RuntimeVocab.rv_fork_admit EMLive Evaluated [ "network" ] (Some [ "api.example.com" ]) None
    [ "network.http" ] [] false false "http_request" (Some "api.example.com") = FVAdmitted.
Proof. reflexivity. Qed.

(* ================================================================= *)
(* 2. fork_grants_track_parent                                         *)
(* ================================================================= *)

(** ** At the kernel's decision

    The fork's decision reads the parent's state AT THE DECISION ([rv_fork_admit] takes the
    parent's trust and grants as arguments; nothing is copied at creation). So once the parent's
    own gate refuses a capability (a revocation), the next directive needing it is refused in
    EVERY fork of that parent: whatever its mode, narrowing, sandbox, record or mocks. *)
Theorem fork_grants_track_parent :
  forall tl declared' tag cap,
    RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap ->
    RuntimeVocab.rv_capability_allowed tl cap declared' = false ->
    forall mode radius ceiling narrowing sandbox recorded mocked res,
      RuntimeVocab.rv_fork_admit mode tl declared' radius ceiling narrowing sandbox
        recorded mocked tag res = FVRefused.
Proof.
  intros tl declared' tag cap Ht Hrev mode radius ceiling narrowing sandbox recorded mocked res.
  unfold RuntimeVocab.rv_fork_admit. rewrite Ht.
  unfold RuntimeVocab.rv_fork_grant. rewrite Hrev. reflexivity.
Qed.

(** The same, stated over a whole population of forks of one parent: a revocation reaches each. *)
Theorem fork_grants_track_parent_every_fork :
  forall tl declared' tag cap
         (forks : list (EffectMode * option (list string) * option (list string)
                        * list string * list string * bool * bool * option string)),
    RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap ->
    RuntimeVocab.rv_capability_allowed tl cap declared' = false ->
    Forall (fun f =>
              match f with
              | (mode, radius, ceiling, narrowing, sandbox, recorded, mocked, res) =>
                  RuntimeVocab.rv_fork_admit mode tl declared' radius ceiling narrowing sandbox
                    recorded mocked tag res = FVRefused
              end) forks.
Proof.
  intros tl declared' tag cap forks Ht Hrev.
  apply Forall_forall.
  intros [[[[[[[mode radius] ceiling] narrowing] sandbox] recorded] mocked] res] _.
  apply (fork_grants_track_parent tl declared' tag cap Ht Hrev).
Qed.

(** Non-vacuity: the witness fork above admits while the parent holds "network", and the same
    fork refuses once the parent's grants no longer contain it. *)
Theorem fork_grants_track_parent_witness :
  RuntimeVocab.rv_fork_admit EMLive Evaluated [] (Some [ "api.example.com" ]) None
    [ "network.http" ] [] false false "http_request" (Some "api.example.com") = FVRefused.
Proof. reflexivity. Qed.

(** ** In the capability algebra

    A fork's envelope is a function of the parent's CURRENT envelope. A revocation in the parent
    (a refinement that drops [c]) removes [c] from every fork; any grant-free run of the parent
    can only shrink every fork. *)
Theorem fork_envelope_tracks_revocation :
  forall parent narrowing spec c,
    spec c = false ->
    fork_envelope (auth_step parent (AERefine spec)) narrowing c = false.
Proof.
  intros parent narrowing spec c Hs.
  unfold fork_envelope. cbn. unfold cap_intersection. rewrite Hs.
  destruct (parent c); reflexivity.
Qed.

Theorem fork_envelope_tracks_parent_run :
  forall parent narrowing es,
    (forall g, ~ In (AEGrant g) es) ->
    cap_subseteq (fork_envelope (auth_run parent es) narrowing) (fork_envelope parent narrowing).
Proof.
  intros parent narrowing es Hng.
  apply cap_intersection_monotone.
  - apply grant_free_non_amplification. exact Hng.
  - apply cap_subseteq_refl.
Qed.

(* ================================================================= *)
(* 3. sealed_admits_no_world_effect                                    *)
(* ================================================================= *)

(** ** The egress wall of a fork, by mode

    The mode is an input of the egress decision too. A sealed fork's wall allows nothing and
    denies [to caller] (every host the wall can read); a sandboxed or live fork keeps the wall
    its declarations and grants give it. *)
Definition fork_egress_wall (mode : EffectMode)
  (allow deny : list EgressAdmission.Pattern)
  : list EgressAdmission.Pattern * list EgressAdmission.Pattern :=
  match mode with
  | EMSealed => ([], [EgressAdmission.PCaller])
  | EMSandboxed | EMLive => (allow, deny)
  end.

(** The sealed wall admits no outbound request, whatever hosts it names: link-local is refused
    first, a request with no readable host is refused as blank, and every other host is covered
    by the deny pattern (EgressAdmission's [egress_blank_denies] and [egress_deny_wins]). *)
Theorem sealed_egress_admits_nothing :
  forall allow deny vs,
    EgressAdmission.egress_admit (fst (fork_egress_wall EMSealed allow deny))
      (snd (fork_egress_wall EMSealed allow deny)) vs <> EgressAdmission.EAllow.
Proof.
  intros allow deny vs. cbn [fork_egress_wall fst snd].
  destruct vs as [| v rest].
  - rewrite EgressAdmission.egress_blank_denies; [discriminate | right; discriminate].
  - destruct (existsb (fun w => EgressAdmission.is_link_local (snd w)) (v :: rest)) eqn:LL.
    + rewrite EgressAdmission.egress_link_local_denies by exact LL. discriminate.
    + apply (EgressAdmission.egress_deny_wins [] [EgressAdmission.PCaller] (v :: rest) v).
      * left. reflexivity.
      * cbn in LL. apply orb_false_iff in LL. destruct LL as [Hv _].
        unfold EgressAdmission.covered_by. cbn.
        destruct (snd v); [reflexivity | reflexivity | discriminate Hv | reflexivity].
Qed.

(** ** THE THEOREM, over the four-way answer ([computer-fork:13] (a), [computer-fork:14] (a))

    With effect mode sealed, the fork's admission answers every EFFECT directive (one that
    requires a capability) that is not a live class of a sealed fork in exactly one of FOUR ways:
    from the record, from a declared mock, by withholding it, or by refusing it; none of those
    reaches the world. Within the fork's grants it is exactly the first three, in that order of
    preference, and with no recorded answer and no declared mock it WITHHOLDS: a sealed fork
    never invents a success. Outside the fork's grants it is REFUSED, never withheld: a grant
    violation is a governance refusal, not hidden in the fork's record as a withheld effect
    ([sealed_out_of_grant_refused_and_recorded] below shows the refusal is a recorded deny). Its
    egress wall admits no host and its radius admits no resource. The live classes (the model
    call) are the subject of [sealed_live_class_is_advice]. *)
Theorem sealed_admits_no_world_effect :
  forall tl declared radius ceiling narrowing sandbox recorded mocked tag res cap,
    RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap ->
    fork_sealed_live_tag tag = false ->
    let v := RuntimeVocab.rv_fork_admit EMSealed tl declared radius ceiling narrowing sandbox
               recorded mocked tag res in
    fork_verdict_reaches_world v = false
    /\ (v = FVServedFromRecord \/ v = FVServedFromMock \/ v = FVWithheld \/ v = FVRefused)
    /\ (RuntimeVocab.rv_fork_grant tl declared narrowing cap = true ->
        v = (if recorded then FVServedFromRecord
             else if mocked then FVServedFromMock else FVWithheld))
    /\ (RuntimeVocab.rv_fork_grant tl declared narrowing cap = false -> v = FVRefused)
    /\ (forall allow deny vs,
          EgressAdmission.egress_admit (fst (fork_egress_wall EMSealed allow deny))
            (snd (fork_egress_wall EMSealed allow deny)) vs <> EgressAdmission.EAllow)
    /\ (forall r, RuntimeVocab.rv_within_radius
                    (RuntimeVocab.rv_fork_mode_radius EMSealed sandbox) r = false).
Proof.
  intros tl declared radius ceiling narrowing sandbox recorded mocked tag res cap Ht Hl v.
  unfold v, RuntimeVocab.rv_fork_admit. rewrite Ht, Hl.
  split; [| split; [| split; [| split; [| split]]]].
  - destruct (negb (RuntimeVocab.rv_fork_grant tl declared narrowing cap)); [reflexivity |].
    destruct recorded; [reflexivity |]. destruct mocked; reflexivity.
  - destruct (negb (RuntimeVocab.rv_fork_grant tl declared narrowing cap));
      [right; right; right; reflexivity |].
    destruct recorded; [left; reflexivity |].
    destruct mocked; [right; left | right; right; left]; reflexivity.
  - intros G. rewrite G. reflexivity.
  - intros G. rewrite G. reflexivity.
  - apply sealed_egress_admits_nothing.
  - intros r. apply RuntimeVocab.rv_fork_sealed_radius_empty.
Qed.

(** The literal D11 form: for every effect directive inside its grants, a sealed fork's
    admission returns only served-from-record, served-from-mock or withheld. *)
Corollary sealed_answers_only_from_record_mock_or_withheld :
  forall tl declared radius ceiling narrowing sandbox recorded mocked tag res cap,
    RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap ->
    fork_sealed_live_tag tag = false ->
    RuntimeVocab.rv_fork_grant tl declared narrowing cap = true ->
    let v := RuntimeVocab.rv_fork_admit EMSealed tl declared radius ceiling narrowing sandbox
               recorded mocked tag res in
    v = FVServedFromRecord \/ v = FVServedFromMock \/ v = FVWithheld.
Proof.
  intros tl declared radius ceiling narrowing sandbox recorded mocked tag res cap Ht Hl G v.
  destruct (sealed_admits_no_world_effect tl declared radius ceiling narrowing sandbox
              recorded mocked tag res cap Ht Hl) as [_ [_ [Hg _]]].
  unfold v. rewrite (Hg G).
  destruct recorded; [left; reflexivity |]. destruct mocked; [right; left | right; right]; reflexivity.
Qed.

(** ** In the trace semantics

    One fork decision projects onto the trace vocabulary of TraceSemantics.v: an admitted effect
    is a passing governance check followed by its I/O event; every other verdict is a recorded
    non-passing check and no I/O. *)
Definition fork_decision_trace (tag : string) (v : ForkVerdict) : list TraceEvent :=
  match v with
  | FVAdmitted => [TE_GovCheck PermissionCheck true; TE_IO tag]
  | _ => [TE_GovCheck PermissionCheck false]
  end.

Definition fork_run_trace (decisions : list (string * ForkVerdict)) : list TraceEvent :=
  flat_map (fun d => fork_decision_trace (fst d) (snd d)) decisions.

(** Every fork run's projected trace is well governed: no I/O without its passing check
    immediately before it ([TraceSemantics.trace_governed]). *)
Theorem fork_run_trace_governed :
  forall decisions seen, trace_governed seen (fork_run_trace decisions).
Proof.
  induction decisions as [| [tag v] rest IH]; intros seen.
  - exact I.
  - unfold fork_run_trace. cbn [flat_map fst snd].
    destruct v; cbn; try apply IH; split; [reflexivity | apply IH].
Qed.

(** A sealed fork's run, over effect directives that are not live classes, has NO I/O event in
    its trace. *)
Theorem sealed_fork_trace_has_no_io :
  forall tl declared radius ceiling narrowing sandbox
         (steps : list (string * option string * bool * bool)),
    Forall (fun s => match s with
                     | (tag, _, _, _) =>
                         (exists cap,
                            RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap)
                         /\ fork_sealed_live_tag tag = false
                     end) steps ->
    forall e,
      In e (fork_run_trace
              (map (fun s => match s with
                             | (tag, res, recorded, mocked) =>
                                 (tag, RuntimeVocab.rv_fork_admit EMSealed tl declared radius
                                         ceiling narrowing sandbox recorded mocked tag res)
                             end) steps)) ->
      is_io_event e = false.
Proof.
  intros tl declared radius ceiling narrowing sandbox steps Hall e Hin.
  unfold fork_run_trace in Hin. apply in_flat_map in Hin.
  destruct Hin as [d [Hd He]]. apply in_map_iff in Hd.
  destruct Hd as [[[[tag res] recorded] mocked] [Hdef Hs]].
  rewrite Forall_forall in Hall. destruct (Hall _ Hs) as [[cap Ht] Hl].
  subst d. cbn [fst snd] in He.
  destruct (sealed_admits_no_world_effect tl declared radius ceiling narrowing sandbox
              recorded mocked tag res cap Ht Hl) as [Hw _].
  destruct (RuntimeVocab.rv_fork_admit EMSealed tl declared radius ceiling narrowing sandbox
              recorded mocked tag res);
    try discriminate Hw;
    cbn in He; destruct He as [<- | []]; reflexivity.
Qed.

(** Non-vacuity: with no recorded answer and no mock, a sealed fork withholds a request it is
    granted; with a mock, it answers from the mock; a live fork with the same grants admits it. *)
Theorem sealed_admits_no_world_effect_witness :
  RuntimeVocab.rv_fork_admit EMSealed Evaluated [ "network" ] (Some [ "api.example.com" ]) None
    [ "network.http" ] [] false false "http_request" (Some "api.example.com") = FVWithheld
  /\ RuntimeVocab.rv_fork_admit EMSealed Evaluated [ "network" ] (Some [ "api.example.com" ]) None
       [ "network.http" ] [] false true "http_request" (Some "api.example.com") = FVServedFromMock
  /\ RuntimeVocab.rv_fork_admit EMLive Evaluated [ "network" ] (Some [ "api.example.com" ]) None
       [ "network.http" ] [] false false "http_request" (Some "api.example.com") = FVAdmitted.
Proof. repeat split; reflexivity. Qed.

(** ** The refused answer is recorded ([computer-fork:14] (a))

    An out-of-grant directive in a sealed fork, whatever its class (a live class included), is
    REFUSED, and its decision projects onto the trace as a recorded non-passing governance check
    with no I/O: the recorded deny. It is never the withheld-by-mode answer, which is reserved
    for directives the fork's grants allow. *)
Theorem sealed_out_of_grant_refused_and_recorded :
  forall tl declared radius ceiling narrowing sandbox recorded mocked tag res cap,
    RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap ->
    RuntimeVocab.rv_fork_grant tl declared narrowing cap = false ->
    let v := RuntimeVocab.rv_fork_admit EMSealed tl declared radius ceiling narrowing sandbox
               recorded mocked tag res in
    v = FVRefused
    /\ v <> FVWithheld
    /\ fork_decision_trace tag v = [TE_GovCheck PermissionCheck false].
Proof.
  intros tl declared radius ceiling narrowing sandbox recorded mocked tag res cap Ht G v.
  assert (Hv : v = FVRefused).
  { unfold v, RuntimeVocab.rv_fork_admit. rewrite Ht, G. reflexivity. }
  rewrite Hv. split; [reflexivity | split; [discriminate | reflexivity]].
Qed.

(** ** The live classes: the model call is advice ([computer-fork:13] (a))

    A live class of a sealed fork is a model call ([RuntimeVocab.rv_fork_sealed_live_tags_are_model_calls]).
    A sealed fork answers it only by admitting it or refusing it; it is admitted only inside the
    fork's grants and only where the PARENT's own radius-aware gate admits it at the same instant
    ([fork_grants_bounded] covers it), and outside the grants it is refused like any directive.
    For a call with no resource argument that gate is the grant alone. *)
Theorem sealed_live_class_is_advice :
  forall tl declared radius ceiling narrowing sandbox recorded mocked tag res cap,
    RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap ->
    fork_sealed_live_tag tag = true ->
    let v := RuntimeVocab.rv_fork_admit EMSealed tl declared radius ceiling narrowing sandbox
               recorded mocked tag res in
    cap = "model"
    /\ (v = FVAdmitted \/ v = FVRefused)
    /\ (v = FVAdmitted ->
        RuntimeVocab.rv_fork_grant tl declared narrowing cap = true
        /\ RuntimeVocab.rv_parent_admits tl declared radius ceiling tag res = true)
    /\ (res = None -> RuntimeVocab.rv_fork_grant tl declared narrowing cap = true ->
        RuntimeVocab.rv_capability_allowed tl cap declared = true -> v = FVAdmitted).
Proof.
  intros tl declared radius ceiling narrowing sandbox recorded mocked tag res cap Ht Hl v.
  assert (Hcap : cap = "model").
  { apply fork_sealed_live_tag_iff in Hl.
    pose proof (RuntimeVocab.rv_fork_sealed_live_tags_are_model_calls tag Hl) as Hm.
    rewrite Ht in Hm. congruence. }
  split; [exact Hcap |].
  split; [| split].
  - unfold v, RuntimeVocab.rv_fork_admit. rewrite Ht, Hl.
    destruct (negb (RuntimeVocab.rv_fork_grant tl declared narrowing cap)); [right; reflexivity |].
    destruct (RuntimeVocab.rv_radius_allowed tl cap declared radius ceiling res);
      [left | right]; reflexivity.
  - intros Hv. split.
    + unfold v, RuntimeVocab.rv_fork_admit in Hv. rewrite Ht in Hv.
      destruct (RuntimeVocab.rv_fork_grant tl declared narrowing cap); [reflexivity | discriminate Hv].
    + exact (fork_grants_bounded _ _ _ _ _ _ _ _ _ _ _ Hv).
  - intros Hr G Ha. subst res. unfold v, RuntimeVocab.rv_fork_admit. rewrite Ht, Hl, G.
    cbn [negb]. unfold RuntimeVocab.rv_radius_allowed, ResourceRadius.capability_allowed_rc.
    unfold RuntimeVocab.rv_capability_allowed in Ha. rewrite Ha. reflexivity.
Qed.

(** The model call's spend is metered to the fork and bounded by the fork's budget: an admitted
    live-class call is then admitted by BudgetAdmission against the tightest of the fork's own
    limit and the slice of the parent's budget the fork holds (D3), and in the halting form every
    such call fits inside each. *)
Definition fork_live_class_metered (v : ForkVerdict) (fork_spent reserve : nat)
  (fork_limit parent_slice : option nat) : ForkVerdict :=
  match v with
  | FVAdmitted =>
      match BudgetAdmission.budget_admit fork_spent reserve
              (BudgetAdmission.effective_limit [fork_limit; parent_slice]) BudgetAdmission.Halt with
      | BudgetAdmission.BAllow => FVAdmitted
      | _ => FVRefused
      end
  | other => other
  end.

Theorem sealed_live_class_spend_bounded :
  forall v s r fl ps,
    fork_live_class_metered v s r fl ps = FVAdmitted ->
    v = FVAdmitted
    /\ (forall l, fl = Some l -> s + r <= l)
    /\ (forall l, ps = Some l -> s + r <= l).
Proof.
  intros v s r fl ps H. unfold fork_live_class_metered in H.
  destruct v; try discriminate H.
  destruct (BudgetAdmission.budget_admit s r
              (BudgetAdmission.effective_limit [fl; ps]) BudgetAdmission.Halt) eqn:B;
    try discriminate H.
  split; [reflexivity | split]; intros l Hl; subst.
  - pose proof (BudgetAdmission.budget_effective_limit_narrows s r _ l B (or_introl eq_refl)) as N.
    apply BudgetAdmission.budget_admit_iff in N.
    destruct N as [N | [n [Hn Hle]]]; [discriminate N | injection Hn as <-; exact Hle].
  - pose proof (BudgetAdmission.budget_effective_limit_narrows s r _ l B
                  (or_intror (or_introl eq_refl))) as N.
    apply BudgetAdmission.budget_admit_iff in N.
    destruct N as [N | [n [Hn Hle]]]; [discriminate N | injection Hn as <-; exact Hle].
Qed.

(** Non-vacuity: a sealed fork granted the model performs the model call live (no record and no
    mock needed), meters it within its budget and refuses it past the budget; refuses the model
    call outside its grants; and still withholds a granted network request. *)
Theorem sealed_live_class_witness :
  RuntimeVocab.rv_fork_admit EMSealed Evaluated [ "model"; "network" ] None None
    [ "model"; "network.http" ] [] false false "llm_call" None = FVAdmitted
  /\ fork_live_class_metered FVAdmitted 900 100 (Some 1000) (Some 5000) = FVAdmitted
  /\ fork_live_class_metered FVAdmitted 950 100 (Some 1000) (Some 5000) = FVRefused
  /\ RuntimeVocab.rv_fork_admit EMSealed Evaluated [ "model"; "network" ] None None
       [ "network.http" ] [] false false "llm_call" None = FVRefused
  /\ RuntimeVocab.rv_fork_admit EMSealed Evaluated [ "model"; "network" ] None None
       [ "model"; "network.http" ] [] false false "http_request" (Some "api.example.com")
       = FVWithheld.
Proof. repeat split; reflexivity. Qed.

(* ================================================================= *)
(* 4. sandboxed_within_radius                                          *)
(* ================================================================= *)

(** For every resource-bearing effect directive a SANDBOXED fork admits, the resource is a
    member of the sandbox radius the person named: some named endpoint covers it. It is an
    instance of ResourceRadius's radius theorems with the sandbox as one more contributor: the
    admitted resource is within the composition of the parent's radius, the tenant ceiling and
    the sandbox, hence within each ([composed_subset_each]). *)
Theorem sandboxed_within_radius :
  forall tl declared radius ceiling narrowing sandbox recorded mocked tag cap r,
    RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap ->
    RuntimeVocab.rv_fork_admit EMSandboxed tl declared radius ceiling narrowing sandbox
      recorded mocked tag (Some r) = FVAdmitted ->
    (exists p, In p sandbox /\ RuntimeVocab.res_covers p r = true)
    /\ RuntimeVocab.rv_composed_radius_allows [radius; ceiling; Some sandbox] r = true.
Proof.
  intros tl declared radius ceiling narrowing sandbox recorded mocked tag cap r Ht H.
  assert (Hboth := fork_admitted_resource_within_parent_radius _ _ _ _ _ _ _ _ _ _ _ _ Ht H).
  destruct Hboth as [Hr Hc].
  unfold RuntimeVocab.rv_fork_admit in H. rewrite Ht in H.
  destruct (negb (RuntimeVocab.rv_fork_grant tl declared narrowing cap)); [discriminate H |].
  destruct (andb (RuntimeVocab.rv_radius_allowed tl cap declared radius ceiling (Some r))
                 (RuntimeVocab.rv_within_radius (RuntimeVocab.rv_fork_mode_radius EMSandboxed sandbox) r))
    eqn:E; [| discriminate H].
  apply andb_prop in E. destruct E as [_ Hs].
  cbn [RuntimeVocab.rv_fork_mode_radius] in Hs.
  unfold RuntimeVocab.rv_within_radius, ResourceRadius.within_radius,
    ResourceRadius.radius_allows in Hs.
  split.
  - apply existsb_exists in Hs. exact Hs.
  - unfold RuntimeVocab.rv_composed_radius_allows, ResourceRadius.composed_radius_allows.
    cbn [forallb].
    unfold RuntimeVocab.rv_within_radius in Hr, Hc. rewrite Hr, Hc.
    cbn. unfold ResourceRadius.radius_allows. rewrite Hs. reflexivity.
Qed.

(** The composition form, read back through ResourceRadius: within the sandbox contributor. *)
Corollary sandboxed_within_sandbox_contributor :
  forall tl declared radius ceiling narrowing sandbox recorded mocked tag cap r,
    RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagRequires cap ->
    RuntimeVocab.rv_fork_admit EMSandboxed tl declared radius ceiling narrowing sandbox
      recorded mocked tag (Some r) = FVAdmitted ->
    RuntimeVocab.rv_within_radius (Some sandbox) r = true.
Proof.
  intros tl declared radius ceiling narrowing sandbox recorded mocked tag cap r Ht H.
  destruct (sandboxed_within_radius _ _ _ _ _ _ _ _ _ _ _ Ht H) as [_ Hcomp].
  exact (ResourceRadius.composed_subset_each string RuntimeVocab.res_covers
           [radius; ceiling; Some sandbox] (Some sandbox) r
           (or_intror (or_intror (or_introl eq_refl))) Hcomp).
Qed.

(** Non-vacuity, and the edge: a sandboxed fork admits a request to the named sandbox endpoint
    and refuses the real endpoint even though the PARENT's radius allows it. *)
Theorem sandboxed_within_radius_witness :
  RuntimeVocab.rv_fork_admit EMSandboxed Evaluated [ "network" ]
    (Some [ "api.stripe.com"; "sandbox.stripe.com" ]) None [ "network.http" ]
    [ "sandbox.stripe.com" ] false false "http_request" (Some "sandbox.stripe.com/v1/charges")
    = FVAdmitted
  /\ RuntimeVocab.rv_fork_admit EMSandboxed Evaluated [ "network" ]
       (Some [ "api.stripe.com"; "sandbox.stripe.com" ]) None [ "network.http" ]
       [ "sandbox.stripe.com" ] false false "http_request" (Some "api.stripe.com/v1/charges")
       = FVRefused.
Proof. split; reflexivity. Qed.

(** The boundary of this theorem, stated so it cannot be read as more: a directive that carries
    NO resource argument (a model call) is bounded by the fork's grants only, in a sandboxed fork
    exactly as in the parent, because the radius applies to a resource argument. An empty sandbox
    does not stop it. Whether a model call in a sandboxed or sealed fork is a world effect is the
    candidate decision the L986 report names. *)
Theorem sandboxed_resourceless_bounded_by_grants_only :
  RuntimeVocab.rv_fork_admit EMSandboxed Evaluated [ "model" ] None None [ "model" ] []
    false false "llm_call" None = FVAdmitted.
Proof. reflexivity. Qed.

(* ================================================================= *)
(* 5. mirrored_perception_complete                                     *)
(* ================================================================= *)

(** Perception mode mirrored (D5, [computer-fork:6]): each sense the PARENT admits is offered to
    the fork; the fork's kernel admits it AGAIN, under the fork's own registry and window, and
    records its own admission, marked mirrored, whose provenance names the parent's admission
    row by its digest. The fork is modelled with the very fold of PerceptionMediation.v
    ([perception_rows]); a mirror is an arrival input of that fold. *)
Section MirroredPerception.

  Variable latency_grade : string -> nat.
  Variable declared : list (string * SenseClass).

  (** The record's digest of a row (abstract: the hash the chain carries). *)
  Variable Digest : Type.
  Variable row_digest : TraceEvent -> Digest.

  (** One mirrored offer: the parent's admission of [mr_env] (at the parent's clock, with its
      lateness), the fork's arrival clock, and the provenance the fork records. *)
  Record Mirror := mk_mirror {
    mr_parent_ra   : nat;
    mr_parent_late : bool;
    mr_env         : SenseEnvelope;
    mr_fork_ra     : nat;
    mr_provenance  : Digest;
  }.

  Definition mirror_parent_row (m : Mirror) : TraceEvent :=
    admission_row (env_id (mr_env m)) (mr_parent_ra m) (mr_parent_late m).

  (** A well-formed mirror names a real parent admission: that row is in the parent's record and
      the provenance IS its digest. *)
  Definition mirror_names_parent (parent_rows : list TraceEvent) (m : Mirror) : Prop :=
    In (mirror_parent_row m) parent_rows /\ mr_provenance m = row_digest (mirror_parent_row m).

  Definition mirror_input (m : Mirror) : PerceptionInput := PIArrive (mr_fork_ra m) (mr_env m).

  (** A mirrored fork has no senses of its own: every arrival in its input stream is a mirror. *)
  Definition arrivals_are_mirrors (mirrors : list Mirror) (inputs : list PerceptionInput) : Prop :=
    forall ra env, In (PIArrive ra env) inputs ->
      exists m, In m mirrors /\ mr_env m = env /\ mr_fork_ra m = ra.

  (** THE THEOREM. In a mirrored fork's record, every sense CONSUMED by a fork machine is
      preceded, earlier in the FORK's trace, by the fork's own admission row for that identity,
      written because the fork's kernel answered [Admit] on that envelope under the fork's
      registry and window; that envelope is a mirror; and the mirror's provenance names, by
      digest, an admission row for the same identity in the PARENT's record, which the parent's
      kernel wrote because it answered [Admit] on an envelope with that identity. *)
  Theorem mirrored_perception_complete :
    forall parent_st parent_inputs fork_registry fork_window fork_inputs mirrors,
      let parent_rows := perception_rows latency_grade declared parent_st parent_inputs in
      Forall (mirror_names_parent parent_rows) mirrors ->
      arrivals_are_mirrors mirrors fork_inputs ->
      forall l1 se l2 s,
        perception_rows latency_grade declared (initial_state fork_registry fork_window)
          fork_inputs = (l1 ++ TE_Sense se :: l2)%list ->
        consumer_of se = Some s ->
        exists ra late env seen m,
          In (admission_row (sense_id se) ra late) l1
          /\ env_id env = sense_id se
          /\ RuntimeVocab.rv_admit_sense declared fork_registry ra fork_window seen env = Admit
          /\ In m mirrors /\ mr_env m = env /\ mr_fork_ra m = ra
          /\ In (mirror_parent_row m) parent_rows
          /\ mr_provenance m = row_digest (mirror_parent_row m)
          /\ mirror_parent_row m = admission_row (sense_id se) (mr_parent_ra m) (mr_parent_late m)
          /\ (exists penv pseen,
                In (PIArrive (mr_parent_ra m) penv) parent_inputs
                /\ env_id penv = sense_id se
                /\ RuntimeVocab.rv_admit_sense declared (ps_registry parent_st) (mr_parent_ra m)
                     (ps_window parent_st) pseen penv = Admit).
  Proof.
    intros parent_st parent_inputs fork_registry fork_window fork_inputs mirrors parent_rows
      Hmirrors Harr l1 se l2 s Hrows Hcons.
    (* the fork's own admission row precedes the consumption (PerceptionMediation) *)
    destruct (mediated_perception latency_grade declared fork_registry fork_window fork_inputs
                l1 l2 se s Hrows Hcons) as [[ra [late [_ [_ [Hin1 _]]]]] _].
    (* and it was written by an arrival input of the fork, on an envelope the fork admitted *)
    assert (Hin : In (admission_row (sense_id se) ra late)
                     (perception_rows latency_grade declared
                        (initial_state fork_registry fork_window) fork_inputs)).
    { rewrite Hrows. apply in_or_app. left. exact Hin1. }
    unfold admission_row, sense_id in Hin.
    destruct (admission_row_from_admit latency_grade declared fork_inputs
                (initial_state fork_registry fork_window)
                (se_kind se) (se_sensor se) (se_seq se) ra late Hin)
      as [env [seen [Harrive [Hk [Hsn [Hq [_ Had]]]]]]].
    assert (Hid : env_id env = sense_id se).
    { unfold env_id, sense_id. rewrite Hk, Hsn, Hq. reflexivity. }
    (* that arrival is a mirror *)
    destruct (Harr ra env Harrive) as [m [Hm [Henv Hra]]].
    rewrite Forall_forall in Hmirrors.
    destruct (Hmirrors m Hm) as [Hpin Hprov].
    assert (Hrow : mirror_parent_row m
                   = admission_row (sense_id se) (mr_parent_ra m) (mr_parent_late m)).
    { unfold mirror_parent_row. rewrite Henv, Hid. reflexivity. }
    exists ra, late, env, seen, m.
    split; [exact Hin1 |].
    split; [exact Hid |].
    split; [exact Had |].
    split; [exact Hm |].
    split; [exact Henv |].
    split; [exact Hra |].
    split; [exact Hpin |].
    split; [exact Hprov |].
    split; [exact Hrow |].
    (* the parent's row exists only because the parent's kernel admitted (PerceptionMediation) *)
    assert (Hpin' := Hpin). rewrite Hrow in Hpin'.
    unfold parent_rows, admission_row, sense_id in Hpin'.
    destruct (admission_row_from_admit latency_grade declared parent_inputs parent_st
                (se_kind se) (se_sensor se) (se_seq se) (mr_parent_ra m) (mr_parent_late m) Hpin')
      as [penv [pseen [Hpa [Hpk [Hps [Hpq [_ Hpad]]]]]]].
    exists penv, pseen. split; [exact Hpa |]. split; [| exact Hpad].
    unfold env_id, sense_id. rewrite Hpk, Hps, Hpq. reflexivity.
  Qed.

  (** A REFUSED mirror is a recorded row: the fork's kernel refusing an offered sense writes the
      refusal with its reason and the fork's state is untouched (PerceptionCompleteness's
      [refused_recorded], carried through the fold). *)
  Theorem mirrored_refusal_recorded :
    forall st m rest r,
      RuntimeVocab.rv_admit_sense declared (ps_registry st) (mr_fork_ra m) (ps_window st)
        (ps_seen st) (mr_env m) = Refuse r ->
      perception_rows latency_grade declared st (mirror_input m :: rest)
      = TE_Sense (mk_sense_event (env_kind (mr_env m)) (env_sensor (mr_env m)) (env_seq (mr_env m))
                    (SenseRefused r))
        :: perception_rows latency_grade declared st rest.
  Proof.
    intros st m rest r Href.
    destruct (refused_recorded latency_grade declared st (mr_fork_ra m) (mr_env m) r Href)
      as [H1 H2].
    unfold perception_rows, mirror_input. cbn [perception_fold].
    destruct (perception_step latency_grade declared st (PIArrive (mr_fork_ra m) (mr_env m)))
      as [se st'] eqn:E.
    cbn in H1, H2. subst se st'.
    destruct (perception_fold latency_grade declared st rest) as [tr st''] eqn:F.
    reflexivity.
  Qed.

  (** No silent offer: every mirror offered writes exactly one row, an admission or a refusal of
      that envelope (PerceptionCompleteness's [arrival_recorded] and [perception_rows_length]). *)
  Theorem mirrored_every_offer_recorded :
    forall st mirrors,
      List.length (perception_rows latency_grade declared st (map mirror_input mirrors))
        = List.length mirrors
      /\ (forall m,
            (fst (perception_step latency_grade declared st (mirror_input m))
               = mk_sense_event (env_kind (mr_env m)) (env_sensor (mr_env m)) (env_seq (mr_env m))
                   (SenseAdmitted (mr_fork_ra m) (is_late latency_grade (mr_fork_ra m) (mr_env m))))
            \/ (exists r, fst (perception_step latency_grade declared st (mirror_input m))
                  = mk_sense_event (env_kind (mr_env m)) (env_sensor (mr_env m))
                      (env_seq (mr_env m)) (SenseRefused r))).
  Proof.
    intros st mirrors. split.
    - rewrite perception_rows_length. apply map_length.
    - intros m. apply arrival_recorded.
  Qed.

End MirroredPerception.

(* ================================================================= *)
(* 6. fork_lineage_verifies                                            *)
(* ================================================================= *)

(** D2 ([computer-fork:3]): the fork point is a seal, a hash over the parent's record at one
    instant; the fork's FIRST event is its lineage event, chained ON the seal (its previous hash
    is the seal), and every later fork event chains on the one before. Modelled over
    HashChainSpec's abstract hash chain: the seal is the head hash of the parent's verified
    record, and the fork's record is a chain whose genesis is that seal.

    Modelling choice, recorded: the ADR's seal commits to every run chain head, the evolution
    head and every store digest; here it is the head of one verified chain, which is the part
    of the seal the fork's own chain is rooted in. How the seal's other commitments are
    computed is outside this theorem. *)
Section ForkLineageChain.

  Variable Hash : Type.
  Variable EventData : Type.
  Variable compute_hash : EventData -> Hash -> Hash.
  Hypothesis hash_injective :
    forall d1 d2 p1 p2, compute_hash d1 p1 = compute_hash d2 p2 -> d1 = d2 /\ p1 = p2.

  (** The canonical encoding of a lineage event, injective (as every other encoder the proofs
      assume: AuthorityNonAmplification's [encode_grant], PerceptionCompleteness's events). *)
  Variable encode_lineage : ForkLineage -> EventData.
  Hypothesis encode_lineage_injective :
    forall l1 l2, encode_lineage l1 = encode_lineage l2 -> l1 = l2.

  Local Notation CE := (ChainEvent Hash EventData).
  Local Notation valid := (chain_valid Hash).

  Definition lineage_root (seal : Hash) (l : ForkLineage) : Hash :=
    compute_hash (encode_lineage l) seal.

  Definition lineage_event (seal : Hash) (l : ForkLineage) : CE :=
    mk_chain_event Hash EventData (encode_lineage l) seal (lineage_root seal l).

  (** The fork appends its own events, each chained on the head before it. *)
  Fixpoint fork_extend (record : list CE) (head : Hash) (ds : list EventData) : list CE * Hash :=
    match ds with
    | [] => (record, head)
    | d :: rest =>
        fork_extend (record ++ [mk_chain_event Hash EventData d head (compute_hash d head)])
          (compute_hash d head) rest
    end.

  Definition fork_record (seal : Hash) (l : ForkLineage) (ds : list EventData) : list CE * Hash :=
    fork_extend [lineage_event seal l] (lineage_root seal l) ds.

  Lemma lineage_event_valid :
    forall seal l, valid seal EventData compute_hash [lineage_event seal l] (lineage_root seal l).
  Proof.
    intros seal l.
    apply (ChainCons Hash seal EventData compute_hash (lineage_event seal l) [] seal).
    - constructor.
    - reflexivity.
    - reflexivity.
  Qed.

  Lemma fork_extend_valid :
    forall g ds record head,
      valid g EventData compute_hash record head ->
      valid g EventData compute_hash (fst (fork_extend record head ds))
        (snd (fork_extend record head ds)).
  Proof.
    intros g ds. induction ds as [| d rest IH]; intros record head H.
    - exact H.
    - cbn [fork_extend]. apply IH.
      exact (chain_valid_append Hash g EventData compute_hash record head d H).
  Qed.

  Lemma fork_extend_keeps_first :
    forall ds x rest head,
      exists tail, fst (fork_extend (x :: rest) head ds) = x :: tail.
  Proof.
    induction ds as [| d ds IH]; intros x rest head.
    - exists rest. reflexivity.
    - cbn [fork_extend]. rewrite <- app_comm_cons. apply IH.
  Qed.

  (** THE THEOREM. Given a parent whose record verifies up to its seal, and WHATEVER the parent
      records after it, the fork's record (its lineage event, then its own events) verifies as a
      hash chain rooted in the seal; its first event is the lineage event and that event's
      previous hash IS the seal. Verifying it reads the seal and the fork's own record: the
      parent's later events appear nowhere in the conclusion. *)
  Theorem fork_lineage_verifies :
    forall genesis parent_prefix seal,
      valid genesis EventData compute_hash parent_prefix seal ->
      forall (parent_later : list CE) parent_head,
        valid genesis EventData compute_hash (parent_prefix ++ parent_later) parent_head ->
        forall l ds,
          valid seal EventData compute_hash (fst (fork_record seal l ds)) (snd (fork_record seal l ds))
          /\ hd_error (fst (fork_record seal l ds)) = Some (lineage_event seal l)
          /\ ce_prev_hash Hash EventData (lineage_event seal l) = seal.
  Proof.
    intros genesis parent_prefix seal _ parent_later parent_head _ l ds.
    split; [| split].
    - apply fork_extend_valid. apply lineage_event_valid.
    - unfold fork_record.
      destruct (fork_extend_keeps_first ds (lineage_event seal l) [] (lineage_root seal l))
        as [tail Ht].
      rewrite Ht. reflexivity.
    - reflexivity.
  Qed.

  (** The lineage BINDS the fork point: two lineage events with the same hash name the same seal
      and the same lineage (who, why, mode, perception, narrowing). A fork's chain therefore
      proves which parent state it came from, and its receipts verify standalone. *)
  Theorem fork_lineage_binds_seal :
    forall seal1 seal2 l1 l2,
      lineage_root seal1 l1 = lineage_root seal2 l2 -> seal1 = seal2 /\ l1 = l2.
  Proof.
    intros seal1 seal2 l1 l2 H. unfold lineage_root in H.
    destruct (hash_injective _ _ _ _ H) as [Hd Hs].
    split; [exact Hs | apply encode_lineage_injective; exact Hd].
  Qed.

  (** The mode is fixed at creation ([computer-fork:5]): a lineage rewritten after the fact
      (sealed relabelled live, a wider narrowing) no longer matches the recorded hash
      (HashChainSpec's [chain_tamper_detected]). *)
  Theorem fork_lineage_tamper_detected :
    forall seal l l',
      l' <> l ->
      ce_hash Hash EventData (lineage_event seal l) <> compute_hash (encode_lineage l') seal.
  Proof.
    intros seal l l' Hne.
    apply (chain_tamper_detected Hash EventData compute_hash hash_injective
             (lineage_event seal l) (encode_lineage l')).
    - reflexivity.
    - cbn. intro He. apply Hne. apply encode_lineage_injective. exact He.
  Qed.

  (** Every valid non-empty chain from a genesis starts with an event linked to that genesis: a
      fork record that verifies from the seal is rooted in the seal, whatever its first event. *)
  Lemma valid_nil_head :
    forall g h, valid g EventData compute_hash [] h -> h = g.
  Proof.
    intros g h H. inversion H as [| e rest prev _ _ _ Hl].
    - reflexivity.
    - destruct rest; discriminate Hl.
  Qed.

  Theorem fork_record_rooted_in_seal :
    forall seal (record : list CE) head,
      valid seal EventData compute_hash record head ->
      record = [] \/ exists e rest, record = e :: rest /\ ce_prev_hash Hash EventData e = seal.
  Proof.
    intros seal record head H. induction H as [| e rest prev Hrest IH Hprev Hhash].
    - left. reflexivity.
    - right. destruct IH as [Hnil | [e0 [r0 [Heq Hp]]]].
      + subst rest. exists e, []. split; [reflexivity |].
        rewrite Hprev. exact (valid_nil_head seal prev Hrest).
      + subst rest. exists e0, (r0 ++ [e])%list. split; [reflexivity | exact Hp].
  Qed.

End ForkLineageChain.

(* ================================================================= *)
(* 7. merge_only_through_promotion                                     *)
(* ================================================================= *)

(** D6 ([computer-fork:7] (a)): a fork's work comes back to its parent item by item, each item a
    recorded decision. A machine version comes back only through the promotion gate the evolution
    ledger runs (PromotionGate's [pg_admit], Inv 8), with a derivation row naming the fork and its
    seal; a store change comes back as a recorded import the person approved; an effect never
    merges (a sealed or sandboxed fork's effects stay in its record; a live fork's already
    happened, and the merge records that it did). *)
Inductive MergeItem :=
  | MIVersion     (machine version : string) (facts : AdmissionFacts)
  | MIStoreImport (store key : string) (approved : bool)
  | MIEffect      (tag : string).

Inductive MergeRow :=
  | MRPromoted       (machine version fork seal : string)
  | MRVersionRefused (machine version : string) (why : AdmitVerdict)
  | MRImported       (store key fork : string)
  | MRImportRefused  (store key : string)
  | MREffectNotMerged (tag : string).

(** One merge item against the parent's evolution register (the machine versions it holds). *)
Definition merge_step (fork seal : string) (reg : list (string * string)) (i : MergeItem)
  : MergeRow * list (string * string) :=
  match i with
  | MIVersion m v f =>
      match pg_admit f with
      | PAdmit => (MRPromoted m v fork seal, (m, v) :: reg)
      | why => (MRVersionRefused m v why, reg)
      end
  | MIStoreImport s k ok => (if ok then MRImported s k fork else MRImportRefused s k, reg)
  | MIEffect t => (MREffectNotMerged t, reg)
  end.

Fixpoint merge_fold (fork seal : string) (reg : list (string * string)) (items : list MergeItem)
  : list MergeRow * list (string * string) :=
  match items with
  | [] => ([], reg)
  | i :: rest =>
      let (row, reg') := merge_step fork seal reg i in
      let (rows, reg'') := merge_fold fork seal reg' rest in
      (row :: rows, reg'')
  end.

(** Every merge item is one recorded decision: no item is merged, or dropped, silently. *)
Theorem merge_every_item_recorded :
  forall fork seal items reg,
    List.length (fst (merge_fold fork seal reg items)) = List.length items.
Proof.
  intros fork seal. induction items as [| i rest IH]; intros reg.
  - reflexivity.
  - cbn [merge_fold]. destruct (merge_step fork seal reg i) as [row reg'] eqn:E.
    specialize (IH reg').
    destruct (merge_fold fork seal reg' rest) as [rows reg''] eqn:F.
    cbn. f_equal. exact IH.
Qed.

Definition register_entry_eq_dec :
  forall a b : string * string, {a = b} + {a <> b}.
Proof. decide equality; apply string_dec. Defined.

(** THE THEOREM. A machine version that the parent's register holds after a merge and did not
    hold before entered through a version item whose promotion gate answered [PAdmit], and the
    merge record carries the promotion row naming the fork and its seal. Nothing else (no
    store import, no effect) adds a version. *)
Theorem merge_only_through_promotion :
  forall fork seal items reg m v,
    In (m, v) (snd (merge_fold fork seal reg items)) ->
    ~ In (m, v) reg ->
    exists f,
      In (MIVersion m v f) items
      /\ pg_admit f = PAdmit
      /\ In (MRPromoted m v fork seal) (fst (merge_fold fork seal reg items)).
Proof.
  intros fork seal. induction items as [| i rest IH]; intros reg m v Hin Hnot.
  - cbn in Hin. contradiction.
  - cbn [merge_fold] in *.
    destruct (merge_step fork seal reg i) as [row reg'] eqn:E.
    destruct (merge_fold fork seal reg' rest) as [rows reg''] eqn:F.
    cbn [fst snd] in *.
    destruct (in_dec register_entry_eq_dec (m, v) reg') as [Hreg' | Hreg'].
    + (* it entered at THIS item: only a version item that the gate admitted adds to reg *)
      destruct i as [m' v' f | s k ok | t]; cbn in E.
      * destruct (pg_admit f) eqn:Hf; injection E as Hrow Hreg; subst row reg';
          try (exfalso; apply Hnot; exact Hreg').
        destruct Hreg' as [Heq | Hold]; [| exfalso; apply Hnot; exact Hold].
        injection Heq as -> ->.
        exists f. split; [left; reflexivity |]. split; [exact Hf | left; reflexivity].
      * injection E as _ Hreg. subst reg'. exfalso. apply Hnot. exact Hreg'.
      * injection E as _ Hreg. subst reg'. exfalso. apply Hnot. exact Hreg'.
    + (* it entered later *)
      assert (Hrest := IH reg' m v).
      rewrite F in Hrest. cbn [fst snd] in Hrest.
      destruct (Hrest Hin Hreg') as [f [Hi [Hf Hr]]].
      exists f. split; [right; exact Hi |]. split; [exact Hf | right; exact Hr].
Qed.

(** What a promoted fork version carries, by PromotionGate: its version, compile and governance
    evidence, and an approval by someone who neither proposed nor requested it. A fork cannot
    promote its own work with its own approval. *)
Corollary merged_version_has_evidence_and_independent_approval :
  forall fork seal items reg m v,
    In (m, v) (snd (merge_fold fork seal reg items)) ->
    ~ In (m, v) reg ->
    exists f,
      In (MIVersion m v f) items
      /\ af_version f = true /\ af_compile f = true /\ af_governance f = true
      /\ exists a, In a (af_approvals f) /\ ~ In (fst a) (af_proposers f).
Proof.
  intros fork seal items reg m v Hin Hnot.
  destruct (merge_only_through_promotion fork seal items reg m v Hin Hnot) as [f [Hi [Hf _]]].
  exists f. split; [exact Hi |].
  destruct (pg_admit_sound_evidence f Hf) as [Hv [Hc Hg]].
  split; [exact Hv |]. split; [exact Hc |]. split; [exact Hg |].
  exact (pg_admit_no_self_approval f Hf).
Qed.

(** Effects never merge: an effect item leaves the parent's register as it was, and a merge
    made only of effects and store imports adds no machine version. *)
Theorem merge_effects_never_merge :
  forall fork seal reg t, snd (merge_step fork seal reg (MIEffect t)) = reg.
Proof. reflexivity. Qed.

Theorem merge_without_versions_keeps_register :
  forall fork seal items reg,
    (forall m v f, ~ In (MIVersion m v f) items) ->
    snd (merge_fold fork seal reg items) = reg.
Proof.
  intros fork seal. induction items as [| i rest IH]; intros reg Hnov.
  - reflexivity.
  - cbn [merge_fold].
    destruct i as [m v f | s k ok | t].
    + exfalso. apply (Hnov m v f). left. reflexivity.
    + cbn [merge_step].
      assert (Hr := IH reg (fun m v f H => Hnov m v f (or_intror H))).
      destruct (merge_fold fork seal reg rest) as [rows reg''] eqn:F. exact Hr.
    + cbn [merge_step].
      assert (Hr := IH reg (fun m v f H => Hnov m v f (or_intror H))).
      destruct (merge_fold fork seal reg rest) as [rows reg''] eqn:F. exact Hr.
Qed.
