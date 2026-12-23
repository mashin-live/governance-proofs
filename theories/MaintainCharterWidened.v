(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * MaintainCharterWidened: the maintain charter over the FULL runtime effect surface.

    [MaintainCharter] reifies ONE abstract runtime step
    ([RuntimeStep := AnyDirective -> ISt -> SRes], a capability-gated directive) and
    proves the enactment fold faithful. [MaintainCharterRuntimeVocab] re-discharges that
    SAME single-form charter over the deployed STRING vocabulary ([rv_interp_directive]).
    Both range over exactly one kind of runtime step: a capability check on one directive.

    But the runtime a real run executes decides MORE than a capability per directive. The
    2026-09-24 increment of [docs/plans/2026-09-16_PROVABLE_CORE_SEQUENCE.md] recorded the
    open work (conjunct C "at the new granularity"):

      "Enriching [RuntimeStep] beyond the governance-decision + hash-chain state to model
       the runtime's richer per-step effects (ask routing, standing resolution, scheduling)
       as they are lifted out of executor.ex onto the proven tier. Each such lift widens
       [ref_step] and re-discharges (C) at the new granularity; the fold shape and this
       proof carry over."

    The S1 lane (merged to main, merge [41d8d0f08a]) lifted exactly these per-step decision
    verdicts out of [executor.ex] into pure, differential-tested [Runtime.*] modules:

      - [Runtime.AuthorityGate.evaluate/2]  (GAP-3147) -- the requires/delegates CONJUNCTION
        verdict (parity 22/0).
      - [Runtime.ApprovalDecision.from/1]   (GAP-1224) -- the fail-closed approval-resolution
        verdict (parity 18/0).
      - [Runtime.GoalEnforcement.decide/3]  (RT_GOV_GOAL_NOT_MET) -- the opt-in
        halt-vs-measure verdict (parity 12/0).
      - [Runtime.TrustLevelGate.validate/1] (GAP-825) -- the trust-level validity verdict
        (parity 12/0).
      - [Runtime.ResumeTrigger.classify/2]  -- the await-resume classification (parity 10/0).

    plus the already-modeled standing / scheduling / provisioning / migration / update /
    envelope-redaction families.

    This module does the S2 widening on the Coq side. It replaces the single-form runtime
    step with a WIDE EFFECT SURFACE -- an inductive [RuntimeEffect] with one constructor per
    lifted decision family -- defines the widened step [wide_step] that dispatches to each
    family's verdict, and RE-PROVES conjunct C (faithful enactment: the reified wide step,
    folded over the stream, reproduces the reference decision fold EXACTLY, including the
    fail-closed short-circuit) over the wider form. Conjuncts A (no-bypass) and B (fail-closed)
    are discharged by the SAME [Safety] theorems the narrow charters use -- A is
    effect-surface-INDEPENDENT (about [Gov h]); B3 feeds the wide step's decision to the
    gated ask's governance check ([Safety.denied_ask_performs_no_io], GAP-11650).

    -------------------------------------------------------------------------------------
    DEFINITIONAL CHOICE (extends, does not replace, [MaintainCharter]'s):

      [MaintainCharter] recorded: "enact M faithfully" := the runtime, reified as a
      single-step function and ENACTED by folding that step over M's directive stream,
      computes exactly the [StepResult] the reference interpreter computes, for every input
      and stream, INCLUDING the fail-closed short-circuit.

      S2 keeps that choice VERBATIM and only WIDENS the domain of "a step": the atom the
      runtime loop folds is no longer "a capability-gated directive" but "a runtime effect"
      drawn from the inductive [RuntimeEffect] carrying every lifted decision family. "Enact
      faithfully" is unchanged in shape -- reified-single-step-folded = reference-decision-
      fold -- it now ranges over the wide atom. The fail-closed short-circuit is preserved
      and strengthened: it is proven to carry through EACH deny-gate constructor
      (authority, approval, goal, trust-level, standing, provisioning, migration, update),
      and the non-denying transforms (resume classification, scheduling resolution, envelope
      redaction) are proven never to deny.

      This is NOT a redefinition of faithfulness to make a proof go through (the failure the
      top of [MaintainCharter] guards against). The reference fold [wide_interp] is defined
      independently as the ground truth; [wide_step] is the reified step; faithfulness proves
      they coincide, exactly as in the narrow charter. The decision SHAPES of the three
      best-documented lifted verdicts are encoded CONCRETELY -- authority as a conjunction,
      approval as default-deny-unless-affirmative, goal as opt-in halt-vs-measure -- so
      conjunct C says something specific about them rather than hiding them behind an opaque
      bit.
    -------------------------------------------------------------------------------------

    Axiom-free (only the whitelisted [EqAxiom] flows in via [gov_safe], exactly as the
    narrow charters). *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import Safety.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import TrustSpecParam.
From MashinGov Require Import RuntimeVocab.
From MashinGov Require Import MaintainCharter.

From ITree Require Import ITree.

From Coq Require Import List.
From Coq Require Import String.
Import ListNotations.
Open Scope string_scope.

Section MaintainCharterWidenedDev.

  (** The base I/O handler and the abstract hash, exactly as in [MaintainCharter]
      and [MaintainCharterRuntimeVocab]. *)
  Variable h : base_handler.
  Variable Hash : Type.
  Variable compute_hash : string -> Hash -> Hash.

  (* ================================================================= *)
  (* The widened interpreter state (over the deployed STRING vocab).     *)
  (* ================================================================= *)

  (** Same shape the runtime threads and [MaintainCharterRuntimeVocab] uses:
      trust level, declared capability STRINGS, and the hash-chain head. *)
  Record WState := mk_wstate {
    ws_trust    : TrustLevel;
    ws_declared : list string;
    ws_prev     : Hash;
  }.

  (** Every governance decision is a recorded, hash-chained ledger event
      (Inv 4 / Inv 6): a PROCEED advances the chain by one step over a tag that
      names the decision; a DENY halts (the denial is terminal, no further event). *)
  Definition advance (tag : string) (st : WState) : Hash * WState :=
    let nh := compute_hash tag (ws_prev st) in
    (nh, mk_wstate (ws_trust st) (ws_declared st) nh).

  (* ================================================================= *)
  (* Denial reasons across the widened effect surface.                   *)
  (* ================================================================= *)

  Inductive WDenial :=
    | WCapabilityDenied (cap : string) (trust : TrustLevel)  (* REffDirective: ungranted capability *)
    | WUnknownDirective (tag : string)                       (* REffDirective: a tag the kernel does not know
                                                                (kore-unknown-directive-fail-closed:1) *)
    | WAuthorityDenied                                       (* AuthorityGate: requires/delegates conjunction failed *)
    | WApprovalDenied                                        (* ApprovalDecision: no affirmative approval (fail-closed) *)
    | WGoalNotMet                                            (* GoalEnforcement: enforced goal not met (halt) *)
    | WTrustLevelInvalid                                     (* TrustLevelGate: unrecognized trust level *)
    | WStandingNotAuthentic                                  (* standing resolution: standing not authentic *)
    | WProvisioningDenied                                    (* provisioning: resource not granted *)
    | WMigrationDenied                                       (* cross-host migration: move not authorized *)
    | WUpdateNonMonotone.                                    (* update: version step not monotone *)

  Inductive WStepResult :=
    | WStepOk (new_hash : Hash) (state' : WState)
    | WStepDenied (reason : WDenial).

  (* ================================================================= *)
  (* The widened effect surface: one constructor per lifted decision.    *)
  (* ================================================================= *)

  (** Approval resolution state (the input [Runtime.ApprovalDecision.from/1]
      resolves): only an affirmative [ApApproved] proceeds; pending / denied /
      absent all fail closed. *)
  Inductive ApprovalState := ApApproved | ApDenied | ApPending | ApAbsent.

  (** Await-resume classification ([Runtime.ResumeTrigger.classify/2]): a
      CLASSIFICATION, never a deny-gate. *)
  Inductive ResumeKind := RkTimer | RkEvent | RkSignal | RkManual.

  (** [RuntimeEffect]: the atom the widened runtime loop folds over. Each
      constructor is one per-step decision family the runtime actually performs,
      with the inputs its lifted verdict consumes.

      DENY-GATES (may halt the fold, fail-closed):
        - [REffDirective]   : capability check on one directive (the OLD narrow step,
                              over the deployed [RuntimeVocab] string vocabulary).
        - [REffAuthority]   : requires/delegates CONJUNCTION (GAP-3147).
        - [REffApproval]    : fail-closed approval resolution (GAP-1224).
        - [REffGoal]        : opt-in halt-vs-measure (RT_GOV_GOAL_NOT_MET).
        - [REffTrustLevel]  : trust-level validity (GAP-825).
        - [REffStanding]    : standing authenticity (StandingAuthenticity.v family).
        - [REffProvisioning]: resource provisioning grant.
        - [REffMigration]   : cross-host migration authorization.
        - [REffUpdate]      : version monotonicity (VersionMonotonicity.v family).

      NON-DENYING TRANSFORMS (always proceed, record a ledger event):
        - [REffResume]    : await-resume classification.
        - [REffScheduling]: scheduling / next-due resolution.
        - [REffEnvelope]  : envelope redaction of the recorded event. *)
  Inductive RuntimeEffect :=
    | REffDirective    (tag : string)
    | REffAuthority    (requires_ok delegates_ok : bool)
    | REffApproval     (ap : ApprovalState)
    | REffGoal         (enforced goal_met : bool)
    | REffTrustLevel   (valid : bool)
    | REffStanding     (authentic : bool)
    | REffProvisioning (granted : bool)
    | REffMigration    (authorized : bool)
    | REffUpdate       (monotone : bool)
    | REffResume       (rk : ResumeKind)
    | REffScheduling   (due : bool)
    | REffEnvelope     (tag : string).

  (* ================================================================= *)
  (* The widened runtime step (the REFERENCE decision for each family).  *)
  (* ================================================================= *)

  (** [wide_step e st]: decide ONE runtime effect against the state, producing a
      governance decision + threaded hash-chain state. This is the widened
      [ref_step] -- the atom the runtime loop folds. Fail-closed by construction:
      each deny-gate returns [WStepDenied] on its negative verdict; the three
      best-documented verdicts have their SHAPE encoded concretely (authority =
      [andb], approval = match-on-[ApApproved], goal = [andb enforced (negb met)]). *)
  Definition wide_step (e : RuntimeEffect) (st : WState) : WStepResult :=
    match e with
    | REffDirective tag =>
        match RuntimeVocab.rv_tag_verdict tag with
        | RuntimeVocab.TagNoCapability => WStepOk (ws_prev st) st
        | RuntimeVocab.TagUnknown => WStepDenied (WUnknownDirective tag)
        | RuntimeVocab.TagRequires cap =>
            if RuntimeVocab.rv_capability_allowed (ws_trust st) cap (ws_declared st)
            then let (nh, st') := advance tag st in WStepOk nh st'
            else WStepDenied (WCapabilityDenied cap (ws_trust st))
        end
    | REffAuthority req del =>
        if andb req del
        then let (nh, st') := advance "authority" st in WStepOk nh st'
        else WStepDenied WAuthorityDenied
    | REffApproval ap =>
        match ap with
        | ApApproved => let (nh, st') := advance "approval" st in WStepOk nh st'
        | ApDenied | ApPending | ApAbsent => WStepDenied WApprovalDenied
        end
    | REffGoal enforced goal_met =>
        if andb enforced (negb goal_met)
        then WStepDenied WGoalNotMet
        else let (nh, st') := advance "goal" st in WStepOk nh st'
    | REffTrustLevel valid =>
        if valid
        then let (nh, st') := advance "trust_level" st in WStepOk nh st'
        else WStepDenied WTrustLevelInvalid
    | REffStanding authentic =>
        if authentic
        then let (nh, st') := advance "standing" st in WStepOk nh st'
        else WStepDenied WStandingNotAuthentic
    | REffProvisioning granted =>
        if granted
        then let (nh, st') := advance "provisioning" st in WStepOk nh st'
        else WStepDenied WProvisioningDenied
    | REffMigration authorized =>
        if authorized
        then let (nh, st') := advance "migration" st in WStepOk nh st'
        else WStepDenied WMigrationDenied
    | REffUpdate monotone =>
        if monotone
        then let (nh, st') := advance "update" st in WStepOk nh st'
        else WStepDenied WUpdateNonMonotone
    | REffResume _ =>
        let (nh, st') := advance "resume" st in WStepOk nh st'
    | REffScheduling _ =>
        let (nh, st') := advance "scheduling" st in WStepOk nh st'
    | REffEnvelope _ =>
        let (nh, st') := advance "envelope" st in WStepOk nh st'
    end.

  (** The reference decision fold over the wide surface: thread state through the
      stream, SHORT-CIRCUIT fail-closed on the first denial. The widened analogue
      of [InterpreterSpec.interp_directives]. This is the ground truth. *)
  Fixpoint wide_interp (es : list RuntimeEffect) (st : WState) : WStepResult :=
    match es with
    | nil => WStepOk (ws_prev st) st
    | e :: rest =>
        match wide_step e st with
        | WStepOk _ st' => wide_interp rest st'
        | WStepDenied r => WStepDenied r
        end
    end.

  (* ================================================================= *)
  (* Enactment: fold a REIFIED wide step over the stream.                *)
  (* ================================================================= *)

  (** A reified single step over the wide surface, and its enactment fold -- the
      runtime-loop shape from [MaintainCharter], instantiated at the wide atom. *)
  Definition WStep : Type := RuntimeEffect -> WState -> WStepResult.

  Fixpoint wide_enact_fold (step : WStep) (es : list RuntimeEffect) (st : WState)
    : WStepResult :=
    match es with
    | nil => WStepOk (ws_prev st) st
    | e :: rest =>
        match step e st with
        | WStepOk _ st' => wide_enact_fold step rest st'
        | WStepDenied r => WStepDenied r
        end
    end.

  (* ----------------------------------------------------------------- *)
  (* Fold behaviour (fail-closed at the fold level).                     *)
  (* ----------------------------------------------------------------- *)

  Lemma wide_enact_fold_nil :
    forall step st,
      wide_enact_fold step nil st = WStepOk (ws_prev st) st.
  Proof. reflexivity. Qed.

  Lemma wide_enact_fold_cons_ok :
    forall step e rest st nh st',
      step e st = WStepOk nh st' ->
      wide_enact_fold step (e :: rest) st = wide_enact_fold step rest st'.
  Proof. intros step e rest st nh st' Hstep. simpl. rewrite Hstep. reflexivity. Qed.

  (** A denied effect HALTS the fold: nothing after it is enacted. Fail-closed,
      lifted from a single wide step to the whole runtime loop. *)
  Theorem wide_enact_denied_halts :
    forall step e rest st r,
      step e st = WStepDenied r ->
      wide_enact_fold step (e :: rest) st = WStepDenied r.
  Proof. intros step e rest st r Hstep. simpl. rewrite Hstep. reflexivity. Qed.

  (* ================================================================= *)
  (* (C) Faithfulness over the WIDENED step.                             *)
  (* ================================================================= *)

  (** The core S2 theorem: enacting the reified wide step over any stream
      reproduces the wide reference decision fold EXACTLY, including the
      fail-closed short-circuit. This is conjunct C, re-discharged at the new
      granularity: the runtime loop over the FULL effect surface is faithful. *)
  Theorem wide_enact_fold_faithful :
    forall es st,
      wide_enact_fold wide_step es st = wide_interp es st.
  Proof.
    induction es as [| e rest IH]; intros st.
    - reflexivity.
    - simpl. destruct (wide_step e st) eqn:E.
      + rewrite IH. reflexivity.
      + reflexivity.
  Qed.

  (* ----------------------------------------------------------------- *)
  (* Per-family fail-closed short-circuit (the deny-gates).              *)
  (* Each lemma: when the gate's verdict is negative, the fold halts     *)
  (* with that family's denial, and nothing after it is enacted.         *)
  (* ----------------------------------------------------------------- *)

  Theorem authority_fail_closed :
    forall req del rest st,
      andb req del = false ->
      wide_enact_fold wide_step (REffAuthority req del :: rest) st
        = WStepDenied WAuthorityDenied.
  Proof.
    intros req del rest st Hv. apply wide_enact_denied_halts.
    simpl. rewrite Hv. reflexivity.
  Qed.

  Theorem approval_fail_closed :
    forall ap rest st,
      ap <> ApApproved ->
      wide_enact_fold wide_step (REffApproval ap :: rest) st
        = WStepDenied WApprovalDenied.
  Proof.
    intros ap rest st Hv. apply wide_enact_denied_halts.
    destruct ap; simpl; try reflexivity. exfalso. apply Hv. reflexivity.
  Qed.

  Theorem goal_fail_closed :
    forall enforced goal_met rest st,
      andb enforced (negb goal_met) = true ->
      wide_enact_fold wide_step (REffGoal enforced goal_met :: rest) st
        = WStepDenied WGoalNotMet.
  Proof.
    intros enforced goal_met rest st Hv. apply wide_enact_denied_halts.
    simpl. rewrite Hv. reflexivity.
  Qed.

  Theorem trust_level_fail_closed :
    forall rest st,
      wide_enact_fold wide_step (REffTrustLevel false :: rest) st
        = WStepDenied WTrustLevelInvalid.
  Proof.
    intros rest st. apply wide_enact_denied_halts. reflexivity.
  Qed.

  Theorem standing_fail_closed :
    forall rest st,
      wide_enact_fold wide_step (REffStanding false :: rest) st
        = WStepDenied WStandingNotAuthentic.
  Proof.
    intros rest st. apply wide_enact_denied_halts. reflexivity.
  Qed.

  Theorem provisioning_fail_closed :
    forall rest st,
      wide_enact_fold wide_step (REffProvisioning false :: rest) st
        = WStepDenied WProvisioningDenied.
  Proof.
    intros rest st. apply wide_enact_denied_halts. reflexivity.
  Qed.

  Theorem migration_fail_closed :
    forall rest st,
      wide_enact_fold wide_step (REffMigration false :: rest) st
        = WStepDenied WMigrationDenied.
  Proof.
    intros rest st. apply wide_enact_denied_halts. reflexivity.
  Qed.

  Theorem update_fail_closed :
    forall rest st,
      wide_enact_fold wide_step (REffUpdate false :: rest) st
        = WStepDenied WUpdateNonMonotone.
  Proof.
    intros rest st. apply wide_enact_denied_halts. reflexivity.
  Qed.

  Theorem directive_fail_closed :
    forall tag rest st cap,
      RuntimeVocab.rv_required_cap tag = Some cap ->
      RuntimeVocab.rv_capability_allowed (ws_trust st) cap (ws_declared st) = false ->
      wide_enact_fold wide_step (REffDirective tag :: rest) st
        = WStepDenied (WCapabilityDenied cap (ws_trust st)).
  Proof.
    intros tag rest st cap Hreq Hden. apply wide_enact_denied_halts.
    simpl. rewrite (RuntimeVocab.rv_tag_verdict_required tag cap Hreq), Hden. reflexivity.
  Qed.

  (** The kernel is total on the wide surface too (kore-unknown-directive-fail-closed:1):
      a directive tag the kernel does not know HALTS the fold, naming the tag, and nothing
      after it is enacted. *)
  Theorem directive_unknown_fail_closed :
    forall tag rest st,
      RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagUnknown ->
      wide_enact_fold wide_step (REffDirective tag :: rest) st
        = WStepDenied (WUnknownDirective tag).
  Proof.
    intros tag rest st Hu. apply wide_enact_denied_halts.
    simpl. rewrite Hu. reflexivity.
  Qed.

  (* ----------------------------------------------------------------- *)
  (* The decision SHAPE of the three best-documented lifted verdicts.    *)
  (* These give conjunct C specific content, not an opaque bit.          *)
  (* ----------------------------------------------------------------- *)

  (** AuthorityGate (GAP-3147): a CONJUNCTION. The gate proceeds iff BOTH the
      requires side and the delegates side hold. *)
  Theorem authority_is_conjunction :
    forall req del st,
      (exists nh st', wide_step (REffAuthority req del) st = WStepOk nh st')
        <-> andb req del = true.
  Proof.
    intros req del st. split.
    - intros [nh [st' H]]. simpl in H.
      destruct (andb req del) eqn:E.
      + reflexivity.
      + discriminate H.
    - intros E. simpl. rewrite E. eexists. eexists. reflexivity.
  Qed.

  (** ApprovalDecision (GAP-1224): FAIL-CLOSED / default-deny. The gate proceeds
      iff the resolution is affirmatively [ApApproved]; every other state
      (denied, pending, absent) halts. *)
  Theorem approval_is_default_deny :
    forall ap st,
      (exists nh st', wide_step (REffApproval ap) st = WStepOk nh st')
        <-> ap = ApApproved.
  Proof.
    intros ap st. split.
    - intros [nh [st' H]]. destruct ap; simpl in H; try discriminate H. reflexivity.
    - intros ->. simpl. eexists. eexists. reflexivity.
  Qed.

  (** GoalEnforcement (RT_GOV_GOAL_NOT_MET): OPT-IN halt-vs-measure. The step
      halts iff enforcement is on AND the goal is not met; otherwise it proceeds
      (the "measure, do not halt" path -- including when enforcement is off). *)
  Theorem goal_halts_iff_enforced_and_unmet :
    forall enforced goal_met st,
      (exists r, wide_step (REffGoal enforced goal_met) st = WStepDenied r)
        <-> andb enforced (negb goal_met) = true.
  Proof.
    intros enforced goal_met st. split.
    - intros [r H]. simpl in H.
      destruct (andb enforced (negb goal_met)) eqn:E.
      + reflexivity.
      + destruct (advance "goal" st). discriminate H.
    - intros E. simpl. rewrite E. eexists. reflexivity.
  Qed.

  (* ----------------------------------------------------------------- *)
  (* The non-denying transforms never deny (resume / scheduling /        *)
  (* envelope). They record a ledger event and proceed.                  *)
  (* ----------------------------------------------------------------- *)

  Theorem resume_never_denies :
    forall rk st, exists nh st', wide_step (REffResume rk) st = WStepOk nh st'.
  Proof. intros rk st. simpl. eexists. eexists. reflexivity. Qed.

  Theorem scheduling_never_denies :
    forall due st, exists nh st', wide_step (REffScheduling due) st = WStepOk nh st'.
  Proof. intros due st. simpl. eexists. eexists. reflexivity. Qed.

  Theorem envelope_never_denies :
    forall tag st, exists nh st', wide_step (REffEnvelope tag) st = WStepOk nh st'.
  Proof. intros tag st. simpl. eexists. eexists. reflexivity. Qed.

  (* ================================================================= *)
  (* Every effect is DECIDED (B1 over the wide surface): total.          *)
  (* ================================================================= *)

  (** No stuck third path: every runtime effect either proceeds or is denied.
      Total by construction (the match on [RuntimeEffect] is exhaustive and each
      arm is itself total). This is conjunct (B1) carried to the wide surface. *)
  Theorem wide_every_effect_decided :
    forall e st,
      (exists nh st', wide_step e st = WStepOk nh st') \/
      (exists r, wide_step e st = WStepDenied r).
  Proof.
    intros e st. destruct e; simpl.
    - (* REffDirective *)
      destruct (RuntimeVocab.rv_tag_verdict tag) as [cap| |].
      + destruct (RuntimeVocab.rv_capability_allowed (ws_trust st) cap (ws_declared st)).
        * left. destruct (advance tag st). eexists. eexists. reflexivity.
        * right. eexists. reflexivity.
      + left. eexists. eexists. reflexivity.
      + right. eexists. reflexivity.
    - (* REffAuthority *)
      destruct (andb requires_ok delegates_ok).
      + left. destruct (advance "authority" st). eexists. eexists. reflexivity.
      + right. eexists. reflexivity.
    - (* REffApproval *)
      destruct ap.
      + left. destruct (advance "approval" st). eexists. eexists. reflexivity.
      + right. eexists. reflexivity.
      + right. eexists. reflexivity.
      + right. eexists. reflexivity.
    - (* REffGoal *)
      destruct (andb enforced (negb goal_met)).
      + right. eexists. reflexivity.
      + left. destruct (advance "goal" st). eexists. eexists. reflexivity.
    - (* REffTrustLevel *)
      destruct valid.
      + left. destruct (advance "trust_level" st). eexists. eexists. reflexivity.
      + right. eexists. reflexivity.
    - (* REffStanding *)
      destruct authentic.
      + left. destruct (advance "standing" st). eexists. eexists. reflexivity.
      + right. eexists. reflexivity.
    - (* REffProvisioning *)
      destruct granted.
      + left. destruct (advance "provisioning" st). eexists. eexists. reflexivity.
      + right. eexists. reflexivity.
    - (* REffMigration *)
      destruct authorized.
      + left. destruct (advance "migration" st). eexists. eexists. reflexivity.
      + right. eexists. reflexivity.
    - (* REffUpdate *)
      destruct monotone.
      + left. destruct (advance "update" st). eexists. eexists. reflexivity.
      + right. eexists. reflexivity.
    - (* REffResume *)
      left. destruct (advance "resume" st). eexists. eexists. reflexivity.
    - (* REffScheduling *)
      left. destruct (advance "scheduling" st). eexists. eexists. reflexivity.
    - (* REffEnvelope *)
      left. destruct (advance "envelope" st). eexists. eexists. reflexivity.
  Qed.

  (* ----------------------------------------------------------------- *)
  (* (B3) A denied effect performs NO I/O on the gated ask's trace.      *)
  (* ----------------------------------------------------------------- *)

  (** The wide step's decision, read as the answer to a governance check. *)
  Definition wide_allows (r : WStepResult) : bool :=
    match r with
    | WStepOk _ _ => true
    | WStepDenied _ => false
    end.

  (** (B3)'s conclusion: an ask [d] gated by the runtime decision on [e] at [st]
      (its governance check answered with [wide_step e st]) holds no IO permission
      and performs no IO event on its governed trace after that answer. Pinned
      non-vacuous by [wide_charter_b3_conclusion_needs_denial]. *)
  Definition wide_charter_b3_conclusion R (d : DirectiveE R) (e : RuntimeEffect)
      (st : WState) : Prop :=
    answered_ask_performs_no_io h d (wide_allows (wide_step e st)).

  (** Before GAP-11650 this concluded [gov_safe R false ITree.spin], which holds
      for every effect. *)
  Theorem wide_denied_no_io :
    forall R (d : DirectiveE R) (e : RuntimeEffect) (st : WState) r,
      wide_step e st = WStepDenied r ->
      wide_charter_b3_conclusion R d e st.
  Proof.
    intros R d e st r Hr. unfold wide_charter_b3_conclusion.
    rewrite Hr. apply denied_ask_performs_no_io.
  Qed.

  (* ================================================================= *)
  (* The maintain charter, over the WIDENED effect surface.              *)
  (* ================================================================= *)

  (** The charter, its three conjuncts carried over the wide runtime step:

        (A) no bypass -- every executor program's governed interpretation is
            [gov_safe false]. Effect-surface-INDEPENDENT; reused from [Safety].
        (B) no unanswered ask takes effect (fail-closed), in three parts:
              (B1) every wide effect is DECIDED (no stuck third path);
              (B2) default-deny on the capability family (an ungranted directive
                   is denied);
              (B3) a denied effect performs no I/O.
        (C) the reified wide step, enacted by folding over the stream, faithfully
            reproduces the wide reference decision fold -- INCLUDING the
            fail-closed short-circuit. *)
  Definition maintain_charter_widened : Prop :=
    (* (A) *)
    (forall R (t : itree DirectiveE R),
        @gov_safe R false (interp (Gov h) t))
    /\
    (* (B) *)
    ( (forall e st,
          (exists nh st', wide_step e st = WStepOk nh st') \/
          (exists r, wide_step e st = WStepDenied r))
      /\
      (forall tag st cap,
          RuntimeVocab.rv_required_cap tag = Some cap ->
          RuntimeVocab.rv_capability_allowed (ws_trust st) cap (ws_declared st) = false ->
          exists r, wide_step (REffDirective tag) st = WStepDenied r)
      /\
      (* (B3) a denied effect performs no I/O on the gated ask's trace. *)
      (forall R (d : DirectiveE R) (e : RuntimeEffect) (st : WState) r,
          wide_step e st = WStepDenied r ->
          wide_charter_b3_conclusion R d e st)
      /\
      (* (B4) the kernel is total: an unknown directive tag is denied. *)
      (forall tag st,
          RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagUnknown ->
          wide_step (REffDirective tag) st = WStepDenied (WUnknownDirective tag)) )
    /\
    (* (C) *)
    (forall es st,
        wide_enact_fold wide_step es st = wide_interp es st).

  Theorem maintain_charter_widened_holds : maintain_charter_widened.
  Proof.
    unfold maintain_charter_widened.
    refine (conj _ (conj (conj _ (conj _ (conj _ _))) _)).
    - (* (A) no bypass -- Safety.v, effect-surface-independent *)
      intros R t. apply governed_interp_safe_false.
    - (* (B1) every wide effect decided -- wide_every_effect_decided *)
      intros e st. apply wide_every_effect_decided.
    - (* (B2) default-deny on the capability family *)
      intros tag st cap Hreq Hden. simpl.
      rewrite (RuntimeVocab.rv_tag_verdict_required tag cap Hreq), Hden. eexists. reflexivity.
    - (* (B3) denied does no I/O -- Safety.denied_ask_performs_no_io *)
      intros R d e st r Hr. apply (wide_denied_no_io R d e st r Hr).
    - (* (B4) an unknown directive tag is denied *)
      intros tag st Hu. simpl. rewrite Hu. reflexivity.
    - (* (C) faithful enactment over the WIDENED step -- NEW (S2) *)
      intros es st. apply wide_enact_fold_faithful.
  Qed.

End MaintainCharterWidenedDev.

(** (B3) is not vacuous over the wide surface (GAP-11650): for an effect the wide step
    allows (an await-resume classification, which never denies) and a handler that
    performs IO, the conclusion FAILS. *)
Theorem wide_charter_b3_conclusion_needs_denial :
  forall (Hash : Type) (compute_hash : string -> Hash -> Hash)
         (st : WState Hash) (rk : ResumeKind) (p : RecordStepParams),
    ~ wide_charter_b3_conclusion one_io_handler Hash compute_hash unit
        (RecordStep p) (REffResume rk) st.
Proof.
  intros Hash compute_hash st rk p. unfold wide_charter_b3_conclusion. cbn.
  apply allowed_ask_performs_io.
Qed.

(* -------------------------------------------------------------------------
   OPEN (honest scope after S2).

   S2 widened the runtime step from one capability-gated directive to the full
   [RuntimeEffect] surface (12 constructors: the capability directive plus the 8
   deny-gate families authority / approval / goal / trust-level / standing /
   provisioning / migration / update and the 3 non-denying transforms resume /
   scheduling / envelope). [maintain_charter_widened_holds] re-discharges all
   three conjuncts over that wider form, 0-admitted / 0-axiom.

   What is NOT yet closed (unchanged from [MaintainCharter]'s OPEN note, now at
   the wider granularity):

     1. Bridging "the wide reference fold" to the actual COMPILED runtime step
        (the extraction + extracted-vs-runtime differential over the WASM/NIF
        path a real :full run executes). This is S3 in
        [docs/plans/2026-09-16_PROVABLE_CORE_SEQUENCE.md]: the S1 lane already
        differential-tested each lifted [Runtime.*] verdict against the Elixir
        runtime (AuthorityGate 22/0, ApprovalDecision 18/0, GoalEnforcement 12/0,
        TrustLevelGate 12/0, ResumeTrigger 10/0); S3 extracts [wide_step] /
        [wide_interp] and runs the same differential against the compiled path so
        the theorem's reference IS the step the resident runtime executes.

     2. The eight deny-gate verdicts are modeled at their DECISION shape: the
        three best-documented (authority = conjunction, approval = default-deny,
        goal = opt-in halt-vs-measure) are encoded concretely; standing /
        provisioning / migration / update carry their verdict as a bit whose
        negative value halts fail-closed. Promoting standing / update to their
        full modeled semantics means composing with [StandingAuthenticity.v] /
        [VersionMonotonicity.v] respectively -- each a further widening that
        re-discharges (C) the same way, the fold shape carrying over.

   Conjuncts (A) and (B1)/(B3) are effect-surface-independent and complete; (B3)
   is stated over the gated ask's governed trace since GAP-11650.
   ------------------------------------------------------------------------- *)
