(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * MaintainCharter: the runtime-governs theorem (the "maintain charter")

    Implements the theorem track of
    [docs/architecture/2026-09-16_ADR_RUNTIME_AS_MACHINE.md]
    ([runtime-governs-theorem:1]) and de-risk spike 4
    ([docs/plans/2026-09-16_RUNTIME_GOVERNS_DERISK_SPIKES.md]).

    The maintain charter is the single guarantee that lets "kore + machines"
    run fast: instead of RECORDING every runtime step (which amplifies -- N
    runtime steps per user step), the runtime machine's faithfulness is
    discharged ONCE by a theorem. The charter has three conjuncts:

      (A) the runtime step function's effects factor through the SAME governed
          chokepoint as every other machine (no bypass);
      (B) it never lets an UNANSWERED ask take effect (fail-closed by
          construction: absent an affirmative governance answer, no effect); and
      (C) it enacts every machine FAITHFULLY (the reified runtime step, enacted
          by folding it over the directive stream, computes exactly what the
          reference interpreter computes).

    Two of the three are ALREADY PROVEN elsewhere and are DISCHARGED here by
    reuse, not re-proof:

      - (A) is [Safety.governed_interp_safe_false]: for every executor program,
        the governed interpretation is [gov_safe false] -- the only way I/O
        happens is through the governed path. That IS "effects factor through
        the chokepoint / no bypass". Since GAP-11642 (2026-12-20) [gov_safe]
        also says that every I/O follows a check that answered allow, that a
        denial revokes permission, and that the permission one allow grants
        ends with the effect it admitted ([Safety.io_after_denial_not_safe]).
      - (B) is the fail-closed shape of [InterpreterSpec]/[DirectiveTotality]:
        every effectful ask is DECIDED ([no_escape_hatch] -- no silent third
        path), an ask whose capability is not granted is DENIED
        ([soundness_reverse] -- default-deny), and a denied ask performs no I/O
        ([interp_directive_denied_no_io]: on the ask's own governed trace, after
        the governance check answered with the interpreter's decision for it, no
        IO permission and no IO event; since GAP-11650, and false for an allowed
        ask whose handler performs IO, [charter_b3_conclusion_needs_denial]).

    (C) is the NEW work. Following the reflexive move in
    [GovernedMetaprogramming] (the runtime step is itself a [Form]; [form_op]
    gives the shape), we represent the runtime step as a reified value
    ([RuntimeForm]) whose ENACTMENT is a fold over the directive stream, and
    prove that enactment reproduces the reference interpreter exactly.

    ---------------------------------------------------------------------------
    DEFINITIONAL CHOICE recorded (spike 4's one open question -- "the exact form
    of enact faithfully"):

      "enact M faithfully" := the runtime, reified as a single-step function and
      ENACTED by folding that step over M's directive stream, computes exactly
      the StepResult (governance decision + threaded hash-chain state) that the
      reference interpreter [InterpreterSpec.interp_directives] computes, for
      every input state and every stream -- INCLUDING the fail-closed
      short-circuit (a denied ask halts the fold; nothing after it is enacted).

    This models faithfulness at the level of the GOVERNANCE-DECISION FOLD (the
    spec that [InterpreterSpec] already mirrors to the Elixir interpreter,
    seL4/s2n-style). It is deliberately NOT the full BEAM operational semantics:
    promoting "the reference fold" to "the actual compiled Elixir/BEAM runtime
    step" is the remaining open work (the extraction + Elixir-vs-OCaml
    differential seam that [InterpreterSpec] documents). See the OPEN note at the
    end of this file. Under this definition all three conjuncts are proven and
    the file is 0-admitted / 0-axiom (only the whitelisted EqAxiom flows in via
    [gov_safe]).
    --------------------------------------------------------------------------- *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import Safety.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import InterpreterSpec.
From MashinGov Require Import DirectiveTotality.
From MashinGov Require Import GovernedMetaprogramming.

From ITree Require Import ITree.

From Coq Require Import List.
Import ListNotations.

Section MaintainCharterDev.

  (** The base I/O handler, exactly as in [Safety]/[InterpreterSpec]. *)
  Variable h : base_handler.

  (** The abstract hash type and the chaining function, exactly as in
      [InterpreterSpec]/[DirectiveTotality]. *)
  Variable Hash : Type.
  Variable compute_hash : string -> Hash -> Hash.

  Local Notation ISt := (InterpreterState Hash).
  Local Notation SRes := (StepResult Hash).

  (* ================================================================= *)
  (* The runtime step, reified as a Form, enacted by a fold             *)
  (* ================================================================= *)

  (** A runtime step decides ONE directive against the interpreter state,
      producing a governance decision + threaded state. This is the atom the
      runtime loop folds over. *)
  Definition RuntimeStep : Type := AnyDirective -> ISt -> SRes.

  (** The reference runtime step is exactly [InterpreterSpec]'s single-directive
      interpreter -- the spec that mirrors the Elixir [govern_and_execute/2]. *)
  Definition ref_step : RuntimeStep := @interp_any_directive Hash compute_hash.

  (** ENACTMENT: fold a reified single-step over the directive stream, threading
      state and SHORT-CIRCUITING on the first denial (fail-closed at the fold
      level -- nothing after a denied ask is enacted). This is the runtime loop
      expressed over an arbitrary reified step, so that "the runtime is a
      machine" becomes a statement about [enact_fold]. *)
  Fixpoint enact_fold (step : RuntimeStep) (ds : list AnyDirective) (st : ISt)
    : SRes :=
    match ds with
    | nil => StepOk Hash (@is_prev_hash Hash st) st
    | d :: rest =>
        match step d st with
        | StepOk _ _ st' => enact_fold step rest st'
        | StepDenied _ r => StepDenied Hash r
        end
    end.

  (** The runtime step function, REIFIED as a Form (data): a value that
      DESCRIBES the step, not a computation that performs it. This is the
      reflexive move of [GovernedMetaprogramming]: the runtime is a machine (a
      Form) whose ENACTMENT (materialization) is the fold above. *)
  Record RuntimeForm := mk_runtime_form { rf_step : RuntimeStep }.

  Definition denote_runtime_form (rf : RuntimeForm)
    : list AnyDirective -> ISt -> SRes :=
    enact_fold (rf_step rf).

  Definition ref_form : RuntimeForm := mk_runtime_form ref_step.

  (* ----------------------------------------------------------------- *)
  (* Fold behaviour (fail-closed at the fold level)                     *)
  (* ----------------------------------------------------------------- *)

  Lemma enact_fold_nil :
    forall step st,
      enact_fold step nil st = StepOk Hash (@is_prev_hash Hash st) st.
  Proof. reflexivity. Qed.

  Lemma enact_fold_cons_ok :
    forall step d rest st nh st',
      step d st = StepOk Hash nh st' ->
      enact_fold step (d :: rest) st = enact_fold step rest st'.
  Proof. intros step d rest st nh st' Hstep. simpl. rewrite Hstep. reflexivity. Qed.

  (** A denied ask HALTS the fold: nothing after it is enacted. This is the
      fail-closed property lifted from a single step ([interp_directive]) to the
      whole runtime loop. *)
  Theorem enact_denied_halts :
    forall step d rest st r,
      step d st = StepDenied Hash r ->
      enact_fold step (d :: rest) st = StepDenied Hash r.
  Proof. intros step d rest st r Hstep. simpl. rewrite Hstep. reflexivity. Qed.

  (* ----------------------------------------------------------------- *)
  (* (C) Faithfulness: enactment reproduces the reference interpreter   *)
  (* ----------------------------------------------------------------- *)

  (** The core new theorem: enacting the reified reference step over any stream
      reproduces the reference interpreter's decision fold EXACTLY. This is the
      "enact every machine faithfully" conjunct, under the definitional choice
      recorded at the top of the file. *)
  Theorem enact_fold_ref_faithful :
    forall ds st,
      enact_fold ref_step ds st = @interp_directives Hash compute_hash ds st.
  Proof.
    induction ds as [| d rest IH]; intros st.
    - reflexivity.
    - simpl. unfold ref_step.
      destruct (@interp_any_directive Hash compute_hash d st) eqn:E.
      + rewrite IH. reflexivity.
      + reflexivity.
  Qed.

  (** Same statement at the Form level: the runtime, held as a [RuntimeForm] and
      enacted, is faithful. *)
  Theorem runtime_form_enacts_faithfully :
    forall ds st,
      denote_runtime_form ref_form ds st
        = @interp_directives Hash compute_hash ds st.
  Proof.
    intros ds st. unfold denote_runtime_form, ref_form. simpl.
    apply enact_fold_ref_faithful.
  Qed.

  (* ----------------------------------------------------------------- *)
  (* The reified runtime Form is inert until materialized, and          *)
  (* materialization is governed (ties (C) back to the chokepoint (A)). *)
  (* ----------------------------------------------------------------- *)

  (** Materialization is a directive, exactly as in [GovernedMetaprogramming].
      The specific constructor is a detail; what matters is that it is a
      [DirectiveE] and therefore governed by [Gov h]. *)
  Variable materialize : RuntimeForm -> DirectiveE unit.

  (** Holding the runtime as a Form VALUE performs no effect (it is data). *)
  Theorem runtime_form_inert :
    forall rf : RuntimeForm,
      @gov_safe RuntimeForm false
        (interp (Gov h) (Ret rf : itree DirectiveE RuntimeForm)).
  Proof. intros rf. apply governed_interp_safe_false. Qed.

  (** Materializing (enacting) the runtime Form is GOVERNED: its effects factor
      through the same chokepoint as any other machine. The reflexive step --
      the runtime materializing itself -- is not a bypass. *)
  Theorem runtime_form_materialization_governed :
    forall rf : RuntimeForm,
      @gov_safe unit false (interp (Gov h) (trigger (materialize rf))).
  Proof. intros rf. apply governed_interp_safe_false. Qed.

  (* ----------------------------------------------------------------- *)
  (* (A), pointed at the single performer (single-effect-chokepoint:2)  *)
  (* ----------------------------------------------------------------- *)

  (** The no-bypass conjunct, named and pointed at ONE door.

      In this model the "single governed chokepoint" is not a metaphor: there is
      exactly one effect signature ([DirectiveE]) and exactly one handler
      ([Gov h]) that interprets it, and [Gov h] is defined ([Safety]) so that
      every effect is preceded by a [GovCheck] gate. So "effects factor through
      the same chokepoint (no bypass)" is, in the model, "every effect passes
      through the single handler [Gov h]" -- one door by construction, never a
      dispersed set. This theorem states exactly that for every executor program,
      INCLUDING the runtime's own reflexive step (a [RuntimeForm] enacted by
      [enact_fold]) whose materialization is governed by the same [Gov h]
      ([runtime_form_materialization_governed] above).

      The RUNNING-SYSTEM referent of that one modeled door is
      [MashinCore.Runtime.EffectPerformer]: step 1 (single-effect-chokepoint:1)
      unified effect PERFORMANCE into that single module, and step 2a routed
      governance mediation THROUGH it (a raw effect is refused unless an
      admitting decision's mediation frame is active at the performer,
      fail-closed). So after step 2 the no-bypass door is a single, named point
      in BOTH the proof ([Gov h]) and the deployed runtime ([EffectPerformer]) --
      which is what "point [no_bypass] at the unified performer" asks for. This
      is a REFERENT UPDATE, not a new obstacle: it is discharged by the same
      [governed_interp_safe_false] that conjunct (A) uses, so it introduces no
      axiom beyond the whitelisted [EqAxiom] that (A) already carries. *)
  Theorem no_bypass_single_effect_site :
    forall (R : Type) (t : itree DirectiveE R),
      @gov_safe R false (interp (Gov h) t).
  Proof. intros R t. apply governed_interp_safe_false. Qed.

  (* ================================================================= *)
  (* The maintain charter                                               *)
  (* ================================================================= *)

  (** (B3)'s conclusion for one ask [d] at state [st]: the ask's governed
      trace [interp (Gov h) (trigger d)], after its governance check answered
      with the reference interpreter's decision for [d] at [st], holds no IO
      permission and performs no IO event. Named so that
      [charter_b3_conclusion_needs_denial] below pins it to what the charter
      states: it is false for an allowed ask whose handler performs IO. *)
  Definition charter_b3_conclusion R (d : DirectiveE R) (st : ISt) : Prop :=
    answered_ask_performs_no_io h d
      (step_allows Hash (@interp_directive Hash compute_hash R d st)).

  (** The charter as a single Proposition with its three conjuncts. *)
  Definition maintain_charter : Prop :=
    (* (A) Effects factor through the single governed chokepoint (no bypass):
       every executor program's governed interpretation is gov_safe. The one
       modeled door is [Gov h]; its running-system referent, after
       single-effect-chokepoint step 2, is the single [EffectPerformer]
       (see [no_bypass_single_effect_site]). *)
    (forall R (t : itree DirectiveE R),
        @gov_safe R false (interp (Gov h) t))
    /\
    (* (B) No unanswered ask takes effect (fail-closed), in three parts. *)
    ( (* (B1) every effectful ask is DECIDED -- no silent third path. *)
      (forall R (d : DirectiveE R) (st : ISt),
          is_observability d = false ->
          (exists nh st',
              @interp_directive Hash compute_hash R d st = StepOk Hash nh st') \/
          (exists r,
              @interp_directive Hash compute_hash R d st = StepDenied Hash r))
      /\
      (* (B2) an ask whose capability is not granted is DENIED (default-deny). *)
      (forall R (d : DirectiveE R) (st : ISt) cap,
          capability_for_directive d = Some cap ->
          capability_allowed (@is_trust_level Hash st) cap
                             (@is_declared_caps Hash st) = false ->
          exists r, @interp_directive Hash compute_hash R d st = StepDenied Hash r)
      /\
      (* (B3) a denied ask performs NO I/O: on its own governed trace, after
         the check answered with the decision (deny), nothing performs IO. *)
      (forall R (d : DirectiveE R) (st : ISt) r,
          @interp_directive Hash compute_hash R d st = StepDenied Hash r ->
          charter_b3_conclusion R d st) )
    /\
    (* (C) the reified runtime step, enacted by folding over the stream,
       faithfully reproduces the reference interpreter. *)
    (forall ds st,
        denote_runtime_form ref_form ds st
          = @interp_directives Hash compute_hash ds st).

  (** The maintain charter holds. (A) and (B) are DISCHARGED by reuse of the
      existing safety / fail-closed theorems; (C) by [runtime_form_enacts_faithfully]. *)
  Theorem maintain_charter_holds : maintain_charter.
  Proof.
    unfold maintain_charter.
    refine (conj _ (conj (conj _ (conj _ _)) _)).
    - (* (A) no bypass -- Safety.v *)
      intros R t. apply governed_interp_safe_false.
    - (* (B1) every effectful ask is decided -- DirectiveTotality.no_escape_hatch *)
      intros R d st Hobs.
      exact (no_escape_hatch Hash compute_hash R d st Hobs).
    - (* (B2) default-deny -- DirectiveTotality.soundness_reverse *)
      intros R d st cap Hcap Hden.
      exact (soundness_reverse Hash compute_hash R d st cap Hcap Hden).
    - (* (B3) denied ask does no I/O -- InterpreterSpec.interp_directive_denied_no_io *)
      intros R d st r Hr. unfold charter_b3_conclusion.
      exact (interp_directive_denied_no_io Hash compute_hash h R d st r Hr).
    - (* (C) faithfulness over the fold -- NEW *)
      intros ds st. apply runtime_form_enacts_faithfully.
  Qed.

End MaintainCharterDev.

(** (B3) is not vacuous (GAP-11650): its conclusion FAILS for an ask the
    reference interpreter allows (an observability directive) when the handler
    performs IO. So the charter's (B3) holds only because of its denial
    hypothesis; a (B3) whose conclusion held for every ask would not compile
    against this lemma. *)
Theorem charter_b3_conclusion_needs_denial :
  forall (Hash : Type) (compute_hash : string -> Hash -> Hash)
         (st : InterpreterState Hash) (p : RecordStepParams),
    ~ charter_b3_conclusion one_io_handler Hash compute_hash unit (RecordStep p) st.
Proof.
  intros Hash compute_hash st p. unfold charter_b3_conclusion. cbn.
  apply allowed_ask_performs_io.
Qed.

(* -------------------------------------------------------------------------
   OPEN (honest scope of conjunct C, per spike 4).

   Conjunct (C) is proven under the definitional choice recorded at the top:
   "enact faithfully" = the reified single-step, folded over the stream,
   equals the REFERENCE decision fold [InterpreterSpec.interp_directives].
   That reference fold is the spec [InterpreterSpec] already relates to the
   Elixir interpreter (seL4/s2n-style: a functional spec, tested/extracted
   against the running code).

   VOCABULARY FIDELITY (GAP-5240) -- NOW CLOSED. The [ref_step] above decides via
   the legacy 8-constructor [TrustSpec.coq_Capability] enum, while GAP-506 migrated
   the DEPLOYED atom onto the [RuntimeVocab] STRING vocabulary. That divergence is
   closed in [MaintainCharterRuntimeVocab]: the charter is re-discharged over the
   runtime-faithful [rv_interp_directive] ([maintain_charter_runtimevocab_holds]),
   and [enum_ref_step_equiv_runtimevocab] proves this enum [ref_step] decides
   IDENTICALLY to that runtime reference -- same StepOk/StepDenied, same advanced
   hash, same denied capability under the [cap_to_string] spelling -- for every
   directive the enum represents, every trust level, and every declared set, with
   [mcp_call] the SOLE divergence (pinned by [enum_ref_step_mcp_is_the_sole_divergence]:
   the enum collapses mcp into machine.call, the runtime denies it as its own "mcp";
   the runtime is correct, ruled 2026-09-26). The enum ref_step is retained here as
   the historical reference; the deployed vocabulary is the one the charter now binds.

   What is NOT yet closed:

     1. Bridging "the reference fold" to "the actual COMPILED Elixir/BEAM
        runtime step" -- i.e. extracting [enact_fold]/[interp_directives] and
        running an Elixir-vs-OCaml differential so the theorem's [ref_step] is
        provably the step the resident runtime machine executes. This is the
        same extraction seam [InterpreterSpec] documents; it is engineering +
        a differential oracle, not a new Coq obstacle. (The runtime-faithful
        [rv_interp_directive] IS extracted and differential-tested against the
        BEAM/NIF atom in kore_interp_directive_differential_test.exs.)

     2. Enriching [RuntimeStep] beyond the governance-decision + hash-chain
        state to model the runtime's richer per-step effects (ask routing,
        standing resolution, scheduling) as they are lifted out of executor.ex
        onto the proven tier. Each such lift widens [ref_step] and re-discharges
        (C) at the new granularity; the fold shape and this proof carry over.

   Conjuncts (A) and (B) are complete and require no further work.
   ------------------------------------------------------------------------- *)
