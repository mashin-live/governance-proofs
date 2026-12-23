(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * OracleNeutrality: Cognitive-Engine Neutrality of the Governed Boundary

    Machine-checked support for the cognitive-engine-neutrality claim
    (P9 dependent claim 1; see
    docs/patent/2026-06-22_P9_DEPENDENT_CLAIMS_PRIOR_ART_ASSESSMENT.md and
    docs/architecture/2026-06-21_ADR_COGNITIVE_ENGINE_NEUTRALITY.md).

    CLAIM. "mashin governs the boundary around a reasoner, not the
    reasoner's method. Swap the cognitive engine (LLM, symbolic planner,
    constraint solver, learned world model) and the governance boundary,
    its decisions, and its pre-execution inspection are unchanged."

    MODELING. A reasoning engine is the thing that answers a machine's
    directive queries -- in this development, exactly the [base_handler]
    (it supplies the response to a [DirectiveE] event, e.g. the [LLMCall]
    response in Oracle.v). So SUBSTITUTING THE ENGINE = substituting [h].
    The emitted plan is a value [t : itree DirectiveE R] (the ADR's "the
    reasoner's output is just a value"); governance is the fixed operator
    [Gov] applied to that value.

    WHAT IS TRUE (and proved here):

    1. [safety_invariant_under_engine] -- for ANY two engines, the
       governed run is [gov_safe]. Swapping the engine never breaks the
       guarantee. (Immediate from Safety.governed_interp_safe, which is
       already universally quantified over the handler -- engine-neutrality
       of SAFETY is latent in the architecture; this states it.)

    2. [three_engine_safety] -- the same for four named engines over an
       oracle program: the formal shadow of the GAP-642 three-engine demo.

    3. [governance_skeleton_engine_independent] -- BY CONSTRUCTION, the
       admission gate [pre_governance] and the post-effect recording
       [post_governance] that [Gov] wraps around every directive do not
       mention the engine; the engine appears ONLY inside [lift_io (h R d)],
       which emits only IOE events, never a governance (GovE) event. The
       engine is structurally incapable of influencing a governance
       decision -- a stronger anti-bypass statement than trace equality.

    4. [first_governance_check_engine_independent] -- every engine's
       governed handling of a directive BEGINS with the same governance
       check (TrustCheck) before any effect; the engine cannot precede,
       skip, or alter the gate.

    WHAT IS *NOT* TRUE (important honesty, corrects an earlier sketch):
    full equality of the emitted GovE-decision trace across engines is
    FALSE in general. If one engine's response to a directive DIVERGES
    (non-terminating [lift_io (h R d)]), the post-effect [post_governance]
    stage is never reached, so its events do not appear -- whereas a
    terminating engine's run does reach them. The governance DECISIONS are
    engine-independent up to the admission gate and the per-directive
    skeleton (3, 4); the post-effect recording is, correctly, contingent on
    the effect actually completing. This matches ADR Risk #3/#4
    (effectful/non-deterministic deliberation) and is the right boundary:
    governance is invariant to the engine; the audit faithfully records
    what actually happened.

    Dependencies: Governance.v, Safety.v, Completeness.v, Oracle.v. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import Safety.
From MashinGov Require Import Completeness.
From MashinGov Require Import Oracle.

From ITree Require Import ITree Eq.Eqit.
From Paco Require Import paco.

(* ================================================================= *)
(* An engine is a base_handler                                         *)
(* ================================================================= *)

(** A [reasoning_engine] is anything that can answer the machine's
    directive queries. This is precisely [base_handler]. The four species
    named in the claim (LLM / planner / solver / world model) are four
    inhabitants of this same type; they differ only in HOW they compute a
    response, not in the interface they present to governance. *)
Definition reasoning_engine := base_handler.

(* ================================================================= *)
(* (1) Safety invariance under engine substitution                     *)
(* ================================================================= *)

(** For any emitted plan [t] and ANY two engines [e1] [e2], the governed
    interpretation under each is [gov_safe]: governance safety does not
    depend on which engine produced/answers the plan. The machine-checked
    statement of "swap the brain, the boundary still holds." *)
Theorem safety_invariant_under_engine :
  forall (e1 e2 : reasoning_engine) (R : Type) (t : itree DirectiveE R),
    @gov_safe R false (interp (Gov e1) t) /\
    @gov_safe R false (interp (Gov e2) t).
Proof.
  intros e1 e2 R t. split.
  - apply governed_interp_safe.
  - apply governed_interp_safe.
Qed.

(** Specialized to oracle (LLMCall-emitting) programs: the same machine,
    run under any engine, stays governed -- the formal shadow of the
    GAP-642 three-engine demo. *)
Corollary three_engine_safety :
  forall (llm planner solver world_model : reasoning_engine)
         (p : oracle_program) (fuel : nat) (pc : label),
    @gov_safe unit false (interp (Gov llm)         (translate_oracle_program p fuel pc)) /\
    @gov_safe unit false (interp (Gov planner)     (translate_oracle_program p fuel pc)) /\
    @gov_safe unit false (interp (Gov solver)      (translate_oracle_program p fuel pc)) /\
    @gov_safe unit false (interp (Gov world_model) (translate_oracle_program p fuel pc)).
Proof.
  intros. repeat split; apply governed_oracle_completeness.
Qed.

(* ================================================================= *)
(* (3) Governance skeleton is engine-independent (by construction)     *)
(* ================================================================= *)

(** The continuation [Gov] wraps around the base effect for a directive
    [d]: admission gate, then (if admitted) the lifted base effect, then
    post-effect recording. Only [lift_io (h R d)] mentions the engine. *)
Definition gov_cont (h : reasoning_engine) (R : Type) (d : DirectiveE R)
  : bool -> itree GovIOE R :=
  fun ok =>
    if ok
    then ITree.bind (lift_io (h R d))
           (fun r => ITree.bind post_governance (fun _ => ret r))
    else ITree.spin.

(** [Gov h R d] is exactly [pre_governance] followed by [gov_cont h R d].
    The admission gate [pre_governance] is a CLOSED term: it does not take,
    and cannot read, the engine [h]. Hence for any two engines the governed
    handling of a directive shares the identical admission gate, and the
    engine is confined to the [lift_io (h R d)] subterm inside [gov_cont],
    which emits only IOE events -- never a GovE (governance) event. The
    engine is structurally incapable of influencing a governance decision. *)
Theorem governance_skeleton_engine_independent :
  forall (e1 e2 : reasoning_engine) (R : Type) (d : DirectiveE R),
    Gov e1 R d = ITree.bind pre_governance (gov_cont e1 R d) /\
    Gov e2 R d = ITree.bind pre_governance (gov_cont e2 R d).
Proof.
  intros e1 e2 R d. split; reflexivity.
Qed.

(* ================================================================= *)
(* (4) Every engine hits the same first governance check               *)
(* ================================================================= *)

(** Before any effect, the governed handling of a directive [d] begins,
    for EVERY engine, with the same governance check: [GovCheck TrustCheck].
    The engine cannot precede, skip, or alter the gate -- the two runs
    differ only in their continuations [k1]/[k2], i.e. in what happens
    AFTER the gate. *)
Theorem first_governance_check_engine_independent :
  forall (e1 e2 : reasoning_engine) (R : Type) (d : DirectiveE R),
    exists k1 k2,
      Gov e1 R d ≅ Vis (inl1 (GovCheck TrustCheck)) k1 /\
      Gov e2 R d ≅ Vis (inl1 (GovCheck TrustCheck)) k2.
Proof.
  intros e1 e2 R d.
  do 2 eexists. split.
  - unfold Gov, pre_governance, gov_check.
    rewrite bind_bind, bind_trigger. reflexivity.
  - unfold Gov, pre_governance, gov_check.
    rewrite bind_bind, bind_trigger. reflexivity.
Qed.
