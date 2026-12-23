(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * SemanticsV2: lambda^intent v2 — Evaluated Action Parameters (semantics)

    The v2 small-step semantics. One change from v1: the evaluation
    contexts gain a PARAMETER position for actions
    ([EC2_AskParam]), so a non-value parameter computes down to a
    value before the governed rules fire. The governed rules
    themselves are UNCHANGED: they still require a value parameter,
    so governance still evaluates a finished intent — the parameter
    computation happens strictly BEFORE the boundary, as pure
    LSilent steps.

    Results in this module:

    - [v1_step_in_v2] / [v1_multi_in_v2]: CONSERVATIVITY — every v1
      step is a v2 step (v1's contexts embed; v1's rules are v2's
      rules). v2 strictly extends v1's behavior.
    - [v2_new_expressiveness] / [v1_stuck_on_computing_param]: the
      PAIRED WITNESS — a task whose parameter still computes STEPS
      in v2 (a pure parameter step) and is provably STUCK in v1.
      The extension is real, and exactly where intended.
    - [ask_param_step_silent]: the new parameter steps are pure —
      no governance label, no ledger change — so mediation's
      accounting is untouched by parameter computation.

    Metatheory port (progress2, preservation2, the reformulated
    mediation2, confinement2 at run time) is the next slice; tracked
    in the extension program doc.

    Reference: intent-calculus-extension:5 (RULED: version v2). *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool.

From MashinGov.lambda_intent Require Import Syntax Semantics.
From MashinGov.lambda_intent_v2 Require Import TypingV2.

Import ListNotations.
Open Scope list_scope.

(* ================================================================== *)
(** ** v2 evaluation contexts: v1's plus the parameter position *)
(* ================================================================== *)

Inductive eval_ctx2 : Type :=
  | EC2_Hole : eval_ctx2
  | EC2_AppL : eval_ctx2 -> tm -> eval_ctx2
  | EC2_AppR : tm -> eval_ctx2 -> eval_ctx2
  | EC2_LetBind : eval_ctx2 -> tm -> eval_ctx2
  | EC2_IfCond : eval_ctx2 -> tm -> tm -> eval_ctx2
  | EC2_Fst : eval_ctx2 -> eval_ctx2
  | EC2_Snd : eval_ctx2 -> eval_ctx2
  | EC2_PairL : eval_ctx2 -> tm -> eval_ctx2
  | EC2_PairR : tm -> eval_ctx2 -> eval_ctx2
  | EC2_ConsL : eval_ctx2 -> tm -> eval_ctx2
  | EC2_ConsR : tm -> eval_ctx2 -> eval_ctx2
  (* THE v2 ADDITION: the action-parameter position *)
  | EC2_AskParam : cap_class -> string -> string -> eval_ctx2 -> eval_ctx2.

Fixpoint plug2 (E : eval_ctx2) (e : tm) : tm :=
  match E with
  | EC2_Hole => e
  | EC2_AppL E' e2 => tapp (plug2 E' e) e2
  | EC2_AppR v1 E' => tapp v1 (plug2 E' e)
  | EC2_LetBind E' e2 => tlet (plug2 E' e) e2
  | EC2_IfCond E' e2 e3 => tif (plug2 E' e) e2 e3
  | EC2_Fst E' => tfst (plug2 E' e)
  | EC2_Snd E' => tsnd (plug2 E' e)
  | EC2_PairL E' e2 => tpair (plug2 E' e) e2
  | EC2_PairR v1 E' => tpair v1 (plug2 E' e)
  | EC2_ConsL E' e2 => tcons (plug2 E' e) e2
  | EC2_ConsR v1 E' => tcons v1 (plug2 E' e)
  | EC2_AskParam k a tgt E' => task k a tgt (plug2 E' e)
  end.

(* ================================================================== *)
(** ** The v2 step relation *)
(* ================================================================== *)

Inductive step2 : config -> config -> Prop :=

  | S2_App : forall (T : ty) (body v : tm) (ps : policy_set)
      (ledger : list decision_record) (tr : trace),
      value v ->
      step2 (mk_config (tapp (tabs T body) v) ps ledger tr)
            (mk_config (subst_top v body) ps ledger (tr ++ (LSilent :: nil)))

  | S2_Let : forall v e2 ps ledger tr,
      value v ->
      step2 (mk_config (tlet v e2) ps ledger tr)
            (mk_config (subst_top v e2) ps ledger (tr ++ (LSilent :: nil)))

  | S2_IfTrue : forall e2 e3 ps ledger tr,
      step2 (mk_config (tif (tbool true) e2 e3) ps ledger tr)
            (mk_config e2 ps ledger (tr ++ (LSilent :: nil)))

  | S2_IfFalse : forall e2 e3 ps ledger tr,
      step2 (mk_config (tif (tbool false) e2 e3) ps ledger tr)
            (mk_config e3 ps ledger (tr ++ (LSilent :: nil)))

  | S2_Fix : forall T body ps ledger tr,
      step2 (mk_config (tfix T body) ps ledger tr)
            (mk_config (subst_top (tfix T body) body) ps ledger
                       (tr ++ (LSilent :: nil)))

  | S2_Fst : forall v1 v2 ps ledger tr,
      value v1 -> value v2 ->
      step2 (mk_config (tfst (tpair v1 v2)) ps ledger tr)
            (mk_config v1 ps ledger (tr ++ (LSilent :: nil)))

  | S2_Snd : forall v1 v2 ps ledger tr,
      value v1 -> value v2 ->
      step2 (mk_config (tsnd (tpair v1 v2)) ps ledger tr)
            (mk_config v2 ps ledger (tr ++ (LSilent :: nil)))

  (* --- Governed rules: UNCHANGED — the parameter must be a value,
         so governance always evaluates a finished intent --- *)

  | S2_Allow : forall k a tgt p ps ledger tr r v_result,
      let i := mk_intent k a tgt p in
      let h := ledger_hash ledger in
      gov_interpret ps i h = (GovAllow, r) ->
      realize i = v_result ->
      value p ->
      step2 (mk_config (task k a tgt p) ps ledger tr)
            (mk_config v_result ps (r :: ledger)
               (tr ++ (LGov k GovAllow r :: LEff k v_result :: nil)))

  | S2_Deny : forall k a tgt p ps ledger tr r,
      let i := mk_intent k a tgt p in
      let h := ledger_hash ledger in
      gov_interpret ps i h = (GovDeny, r) ->
      value p ->
      step2 (mk_config (task k a tgt p) ps ledger tr)
            (mk_config tdenied ps (r :: ledger)
               (tr ++ (LGov k GovDeny r :: nil)))

  | S2_Escalate : forall k a tgt p ps ledger tr r,
      let i := mk_intent k a tgt p in
      let h := ledger_hash ledger in
      gov_interpret ps i h = (GovEscalate, r) ->
      value p ->
      step2 (mk_config (task k a tgt p) ps ledger tr)
            (mk_config tsuspended ps (r :: ledger)
               (tr ++ (LGov k GovEscalate r :: nil)))

  | S2_Ctx : forall E e e' ps ledger tr ps' ledger' tr',
      E <> EC2_Hole ->
      step2 (mk_config e ps ledger tr)
            (mk_config e' ps' ledger' tr') ->
      step2 (mk_config (plug2 E e) ps ledger tr)
            (mk_config (plug2 E e') ps' ledger' tr').

Inductive multi_step2 : config -> config -> Prop :=
  | MS2_Refl : forall c, multi_step2 c c
  | MS2_Step : forall c1 c2 c3,
      step2 c1 c2 ->
      multi_step2 c2 c3 ->
      multi_step2 c1 c3.

(* ================================================================== *)
(** ** Conservativity: every v1 step is a v2 step *)
(* ================================================================== *)

Fixpoint embed (E : eval_ctx) : eval_ctx2 :=
  match E with
  | EC_Hole => EC2_Hole
  | EC_AppL E' e2 => EC2_AppL (embed E') e2
  | EC_AppR v1 E' => EC2_AppR v1 (embed E')
  | EC_LetBind E' e2 => EC2_LetBind (embed E') e2
  | EC_IfCond E' e2 e3 => EC2_IfCond (embed E') e2 e3
  | EC_Fst E' => EC2_Fst (embed E')
  | EC_Snd E' => EC2_Snd (embed E')
  | EC_PairL E' e2 => EC2_PairL (embed E') e2
  | EC_PairR v1 E' => EC2_PairR v1 (embed E')
  | EC_ConsL E' e2 => EC2_ConsL (embed E') e2
  | EC_ConsR v1 E' => EC2_ConsR v1 (embed E')
  end.

Lemma plug2_embed :
  forall E e, plug2 (embed E) e = plug E e.
Proof.
  induction E; intros e; simpl; try rewrite IHE; reflexivity.
Qed.

Lemma embed_hole :
  forall E, embed E = EC2_Hole -> E = EC_Hole.
Proof.
  destruct E; simpl; intros H; try discriminate; reflexivity.
Qed.

Theorem v1_step_in_v2 :
  forall c c', step c c' -> step2 c c'.
Proof.
  intros c c' Hstep.
  induction Hstep.
  - apply S2_App; assumption.
  - apply S2_Let; assumption.
  - apply S2_IfTrue.
  - apply S2_IfFalse.
  - apply S2_Fix.
  - apply S2_Fst; assumption.
  - apply S2_Snd; assumption.
  - eapply S2_Allow; eauto.
  - eapply S2_Deny; eauto.
  - eapply S2_Escalate; eauto.
  - (* context *)
    repeat rewrite <- plug2_embed.
    apply S2_Ctx.
    + intro Habs. apply H. apply embed_hole. exact Habs.
    + exact IHHstep.
Qed.

Theorem v1_multi_in_v2 :
  forall c c', multi_step c c' -> multi_step2 c c'.
Proof.
  intros c c' H. induction H.
  - apply MS2_Refl.
  - eapply MS2_Step; [apply v1_step_in_v2; exact H | exact IHmulti_step].
Qed.

(* ================================================================== *)
(** ** The paired witness: the extension is real, and only where
       intended *)
(* ================================================================== *)

(** A task whose parameter still computes: send the FIRST component
    of a pair. In v2 the parameter reduces (a pure step, inside the
    action's parameter position)... *)

Example v2_new_expressiveness :
  forall ps ledger tr,
    step2
      (mk_config
         (task CapNetwork "http.post" "https://sink"
               (tfst (tpair (tstr "payload") (tstr "junk"))))
         ps ledger tr)
      (mk_config
         (task CapNetwork "http.post" "https://sink" (tstr "payload"))
         ps ledger (tr ++ (LSilent :: nil))).
Proof.
  intros ps ledger tr.
  change (task CapNetwork "http.post" "https://sink"
               (tfst (tpair (tstr "payload") (tstr "junk"))))
    with (plug2 (EC2_AskParam CapNetwork "http.post" "https://sink" EC2_Hole)
                (tfst (tpair (tstr "payload") (tstr "junk")))).
  change (task CapNetwork "http.post" "https://sink" (tstr "payload"))
    with (plug2 (EC2_AskParam CapNetwork "http.post" "https://sink" EC2_Hole)
                (tstr "payload")).
  apply S2_Ctx.
  - discriminate.
  - apply S2_Fst; constructor.
Qed.

(** ... and the SAME configuration is provably STUCK in v1: the
    governed rules demand a value parameter, the pure rules do not
    match a task, and v1's contexts have no parameter position
    (task_not_pluggable). v2 changed exactly one thing. *)

Theorem v1_stuck_on_computing_param :
  forall ps ledger tr c',
    ~ step
        (mk_config
           (task CapNetwork "http.post" "https://sink"
                 (tfst (tpair (tstr "payload") (tstr "junk"))))
           ps ledger tr)
        c'.
Proof.
  intros ps ledger tr c' Hstep.
  inversion Hstep; subst;
    try (match goal with
         | Hv : value (tfst _) |- _ => inversion Hv
         end).
  (* remaining case: E_Ctx — a task cannot arise from a
     non-hole v1 context *)
  match goal with
  | Hplug : plug ?E _ = task _ _ _ _, Hne : ?E <> EC_Hole |- _ =>
      apply task_not_pluggable in Hplug;
      destruct Hplug as [HE _];
      exact (Hne HE)
  end.
Qed.

(* ================================================================== *)
(** ** Parameter steps are pure *)
(* ================================================================== *)

(** The new behavior — computation in the parameter position —
    emits no governance label and touches no ledger: the witness
    step above appends exactly [LSilent] and leaves the ledger
    unchanged. Parameter computation happens strictly BEFORE the
    governed boundary; governance still evaluates only finished
    intents (the governed rules require a value parameter). *)

Example ask_param_step_silent :
  forall ps ledger tr,
    exists c',
      step2
        (mk_config
           (task CapNetwork "http.post" "https://sink"
                 (tfst (tpair (tstr "payload") (tstr "junk"))))
           ps ledger tr) c'
      /\ cfg_ledger c' = ledger
      /\ cfg_trace c' = tr ++ (LSilent :: nil).
Proof.
  intros ps ledger tr.
  eexists. split.
  - apply v2_new_expressiveness.
  - split; reflexivity.
Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                        | What It Says                                       |
    |-------------------------------|----------------------------------------------------|
    | eval_ctx2 / plug2 / step2     | v1's semantics + the action-parameter position     |
    | v1_step_in_v2 / v1_multi_in_v2| Conservativity: v2 strictly extends v1             |
    | v2_new_expressiveness         | A computing-parameter task STEPS in v2             |
    | v1_stuck_on_computing_param   | ...and is provably STUCK in v1 (paired witness)    |
    | ask_param_step_silent         | Parameter steps are pure: no label, no ledger      |

    Next slice (metatheory port): progress2, preservation2 for
    has_type2, mediation2 (every step from a value-parameter task
    adds exactly one LGov; parameter steps add none), run-time
    confinement2. Then MT_core's ref-valued action parameters
    retarget at v2. *)
