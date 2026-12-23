(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MediationV2: Governance Survives the Extension

    The v2 mediation and soundness results: adding the parameter
    evaluation position does not open any path around governance.

    - [value_no_step2]: values are normal forms in v2 (needed
      because the new context could otherwise smuggle steps under a
      "finished" parameter).
    - [task_pluggable2]: the ONLY way a task decomposes into a
      non-hole context is through its parameter position — the v2
      replacement for v1's [task_not_pluggable], reformulated
      rather than falsified.
    - [mediation2]: v1's mandatory mediation, restated for v2: a
      step from an action with a FINISHED (value) parameter appends
      exactly one decision record, and its trace grows by exactly
      one governance label (plus the effect label when allowed).
      The parameter case cannot fire on a finished parameter
      (values do not step).
    - [eff_label_only_from_allow2] / [governance_soundness2]: the
      trace-level guarantee, ported: every NEW effect label in any
      v2 run is preceded by an Allow record in the trace. This is
      the statement that survives nested actions — in v2 an action
      may appear INSIDE another action's parameter, and its
      governance labels are accounted exactly like any other.
    - [nested_action_typed]: the showcase — an action consuming
      another action's result is now typeable, and BOTH capability
      classes surface in the outer capability set.

    Reference: intent-calculus-extension:5 (RULED: version v2);
    program doc docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool.

From MashinGov.lambda_intent Require Import Syntax Semantics.
From MashinGov.lambda_intent_v2 Require Import TypingV2 SemanticsV2.

Import ListNotations.
Open Scope list_scope.

(* ================================================================== *)
(** ** Values are normal forms in v2 *)
(* ================================================================== *)

(** A value seen through a context is a value in the hole. The v2
    contexts whose head constructor can be a value are exactly the
    pair/cons positions; every other context head (application,
    let, if, projections, task) is never a value. *)
Lemma value_plug2 :
  forall E e, value (plug2 E e) -> value e.
Proof.
  induction E; intros e0 Hval; simpl in Hval;
    try (inversion Hval; fail).
  - (* Hole *) exact Hval.
  - (* PairL *) inversion Hval; subst. eauto.
  - (* PairR *) inversion Hval; subst. eauto.
  - (* ConsL *) inversion Hval; subst. eauto.
  - (* ConsR *) inversion Hval; subst. eauto.
Qed.

(** Values do not step. In particular, a FINISHED action parameter
    admits no further parameter-position steps. *)
Lemma value_no_step2 :
  forall c c', step2 c c' -> ~ value (cfg_term c).
Proof.
  intros c c' Hstep.
  induction Hstep; simpl; intro Hval; try (inversion Hval; fail).
  (* S2_Ctx *)
  apply IHHstep. simpl.
  eapply value_plug2; eauto.
Qed.

(* ================================================================== *)
(** ** How a task decomposes in v2 *)
(* ================================================================== *)

(** v1's [task_not_pluggable] said a task decomposes only trivially.
    In v2 that is refined, not falsified: a task decomposes into a
    non-hole context ONLY through its parameter position. *)
Lemma task_pluggable2 :
  forall E e k a tgt p,
    plug2 E e = task k a tgt p ->
    E = EC2_Hole \/
    (exists E', E = EC2_AskParam k a tgt E' /\ p = plug2 E' e).
Proof.
  intros E e k a tgt p Hplug.
  destruct E; simpl in Hplug; try discriminate.
  - left. reflexivity.
  - right. inversion Hplug; subst. eexists. split; reflexivity.
Qed.

(* ================================================================== *)
(** ** Mediation, restated for v2 *)
(* ================================================================== *)

(** A step from an action with a FINISHED parameter is a governed
    step: exactly one decision record appended, exactly one
    governance label (plus the effect label when allowed). The
    parameter-position case cannot fire: the parameter is a value,
    and values do not step. *)
Theorem mediation2 :
  forall k a tgt p ps ledger tr c',
    value p ->
    step2 (mk_config (task k a tgt p) ps ledger tr) c' ->
    (exists r, cfg_ledger c' = r :: ledger)
    /\ (exists d r,
          cfg_trace c' = tr ++ (LGov k d r :: nil) \/
          cfg_trace c' = tr ++ (LGov k d r :: LEff k (cfg_term c') :: nil)).
Proof.
  intros k a tgt p ps ledger tr c' Hvp Hstep.
  inversion Hstep; subst; simpl.
  - (* S2_Allow *)
    split.
    + exists r. reflexivity.
    + exists GovAllow, r. right. reflexivity.
  - (* S2_Deny *)
    split.
    + exists r. reflexivity.
    + exists GovDeny, r. left. reflexivity.
  - (* S2_Escalate *)
    split.
    + exists r. reflexivity.
    + exists GovEscalate, r. left. reflexivity.
  - (* S2_Ctx: only the parameter position matches — but the
       parameter is a value, and values do not step *)
    match goal with
    | Hplug : plug2 ?E _ = task _ _ _ _,
      Hne : ?E <> EC2_Hole,
      Hinner : step2 _ _ |- _ =>
        destruct (task_pluggable2 _ _ _ _ _ _ Hplug)
          as [HE | [E'' [HE Hp]]];
        [ exact (False_ind _ (Hne HE))
        | subst; exfalso;
          apply (value_no_step2 _ _ Hinner); simpl;
          eapply value_plug2; eauto ]
    end.
Qed.

(* ================================================================== *)
(** ** Trace machinery, ported *)
(* ================================================================== *)

Lemma trace_monotone2_step :
  forall c c',
    step2 c c' ->
    exists suffix, cfg_trace c' = cfg_trace c ++ suffix.
Proof.
  intros c c' Hstep. induction Hstep; simpl;
    try (eexists; reflexivity).
  (* S2_Ctx *)
  destruct IHHstep as [suf Hsuf].
  exists suf. exact Hsuf.
Qed.

Lemma trace_monotone2 :
  forall c c',
    multi_step2 c c' ->
    exists suffix, cfg_trace c' = cfg_trace c ++ suffix.
Proof.
  intros c c' Hmulti. induction Hmulti.
  - exists nil. rewrite app_nil_r. reflexivity.
  - destruct (trace_monotone2_step _ _ H) as [s1 Hs1].
    destruct IHHmulti as [s2 Hs2].
    exists (s1 ++ s2). rewrite Hs2, Hs1. rewrite app_assoc. reflexivity.
Qed.

Lemma in_trace_persists2 :
  forall c c' l,
    multi_step2 c c' ->
    In l (cfg_trace c) ->
    In l (cfg_trace c').
Proof.
  intros c c' l Hmulti Hin.
  destruct (trace_monotone2 _ _ Hmulti) as [suf Hsuf].
  rewrite Hsuf. apply in_app_iff. left. exact Hin.
Qed.

(* ================================================================== *)
(** ** Effect labels only from Allow — including nested actions *)
(* ================================================================== *)

(** In v2 an action may appear INSIDE another action's parameter,
    and its governed step fires through the parameter context. The
    accounting is unchanged: every NEW effect label in the result
    trace has an Allow record in that trace. The context case is
    exactly the induction — nested governance is ordinary
    governance. *)
Lemma eff_label_only_from_allow2 :
  forall c c',
    step2 c c' ->
    forall k v,
      In (LEff k v) (cfg_trace c') ->
      ~ In (LEff k v) (cfg_trace c) ->
      exists r, In (LGov k GovAllow r) (cfg_trace c').
Proof.
  intros c c' Hstep.
  induction Hstep; intros k0 v0 Hin Hnotin; simpl in Hin, Hnotin |- *;
    try (exfalso; apply Hnotin;
         apply in_app_iff in Hin; destruct Hin as [Hin | Hin];
         [exact Hin |
          simpl in Hin;
          destruct Hin as [Hin | Hin]; [inversion Hin | contradiction]];
         fail).
  - (* S2_Allow *)
    apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + exfalso. apply Hnotin. exact Hin.
    + simpl in Hin. destruct Hin as [Hin | [Hin | Hin]].
      * inversion Hin.
      * inversion Hin; subst.
        exists r. apply in_app_iff. right. simpl. left. reflexivity.
      * contradiction.
  - (* S2_Ctx *)
    apply (IHHstep k0 v0); assumption.
Qed.

(** The multi-step statement: governance soundness for v2. *)
Theorem governance_soundness2 :
  forall c c',
    multi_step2 c c' ->
    forall k v,
      In (LEff k v) (cfg_trace c') ->
      ~ In (LEff k v) (cfg_trace c) ->
      exists r, In (LGov k GovAllow r) (cfg_trace c').
Proof.
  intros c c' Hmulti. induction Hmulti; intros k v Hin Hnotin.
  - exfalso. apply Hnotin. exact Hin.
  - destruct (In_dec label_eq_dec (LEff k v) (cfg_trace c2)) as [Hin2 | Hnotin2].
    + destruct (eff_label_only_from_allow2 _ _ H k v Hin2 Hnotin) as [r Hr].
      exists r. eapply in_trace_persists2; eauto.
    + apply (IHHmulti k v); auto.
Qed.

(* ================================================================== *)
(** ** The showcase: nested actions, both capabilities surfacing *)
(* ================================================================== *)

(** An action that sends the RESULT of another action — inexpressible
    in v1's typing, and the whole point of v2. Both capability
    classes appear in the outer capability set: the inner action's
    class through the parameter, the outer's own class through the
    union. Nothing about the composition is hidden from the type. *)
Example nested_action_typed :
  has_type2 nil
    (task CapEmail "send" "ops@example.com"
          (task CapNetwork "http.get" "https://status" (tstr "")))
    (TResponse CapEmail)
    (cap_union (cap_union cap_empty (cap_singleton CapNetwork))
               (cap_singleton CapEmail)).
Proof.
  eapply T2_Ask.
  eapply T2_Ask.
  apply T2_Str.
Qed.

(** And the composed capability set is exactly {CapNetwork, CapEmail}. *)
Example nested_action_caps :
  cap_union (cap_union cap_empty (cap_singleton CapNetwork))
            (cap_singleton CapEmail)
  = (CapNetwork :: CapEmail :: nil).
Proof. reflexivity. Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                       | What It Says                                        |
    |------------------------------|-----------------------------------------------------|
    | value_plug2 / value_no_step2 | Values are normal forms in v2                       |
    | task_pluggable2              | A task decomposes only through its parameter        |
    | mediation2                   | Finished-parameter action steps: exactly one record |
    | trace_monotone2 / persists2  | Traces only grow; labels persist                    |
    | eff_label_only_from_allow2   | New effects carry an Allow — nested actions too     |
    | governance_soundness2        | The multi-step guarantee for every v2 run           |
    | nested_action_typed / _caps  | Ask-in-ask is typed; BOTH classes surface           |

    Next: progress2 / preservation2 (the type-safety port), then
    MT_core's MSActionRef targets v2 and theorem B extends to
    data-flowing pipelines. *)
