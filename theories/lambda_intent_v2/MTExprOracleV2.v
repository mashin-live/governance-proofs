(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTExprOracleV2: Expressions as a Disclosed Pure Oracle (Growth Ladder Rung 5)

    The final rung of the MT_core growth ladder (program doc §6),
    and the one that makes "full mashinTalk" a DEFINED endpoint.
    mashinTalk's JS-like expression sublanguage never crosses the
    governance boundary — the settled design principle is that the
    grammar governs EFFECTS, not COMPUTATION. This rung turns that
    principle into proof architecture: the ENTIRE expression
    language enters the model as three abstract parameters

        oexpr      — the expression syntax (undisclosed)
        oexpr_ty   — its checker
        oeval      — its evaluator over the step environment

    under ONE disclosed hypothesis, [oeval_good]: evaluation
    yields a GOOD value (atomic, well-typed, capability-free) of
    the checked type. That hypothesis IS the purity discipline —
    the same seam shape as the realize oracle and the mask
    compiler. We never prove the expression evaluator; we prove
    the boundary around it, and the guarantees hold for EVERY
    expression language satisfying the discipline — today's, and
    every extension the language ever grows.

    The machine language over oracled expressions ([oflow]):
    compute steps, actions whose PARAMETERS are oracled
    expressions (subsuming literals and step refs), and branching
    — with [run_oflow] computing the governed run.

    Results, parametric in the expression language:

    - [run_oflow_good] (B1 as run soundness): the run's result is
      a good value of the machine's checked type.
    - [oflow_run_gov_confined]: every governance decision in every
      run is at a class the header declares — REGARDLESS of what
      the expressions compute. Notably this needs NO typing
      hypothesis at all: capability classes live only in action
      constructors, so expressions cannot even NAME a capability.
    - [oflow_run_eff_allowed]: mediation — effects are exactly the
      Allow-decided entries, in order.
    - THE RUNG'S THEOREM, [computation_unreceipted]: an
      action-free machine — arbitrary expression computation,
      arbitrary branching — leaves the ledger UNTOUCHED and a
      trace with no governance and no effects. Computation is
      free; only the boundary is governed. (This is the surface
      form of AuthorityNonAmplification's AECompute-preserves-
      envelope, closing the loop with the authority law.)
    - [Instantiation]: the concrete MT_core expression fragment
      (mt_expr / expr_ty / eexpr) satisfies the discipline —
      [eexpr_good] discharges the hypothesis — so every parametric
      theorem lands on the concrete machines of rungs 1-4. The
      oracle is not a hope; it is inhabited.

    Scope honesty: the parametric statements are about the RUNNER
    and the boundary discipline. The calculus multi-step
    correspondence (B2 proper) is a property of INSTANTIATIONS
    whose expressions elaborate to terms — proved for the concrete
    fragment in rungs 1-4; an abstract oexpr has no term to step.

    Reference: program doc §6, rung 5;
    docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool
  Arith.Arith
  Lia.

From MashinGov.lambda_intent Require Import
  Syntax Typing Semantics Metatheory MTCore MTCoreCorrespondence.
From MashinGov.lambda_intent_v2 Require Import
  TypingV2 SemanticsV2 MediationV2 ConfinementV2 MTCoreV2
  MTCoreCorrespondenceV2.

Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Section ExprOracle.

  (** The abstract expression language and its discipline. *)
  Variable oexpr : Type.
  Variable oexpr_ty : list ty -> oexpr -> option ty.
  Variable oeval : list tm -> oexpr -> tm.

  (** THE PURITY DISCIPLINE (disclosed TCB): over a good
      environment, evaluation yields a good value of the checked
      type — atomic, well-typed, capability-free. Everything below
      rests on this and nothing else about expressions. *)
  Hypothesis oeval_good :
    forall env tys0 e T,
      Forall2 good env tys0 ->
      oexpr_ty tys0 e = Some T ->
      good (oeval env e) T.

  (* ================================================================ *)
  (** ** Machines over oracled expressions *)
  (* ================================================================ *)

  Inductive ostep : Type :=
    | OCompute : oexpr -> ostep
    | OAction  : cap_class -> string -> string -> oexpr -> ostep.

  Inductive oflow : Type :=
    | ODone   : oexpr -> oflow
    | OStep   : ostep -> oflow -> oflow
    | ODecide : oexpr -> oflow -> oflow -> oflow.

  Fixpoint oflow_ty (outs : list ty) (f : oflow) : option ty :=
    match f with
    | ODone e => oexpr_ty outs e
    | OStep (OCompute e) rest =>
        match oexpr_ty outs e with
        | Some T => oflow_ty (outs ++ (T :: nil)) rest
        | None => None
        end
    | OStep (OAction k _ _ e) rest =>
        match oexpr_ty outs e with
        | Some _ => oflow_ty (outs ++ (TResponse k :: nil)) rest
        | None => None
        end
    | ODecide c t f' =>
        match oexpr_ty outs c, oflow_ty outs t, oflow_ty outs f' with
        | Some TBool, Some T1, Some T2 =>
            if ty_eq_dec T1 T2 then Some T1 else None
        | _, _, _ => None
        end
    end.

  Fixpoint oflow_caps_ok (caps : cap_set) (f : oflow) : bool :=
    match f with
    | ODone _ => true
    | OStep (OCompute _) rest => oflow_caps_ok caps rest
    | OStep (OAction k _ _ _) rest =>
        andb (cap_mem k caps) (oflow_caps_ok caps rest)
    | ODecide _ t f' =>
        andb (oflow_caps_ok caps t) (oflow_caps_ok caps f')
    end.

  (** Whether the machine crosses the boundary at all. *)
  Fixpoint action_free (f : oflow) : bool :=
    match f with
    | ODone _ => true
    | OStep (OCompute _) rest => action_free rest
    | OStep (OAction _ _ _ _) _ => false
    | ODecide _ t f' => andb (action_free t) (action_free f')
    end.

  (* ================================================================ *)
  (** ** The governed run *)
  (* ================================================================ *)

  Fixpoint run_oflow (ps : policy_set) (env : list tm)
    (ledger : list decision_record) (f : oflow)
    : tm * list decision_record * trace :=
    match f with
    | ODone e => (oeval env e, ledger, nil)
    | OStep (OCompute e) rest =>
        match run_oflow ps (env ++ oeval env e :: nil) ledger rest with
        | (v, l, tr) => (v, l, LSilent :: tr)
        end
    | OStep (OAction k a tgt e) rest =>
        let pv := oeval env e in
        let i := mk_intent k a tgt pv in
        let h := ledger_hash ledger in
        let d := eval_policy_set ps i in
        let r := mk_record i d "policy"%string h in
        match d with
        | GovAllow =>
            match run_oflow ps (env ++ realize i :: nil)
                    (r :: ledger) rest with
            | (v, l, tr) =>
                (v, l, LGov k GovAllow r
                         :: LEff k (realize i) :: LSilent :: tr)
            end
        | GovDeny =>
            match run_oflow ps (env ++ tdenied :: nil)
                    (r :: ledger) rest with
            | (v, l, tr) =>
                (v, l, LGov k GovDeny r :: LSilent :: tr)
            end
        | GovEscalate =>
            match run_oflow ps (env ++ tsuspended :: nil)
                    (r :: ledger) rest with
            | (v, l, tr) =>
                (v, l, LGov k GovEscalate r :: LSilent :: tr)
            end
        end
    | ODecide c t f' =>
        match oeval env c with
        | tbool true =>
            match run_oflow ps env ledger t with
            | (v, l, tr) => (v, l, LSilent :: tr)
            end
        | tbool false =>
            match run_oflow ps env ledger f' with
            | (v, l, tr) => (v, l, LSilent :: tr)
            end
        | _ => (tint 0, ledger, nil)
        end
    end.

  (* ================================================================ *)
  (** ** B1 as run soundness: the result is good at the checked type *)
  (* ================================================================ *)

  Lemma realize_good :
    forall i k, good (realize i) (TResponse k).
  Proof.
    intros i k.
    destruct (value_typed_response_shape (realize i) (intent_class i)
                cap_empty (realize_is_value i) (realize_well_typed i))
      as [-> | ->].
    - split; [constructor | apply T_Denied].
    - split; [constructor | apply T_Suspended].
  Qed.

  Lemma run_oflow_good :
    forall f ps env tys0 ledger T v ledger' tr,
      Forall2 good env tys0 ->
      oflow_ty tys0 f = Some T ->
      run_oflow ps env ledger f = (v, ledger', tr) ->
      good v T.
  Proof.
    induction f as [e | s rest IH | c t IHt f' IHf];
      intros ps env tys0 ledger T v ledger' tr Hf Hty Hrun;
      simpl in Hty; simpl in Hrun.
    - inversion Hrun; subst. eapply oeval_good; eauto.
    - destruct s as [e | k a tgt e].
      + destruct (oexpr_ty tys0 e) as [T' |] eqn:He; try discriminate.
        destruct (run_oflow ps (env ++ oeval env e :: nil) ledger rest)
          as [[vf lf] trf] eqn:Hrf.
        inversion Hrun; subst.
        eapply IH with (tys0 := tys0 ++ T' :: nil); eauto.
        apply Forall2_app; [exact Hf |].
        constructor; [| constructor].
        eapply oeval_good; eauto.
      + destruct (oexpr_ty tys0 e) as [Tp |] eqn:He; try discriminate.
        destruct (eval_policy_set ps
                    (mk_intent k a tgt (oeval env e))) eqn:Hd.
        * destruct (run_oflow ps
                      (env ++ realize (mk_intent k a tgt (oeval env e)) :: nil)
                      (_ :: ledger) rest) as [[vf lf] trf] eqn:Hrf.
          inversion Hrun; subst.
          eapply IH with (tys0 := tys0 ++ TResponse k :: nil); eauto.
          apply Forall2_app; [exact Hf |].
          constructor; [apply realize_good | constructor].
        * destruct (run_oflow ps (env ++ tdenied :: nil)
                      (_ :: ledger) rest) as [[vf lf] trf] eqn:Hrf.
          inversion Hrun; subst.
          eapply IH with (tys0 := tys0 ++ TResponse k :: nil); eauto.
          apply Forall2_app; [exact Hf |].
          constructor; [| constructor].
          split; [constructor | apply T_Denied].
        * destruct (run_oflow ps (env ++ tsuspended :: nil)
                      (_ :: ledger) rest) as [[vf lf] trf] eqn:Hrf.
          inversion Hrun; subst.
          eapply IH with (tys0 := tys0 ++ TResponse k :: nil); eauto.
          apply Forall2_app; [exact Hf |].
          constructor; [| constructor].
          split; [constructor | apply T_Suspended].
    - destruct (oexpr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
      destruct Tc; try discriminate.
      destruct (oflow_ty tys0 t) as [T1 |] eqn:Ht; try discriminate.
      destruct (oflow_ty tys0 f') as [T2 |] eqn:Hff; try discriminate.
      destruct (ty_eq_dec T1 T2) as [Heq |]; try discriminate.
      inversion Hty; subst.
      destruct (oeval_good env tys0 c TBool Hf Hc) as [Hcv Hct].
      destruct (value_typed_bool_shape _ _ (atomic_value _ Hcv) Hct)
        as [Hb | Hb]; rewrite Hb in Hrun.
      + destruct (run_oflow ps env ledger t) as [[vt lt] trt] eqn:Hrt.
        inversion Hrun; subst. eapply IHt; eauto.
      + destruct (run_oflow ps env ledger f') as [[vf lf] trf] eqn:Hrf.
        inversion Hrun; subst. eapply IHf; eauto.
  Qed.

  (* ================================================================ *)
  (** ** Confinement WITHOUT typing: expressions cannot even name a
         capability *)
  (* ================================================================ *)

  Theorem oflow_run_gov_confined :
    forall f caps ps env ledger v ledger' tr,
      oflow_caps_ok caps f = true ->
      run_oflow ps env ledger f = (v, ledger', tr) ->
      forall k d r, In (LGov k d r) tr -> cap_mem k caps = true.
  Proof.
    induction f as [e | s rest IH | c t IHt f' IHf];
      intros caps ps env ledger v ledger' tr Hcaps Hrun k d r Hin;
      simpl in Hcaps; simpl in Hrun.
    - inversion Hrun; subst. contradiction.
    - destruct s as [e | k0 a tgt e].
      + destruct (run_oflow ps (env ++ oeval env e :: nil) ledger rest)
          as [[vf lf] trf] eqn:Hrf.
        inversion Hrun; subst.
        destruct Hin as [Hin | Hin]; [discriminate |].
        eapply IH; eauto.
      + apply andb_prop in Hcaps. destruct Hcaps as [Hk Hrest].
        destruct (eval_policy_set ps
                    (mk_intent k0 a tgt (oeval env e))) eqn:Hd.
        * destruct (run_oflow ps (env ++ _ :: nil) (_ :: ledger) rest)
            as [[vf lf] trf] eqn:Hrf.
          inversion Hrun; subst.
          destruct Hin as [Hin | [Hin | [Hin | Hin]]];
            try discriminate.
          -- injection Hin as <- <- <-. exact Hk.
          -- eapply IH; eauto.
        * destruct (run_oflow ps (env ++ tdenied :: nil)
                      (_ :: ledger) rest) as [[vf lf] trf] eqn:Hrf.
          inversion Hrun; subst.
          destruct Hin as [Hin | [Hin | Hin]]; try discriminate.
          -- injection Hin as <- <- <-. exact Hk.
          -- eapply IH; eauto.
        * destruct (run_oflow ps (env ++ tsuspended :: nil)
                      (_ :: ledger) rest) as [[vf lf] trf] eqn:Hrf.
          inversion Hrun; subst.
          destruct Hin as [Hin | [Hin | Hin]]; try discriminate.
          -- injection Hin as <- <- <-. exact Hk.
          -- eapply IH; eauto.
    - apply andb_prop in Hcaps. destruct Hcaps as [Hct Hcf].
      destruct (oeval env c) as
        [| b | | | | | | | | | | | | | | |] eqn:Hc;
        try (inversion Hrun; subst; contradiction).
      destruct b.
      + destruct (run_oflow ps env ledger t) as [[vt lt] trt] eqn:Hrt.
        inversion Hrun; subst.
        destruct Hin as [Hin | Hin]; [discriminate |].
        eapply IHt; eauto.
      + destruct (run_oflow ps env ledger f') as [[vf lf] trf] eqn:Hrf.
        inversion Hrun; subst.
        destruct Hin as [Hin | Hin]; [discriminate |].
        eapply IHf; eauto.
  Qed.

  (* ================================================================ *)
  (** ** Mediation *)
  (* ================================================================ *)

  Theorem oflow_run_eff_allowed :
    forall f ps env ledger v ledger' tr,
      run_oflow ps env ledger f = (v, ledger', tr) ->
      eff_classes tr = allowed_of (gov_pairs tr).
  Proof.
    induction f as [e | s rest IH | c t IHt f' IHf];
      intros ps env ledger v ledger' tr Hrun; simpl in Hrun.
    - inversion Hrun; subst. reflexivity.
    - destruct s as [e | k a tgt e].
      + destruct (run_oflow ps (env ++ oeval env e :: nil) ledger rest)
          as [[vf lf] trf] eqn:Hrf.
        inversion Hrun; subst.
        change (eff_classes (LSilent :: trf)) with (eff_classes trf).
        change (gov_pairs (LSilent :: trf)) with (gov_pairs trf).
        eapply IH; eauto.
      + destruct (eval_policy_set ps
                    (mk_intent k a tgt (oeval env e))) eqn:Hd.
        * destruct (run_oflow ps (env ++ _ :: nil) (_ :: ledger) rest)
            as [[vf lf] trf] eqn:Hrf.
          inversion Hrun; subst.
          cbn [eff_classes gov_pairs allowed_of].
          f_equal. eapply IH; eauto.
        * destruct (run_oflow ps (env ++ tdenied :: nil)
                      (_ :: ledger) rest) as [[vf lf] trf] eqn:Hrf.
          inversion Hrun; subst.
          cbn [eff_classes gov_pairs allowed_of].
          eapply IH; eauto.
        * destruct (run_oflow ps (env ++ tsuspended :: nil)
                      (_ :: ledger) rest) as [[vf lf] trf] eqn:Hrf.
          inversion Hrun; subst.
          cbn [eff_classes gov_pairs allowed_of].
          eapply IH; eauto.
    - destruct (oeval env c) as
        [| b | | | | | | | | | | | | | | |] eqn:Hc;
        try (inversion Hrun; subst; reflexivity).
      destruct b.
      + destruct (run_oflow ps env ledger t) as [[vt lt] trt] eqn:Hrt.
        inversion Hrun; subst.
        change (eff_classes (LSilent :: trt)) with (eff_classes trt).
        change (gov_pairs (LSilent :: trt)) with (gov_pairs trt).
        eapply IHt; eauto.
      + destruct (run_oflow ps env ledger f') as [[vf lf] trf] eqn:Hrf.
        inversion Hrun; subst.
        change (eff_classes (LSilent :: trf)) with (eff_classes trf).
        change (gov_pairs (LSilent :: trf)) with (gov_pairs trf).
        eapply IHf; eauto.
  Qed.

  (* ================================================================ *)
  (** ** THE RUNG'S THEOREM: computation is free *)
  (* ================================================================ *)

  (** An action-free machine — arbitrary expression computation,
      arbitrary branching, over ANY expression language satisfying
      the discipline — leaves the ledger untouched, no governance
      entries, no effects. Only the boundary is governed. *)
  Theorem computation_unreceipted :
    forall f ps env ledger v ledger' tr,
      action_free f = true ->
      run_oflow ps env ledger f = (v, ledger', tr) ->
      ledger' = ledger
      /\ gov_pairs tr = nil
      /\ eff_classes tr = nil.
  Proof.
    induction f as [e | s rest IH | c t IHt f' IHf];
      intros ps env ledger v ledger' tr Hfree Hrun;
      simpl in Hfree; simpl in Hrun.
    - inversion Hrun; subst. repeat split; reflexivity.
    - destruct s as [e | k a tgt e]; [| discriminate].
      destruct (run_oflow ps (env ++ oeval env e :: nil) ledger rest)
        as [[vf lf] trf] eqn:Hrf.
      inversion Hrun; subst.
      destruct (IH _ _ _ _ _ _ Hfree Hrf)
        as [Hl [Hg He]].
      repeat split; simpl; assumption.
    - apply andb_prop in Hfree. destruct Hfree as [Hft Hff].
      destruct (oeval env c) as
        [| b | | | | | | | | | | | | | | |] eqn:Hc;
        try (inversion Hrun; subst; repeat split; reflexivity).
      destruct b.
      + destruct (run_oflow ps env ledger t) as [[vt lt] trt] eqn:Hrt.
        inversion Hrun; subst.
        destruct (IHt _ _ _ _ _ _ Hft Hrt)
          as [Hl [Hg He]].
        repeat split; simpl; assumption.
      + destruct (run_oflow ps env ledger f') as [[vf lf] trf] eqn:Hrf.
        inversion Hrun; subst.
        destruct (IHf _ _ _ _ _ _ Hff Hrf)
          as [Hl [Hg He]].
        repeat split; simpl; assumption.
  Qed.

End ExprOracle.

(* ================================================================== *)
(** ** The oracle is inhabited: the concrete fragment instantiates *)
(* ================================================================== *)

(** MT_core's concrete expressions (literals and step refs, with
    checker [expr_ty] and evaluator [eexpr]) satisfy the purity
    discipline — [eexpr_good] IS the hypothesis. Every parametric
    theorem above lands on the concrete machines of rungs 1-4. *)

Definition mt_oeval (env : list tm) (e : mt_expr) : tm := eexpr env 0 e.

Lemma mt_oeval_good :
  forall env tys0 e T,
    Forall2 good env tys0 ->
    expr_ty tys0 e = Some T ->
    good (mt_oeval env e) T.
Proof.
  intros. eapply eexpr_good; eauto.
Qed.

(** The discharged instances, by name. *)
Definition mt_confined :=
  oflow_run_gov_confined mt_expr mt_oeval.

Definition mt_mediated :=
  oflow_run_eff_allowed mt_expr mt_oeval.

Definition mt_computation_unreceipted :=
  computation_unreceipted mt_expr mt_oeval.

Definition mt_run_good :=
  run_oflow_good mt_expr expr_ty mt_oeval mt_oeval_good.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                        | What It Says                                            |
    |-------------------------------|---------------------------------------------------------|
    | oexpr / oexpr_ty / oeval      | The WHOLE expression language, as three parameters      |
    | oeval_good (hypothesis)       | The purity discipline — the disclosed TCB seam          |
    | oflow / run_oflow             | Machines and runs over oracled expressions              |
    | run_oflow_good                | B1 as run soundness, parametric                         |
    | oflow_run_gov_confined        | Confinement with NO typing: expressions can't name caps |
    | oflow_run_eff_allowed         | Mediation, parametric                                   |
    | computation_unreceipted       | THE RUNG: computation is free; only the boundary governs|
    | mt_* instances                | The concrete fragment discharges the hypothesis         |

    THE GROWTH LADDER IS COMPLETE AS SCOPED: branching flows (1),
    bounded iteration (2a), general recursion (2b), approvals (3),
    machine calls (4), and expressions as a disclosed pure oracle
    (5). "Full mashinTalk" for theorem B is now a defined endpoint:
    every boundary-crossing construct is in the model; every pure
    construct sits behind [oeval_good]. What remains is Track 2's
    conformance oracle and per-construct refinements as the OSI
    paper requires. *)
