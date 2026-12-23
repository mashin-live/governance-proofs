(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTCoreCorrespondenceV2: The Exact-Sequence Theorem for Pipelines (B2 for v2)

    The run of ANY well-formed MT_core v2 machine — ref-parameter
    actions included — is COMPUTED by the machine's text and the
    policy, and realized step for step by the v2 governed
    semantics.

    - [run_flow2] computes, from the machine's steps and a policy
      set, the run's final value, ledger, and full trace. For a
      ref-parameter action the fired intent's parameter is the
      REFERENCED STEP'S ACTUAL OUTPUT — data flow is inside the
      computed intent, where governance sees it.
    - [machine_runs2] (the main theorem): the elaborated machine
      multi-steps under step2 to exactly that value, ledger, and
      trace. Every well-formed v2 machine, every policy.
    - [run_flow_gov_classes2]: the trace's governance CLASSES are
      exactly the machine's action steps' classes, same order — a
      pure function of the machine TEXT alone. Which actions govern,
      and in what order, is determined before any data flows.
    - [run_flow_eff_allowed2]: the trace's effect classes are
      exactly the Allow-decided governance entries, in order — the
      trace-internal mediation law, computed.
    - [intent_machine_correspondence2]: THE CAPSTONE — text +
      policy determine the entire run, its governance sequence, and
      its effects, for data-flowing pipelines.
    - [pipeline_flows_data]: the showcase, fully computed — running
      the fetch-then-email pipeline under the allow-all policy
      set yields a five-label trace in which the SECOND action's
      recorded intent carries the FIRST action's realized response
      as its parameter. The data flow is in the receipt.

    What changed from v1's B2 and why: v1's [action_pairs] made the
    governance DECISIONS a pure function of (text, policy) because
    every action parameter was a literal. In v2 an action's
    parameter can be an earlier step's output, so its intent — and
    hence the policy's decision on it — depends on data the run
    computes. That is the feature: governance evaluates REAL
    parameters. The decisions are still fully determined by text +
    policy, but through [run_flow2] (which computes the data) —
    exactly what [machine_runs2] states. The class sequence remains
    text-pure ([run_flow_gov_classes2]), and mediation remains
    trace-internal ([run_flow_eff_allowed2]).

    Axiom note: the run theorem inherits the calculus's disclosed
    realize-oracle trust base (allowed actions bind the oracle's
    response). The trace lemmas are computations over [run_flow2].

    Reference: intent-calculus-extension:5 (RULED: version v2);
    program doc docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool
  Arith.Arith
  Lia.

From MashinGov.lambda_intent Require Import
  Syntax Typing Semantics Metatheory MTCore MTCoreCorrespondence.
From MashinGov.lambda_intent_v2 Require Import
  TypingV2 SemanticsV2 MTCoreV2.

Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(* ================================================================== *)
(** ** Multi-step transitivity, v2 *)
(* ================================================================== *)

Lemma multi_trans2 :
  forall a b c, multi_step2 a b -> multi_step2 b c -> multi_step2 a c.
Proof.
  intros a b c H. induction H; intros; eauto using MS2_Step.
Qed.

(* ================================================================== *)
(** ** Environment-based elaboration, v2 *)
(* ================================================================== *)

(** [eexpr] (MTCoreCorrespondence.v) is reused verbatim — v2 adds
    no expression forms. The step elaborator gains the
    MS2ActionRef case: the parameter position holds the resolved
    reference. *)

Definition estep2 (env : list tm) (d : nat) (s : mt_step2) : tm :=
  match s with
  | MS2Compute e => eexpr env d e
  | MS2Action k a tgt p => task k a tgt (elab_lit p)
  | MS2ActionRef k a tgt g => task k a tgt (eexpr env d (MERef g))
  | MS2Decide c t f =>
      tif (eexpr env d c) (eexpr env d t) (eexpr env d f)
  end.

Fixpoint eelab2 (env : list tm) (d : nat) (ss : list mt_step2) : tm :=
  match ss with
  | nil => tint 0
  | s :: nil => estep2 env d s
  | s :: rest => tlet (estep2 env d s) (eelab2 env (S d) rest)
  end.

Lemma estep2_nil : forall d s, estep2 nil d s = elab_step2 d s.
Proof.
  intros d s. destruct s; unfold estep2, elab_step2;
    repeat rewrite eexpr_nil; reflexivity.
Qed.

Lemma eelab2_nil : forall ss d, eelab2 nil d ss = elab_steps2 d ss.
Proof.
  induction ss as [| s rest IH]; intros d; simpl.
  - reflexivity.
  - destruct rest as [| s2 rest'].
    + apply estep2_nil.
    + rewrite estep2_nil. rewrite IH. reflexivity.
Qed.

(* ================================================================== *)
(** ** Reference bounds, v2 *)
(* ================================================================== *)

Definition step_ok2 (bound : nat) (s : mt_step2) : bool :=
  match s with
  | MS2Compute e => expr_ok bound e
  | MS2Action _ _ _ _ => true
  | MS2ActionRef _ _ _ g => expr_ok bound (MERef g)
  | MS2Decide c t f =>
      andb (expr_ok bound c) (andb (expr_ok bound t) (expr_ok bound f))
  end.

Fixpoint flow_ok2 (bound : nat) (ss : list mt_step2) : bool :=
  match ss with
  | nil => true
  | s :: rest => andb (step_ok2 bound s) (flow_ok2 (S bound) rest)
  end.

Lemma steps_ty2_flow_ok2 :
  forall ss tys0 tys,
    steps_ty2 tys0 ss = Some tys ->
    flow_ok2 (List.length tys0) ss = true.
Proof.
  induction ss as [| s rest IH]; intros tys0 tys H; simpl in *.
  - reflexivity.
  - destruct (step_ty2 tys0 s) as [T |] eqn:Hs; try discriminate.
    apply andb_true_intro. split.
    + destruct s as [e | k a tgt p | k a tgt g | c t f]; simpl in *.
      * eapply expr_ty_expr_ok; eauto.
      * reflexivity.
      * destruct (nth_error tys0 g) as [Tp |] eqn:Hg; try discriminate.
        apply Nat.ltb_lt. apply nth_error_Some. congruence.
      * destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
        destruct Tc; try discriminate.
        destruct (expr_ty tys0 t) as [T1 |] eqn:Ht; try discriminate.
        destruct (expr_ty tys0 f) as [T2 |] eqn:Hff; try discriminate.
        apply andb_true_intro. split.
        -- eapply expr_ty_expr_ok; eauto.
        -- apply andb_true_intro. split;
             eapply expr_ty_expr_ok; eauto.
    + assert (Hrec : flow_ok2 (List.length (tys0 ++ T :: nil)) rest = true)
        by (eapply IH; exact H).
      rewrite app_length in Hrec. simpl in Hrec.
      replace (List.length tys0 + 1) with (S (List.length tys0)) in Hrec by lia.
      exact Hrec.
Qed.

(* ================================================================== *)
(** ** The substitution lemma, v2 *)
(* ================================================================== *)

Section SubstElab2.

  Variable v : tm.
  Hypothesis Hv_shift : forall d c, shift d c v = v.
  Variable env : list tm.
  Hypothesis Henv_subst :
    Forall (fun w => forall x s, subst x s w = w) env.

  Lemma subst_estep2 :
    forall s y,
      step_ok2 (S (List.length env) + y) s = true ->
      subst y v (estep2 env (S y) s) = estep2 (env ++ v :: nil) y s.
  Proof.
    intros s y Hok.
    destruct s as [e | k a tgt p | k a tgt g | c t f];
      unfold step_ok2 in Hok; unfold estep2.
    - apply subst_eexpr; assumption.
    - cbn [subst]. rewrite subst_elab_lit. reflexivity.
    - cbn [subst]. f_equal. apply subst_eexpr; assumption.
    - cbn [subst].
      apply andb_prop in Hok. destruct Hok as [Hc Hok].
      apply andb_prop in Hok. destruct Hok as [Ht Hf].
      rewrite (subst_eexpr v env Henv_subst c y Hc).
      rewrite (subst_eexpr v env Henv_subst t y Ht).
      rewrite (subst_eexpr v env Henv_subst f y Hf).
      reflexivity.
  Qed.

  Lemma subst_eelab2 :
    forall ss x,
      flow_ok2 (S (List.length env) + x) ss = true ->
      subst x v (eelab2 env (S x) ss) = eelab2 (env ++ v :: nil) x ss.
  Proof.
    induction ss as [| s rest IH]; intros x Hok.
    - reflexivity.
    - simpl in Hok. apply andb_prop in Hok. destruct Hok as [Hs Hrest].
      destruct rest as [| s2 rest'].
      + apply subst_estep2. exact Hs.
      + change (eelab2 env (S x) (s :: s2 :: rest'))
          with (tlet (estep2 env (S x) s)
                     (eelab2 env (S (S x)) (s2 :: rest'))).
        change (eelab2 (env ++ v :: nil) x (s :: s2 :: rest'))
          with (tlet (estep2 (env ++ v :: nil) x s)
                     (eelab2 (env ++ v :: nil) (S x) (s2 :: rest'))).
        cbn [subst].
        rewrite (subst_estep2 s x Hs).
        rewrite Hv_shift.
        assert (Hrest' :
            flow_ok2 (S (List.length env) + S x) (s2 :: rest') = true).
        { replace (S (List.length env) + S x)
            with (S (S (List.length env) + x)) by lia.
          exact Hrest. }
        rewrite (IH (S x) Hrest').
        reflexivity.
  Qed.

End SubstElab2.

(* ================================================================== *)
(** ** The run, computed *)
(* ================================================================== *)

(** The intent a ref-parameter action fires with: its parameter is
    the REFERENCED STEP'S OUTPUT, resolved from the environment.
    This is data flow landing inside the intent — governance
    evaluates the real parameter. *)
Definition ref_intent (env : list tm) (k : cap_class) (a tgt : string)
  (g : nat) : intent_val :=
  mk_intent k a tgt (eexpr env 0 (MERef g)).

Definition run_step2 (ps : policy_set) (env : list tm)
  (ledger : list decision_record) (s : mt_step2)
  : tm * list decision_record * trace :=
  match s with
  | MS2Compute e => (eexpr env 0 e, ledger, nil)
  | MS2Action k a tgt p =>
      let i := action_intent k a tgt p in
      let h := ledger_hash ledger in
      let d := eval_policy_set ps i in
      let r := mk_record i d "policy"%string h in
      match d with
      | GovAllow =>
          (realize i, r :: ledger,
           LGov k GovAllow r :: LEff k (realize i) :: nil)
      | GovDeny =>
          (tdenied, r :: ledger, LGov k GovDeny r :: nil)
      | GovEscalate =>
          (tsuspended, r :: ledger, LGov k GovEscalate r :: nil)
      end
  | MS2ActionRef k a tgt g =>
      let i := ref_intent env k a tgt g in
      let h := ledger_hash ledger in
      let d := eval_policy_set ps i in
      let r := mk_record i d "policy"%string h in
      match d with
      | GovAllow =>
          (realize i, r :: ledger,
           LGov k GovAllow r :: LEff k (realize i) :: nil)
      | GovDeny =>
          (tdenied, r :: ledger, LGov k GovDeny r :: nil)
      | GovEscalate =>
          (tsuspended, r :: ledger, LGov k GovEscalate r :: nil)
      end
  | MS2Decide c t f =>
      match eexpr env 0 c with
      | tbool true => (eexpr env 0 t, ledger, LSilent :: nil)
      | tbool false => (eexpr env 0 f, ledger, LSilent :: nil)
      | _ => (tint 0, ledger, nil)   (* unreachable when well-formed *)
      end
  end.

Fixpoint run_flow2 (ps : policy_set) (env : list tm)
  (ledger : list decision_record) (ss : list mt_step2)
  : tm * list decision_record * trace :=
  match ss with
  | nil => (tint 0, ledger, nil)
  | s :: rest =>
      match run_step2 ps env ledger s with
      | (v, ledger', tr_s) =>
          match rest with
          | nil => (v, ledger', tr_s)
          | _ :: _ =>
              match run_flow2 ps (env ++ v :: nil) ledger' rest with
              | (vf, ledgerf, tr_rest) =>
                  (vf, ledgerf, tr_s ++ (LSilent :: nil) ++ tr_rest)
              end
          end
      end
  end.

(** The step's computed value is good at the step's checked type. *)
Lemma run_step2_good :
  forall ps env tys0 ledger s T v ledger' tr_s,
    Forall2 good env tys0 ->
    step_ty2 tys0 s = Some T ->
    run_step2 ps env ledger s = (v, ledger', tr_s) ->
    good v T.
Proof.
  intros ps env tys0 ledger s T v ledger' tr_s Hf Hty Hrun.
  destruct s as [e | k a tgt p | k a tgt g | c t f]; simpl in *.
  - inversion Hrun; subst.
    eapply eexpr_good; eauto.
  - inversion Hty; subst T.
    destruct (eval_policy_set ps (action_intent k a tgt p)) eqn:Hd;
      inversion Hrun; subst; split.
    + destruct (value_typed_response_shape
                  (realize (action_intent k a tgt p)) k cap_empty
                  (realize_is_value _)
                  (realize_well_typed _))
        as [Hr | Hr]; rewrite Hr; constructor.
    + apply realize_well_typed.
    + constructor.
    + apply T_Denied.
    + constructor.
    + apply T_Suspended.
  - destruct (nth_error tys0 g) as [Tp |] eqn:Hg; try discriminate.
    inversion Hty; subst T.
    destruct (eval_policy_set ps (ref_intent env k a tgt g)) eqn:Hd;
      inversion Hrun; subst; split.
    + destruct (value_typed_response_shape
                  (realize (ref_intent env k a tgt g)) k cap_empty
                  (realize_is_value _)
                  (realize_well_typed _))
        as [Hr | Hr]; rewrite Hr; constructor.
    + apply realize_well_typed.
    + constructor.
    + apply T_Denied.
    + constructor.
    + apply T_Suspended.
  - destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (expr_ty tys0 t) as [T1 |] eqn:Ht; try discriminate.
    destruct (expr_ty tys0 f) as [T2 |] eqn:Hff; try discriminate.
    destruct (ty_eq_dec T1 T2) as [Heq |]; try discriminate.
    inversion Hty; subst.
    destruct (eexpr_good env tys0 c TBool Hf Hc) as [Hcv Hct].
    destruct (value_typed_bool_shape _ _ (atomic_value _ Hcv) Hct)
      as [Hb | Hb];
      rewrite Hb in Hrun; inversion Hrun; subst.
    + eapply eexpr_good; eauto.
    + eapply eexpr_good; [exact Hf | congruence].
Qed.

(* ================================================================== *)
(** ** The main induction *)
(* ================================================================== *)

Lemma run_steps2 :
  forall ss env tys0 tys ps ledger tr,
    Forall2 good env tys0 ->
    steps_ty2 tys0 ss = Some tys ->
    List.length env = List.length tys0 ->
    ss <> nil ->
    forall v ledger' tr',
      run_flow2 ps env ledger ss = (v, ledger', tr') ->
      multi_step2 (mk_config (eelab2 env 0 ss) ps ledger tr)
                  (mk_config v ps ledger' (tr ++ tr'))
      /\ value v.
Proof.
  induction ss as [| s rest IH];
    intros env tys0 tys ps ledger tr Hf Hty Hlen Hne v ledger' tr' Hrun.
  - exfalso; apply Hne; reflexivity.
  - simpl in Hty.
    destruct (step_ty2 tys0 s) as [T |] eqn:HstepT; try discriminate.
    simpl in Hrun.
    destruct (run_step2 ps env ledger s) as [[v0 ledger0] tr0] eqn:Hrs.
    assert (Hgood0 : good v0 T)
      by (eapply run_step2_good; eauto).
    (* How the bound term reduces to v0: 0 or 1 small steps. *)
    assert (Hred :
               (estep2 env 0 s = v0 /\ ledger0 = ledger /\ tr0 = nil)
               \/ step2 (mk_config (estep2 env 0 s) ps ledger tr)
                        (mk_config v0 ps ledger0 (tr ++ tr0))).
    { destruct s as [e | k a tgt p | k a tgt g | c t f];
        simpl in Hrs; simpl.
      - (* compute: already the value *)
        left. inversion Hrs; subst. auto.
      - (* literal-parameter action: one governed step *)
        right.
        destruct (eval_policy_set ps (action_intent k a tgt p)) eqn:Hd;
          inversion Hrs; subst.
        + apply S2_Allow.
          * unfold gov_interpret.
            unfold action_intent in Hd. rewrite Hd. reflexivity.
          * reflexivity.
          * apply elab_lit_value.
        + apply S2_Deny.
          * unfold gov_interpret.
            unfold action_intent in Hd. rewrite Hd. reflexivity.
          * apply elab_lit_value.
        + apply S2_Escalate.
          * unfold gov_interpret.
            unfold action_intent in Hd. rewrite Hd. reflexivity.
          * apply elab_lit_value.
      - (* ref-parameter action: THE v2 CASE — the parameter is the
           referenced step's VALUE, so the governed rule fires
           directly on the data-carrying intent *)
        right.
        simpl in HstepT.
        destruct (nth_error tys0 g) as [Tp |] eqn:Hg; try discriminate.
        destruct (Forall2_nth_error _ _ _ _ _ _ _ Hf Hg)
          as [w [Hw Hgw]].
        assert (Hpv : value (eexpr env 0 (MERef g))).
        { simpl. rewrite Hw. eapply good_value; eauto. }
        destruct (eval_policy_set ps (ref_intent env k a tgt g)) eqn:Hd;
          inversion Hrs; subst.
        + apply S2_Allow.
          * unfold gov_interpret.
            unfold ref_intent in Hd. simpl in Hd |- *. rewrite Hd.
            reflexivity.
          * reflexivity.
          * exact Hpv.
        + apply S2_Deny.
          * unfold gov_interpret.
            unfold ref_intent in Hd. simpl in Hd |- *. rewrite Hd.
            reflexivity.
          * exact Hpv.
        + apply S2_Escalate.
          * unfold gov_interpret.
            unfold ref_intent in Hd. simpl in Hd |- *. rewrite Hd.
            reflexivity.
          * exact Hpv.
      - (* decide: one pure step *)
        right.
        simpl in HstepT.
        destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
        destruct Tc; try discriminate.
        destruct (eexpr_good env tys0 c TBool Hf Hc) as [Hcv Hct].
        destruct (value_typed_bool_shape _ _ (atomic_value _ Hcv) Hct)
          as [Hb | Hb];
          rewrite Hb in Hrs |- *; inversion Hrs; subst.
        + apply S2_IfTrue.
        + apply S2_IfFalse. }
    destruct rest as [| s2 rest'].
    + (* LAST step *)
      simpl in Hty. inversion Hty; subst tys.
      inversion Hrun; subst v0 ledger0 tr0.
      simpl eelab2.
      destruct Hred as [[Hval [Hl Ht0]] | Hstep].
      * subst. rewrite app_nil_r.
        split; [apply MS2_Refl | eapply good_value; exact Hgood0].
      * split; [| eapply good_value; exact Hgood0].
        eapply MS2_Step; [exact Hstep | apply MS2_Refl].
    + (* INTERIOR step *)
      destruct (run_flow2 ps (env ++ v0 :: nil) ledger0 (s2 :: rest'))
        as [[vf ledgerf] tr_rest] eqn:Hrf.
      inversion Hrun; subst v ledger' tr'.
      simpl eelab2.
      set (body := eelab2 env 1 (s2 :: rest')).
      (* Phase 1: reduce the bound term to v0 *)
      assert (Hphase1 :
          multi_step2 (mk_config (tlet (estep2 env 0 s) body) ps ledger tr)
                      (mk_config (tlet v0 body) ps ledger0 (tr ++ tr0))).
      { destruct Hred as [[Hval [Hl Ht0]] | Hstep].
        - subst. rewrite app_nil_r. apply MS2_Refl.
        - eapply MS2_Step; [| apply MS2_Refl].
          change (tlet (estep2 env 0 s) body)
            with (plug2 (EC2_LetBind EC2_Hole body) (estep2 env 0 s)).
          change (tlet v0 body)
            with (plug2 (EC2_LetBind EC2_Hole body) v0).
          apply S2_Ctx.
          + discriminate.
          + exact Hstep. }
      (* Phase 2: S2_Let, with the substitution lemma *)
      assert (Hok' : flow_ok2 (S (List.length env) + 0) (s2 :: rest') = true).
      { replace (S (List.length env) + 0)
          with (S (List.length env)) by lia.
        rewrite Hlen.
        replace (S (List.length tys0))
          with (List.length (tys0 ++ T :: nil))
          by (rewrite app_length; simpl; lia).
        eapply steps_ty2_flow_ok2; eauto. }
      assert (Hsubst :
          subst_top v0 body = eelab2 (env ++ v0 :: nil) 0 (s2 :: rest')).
      { unfold subst_top, body.
        exact (subst_eelab2 v0
                 (good_shift_id v0 T Hgood0)
                 env
                 (env_good_subst_inv env tys0 Hf)
                 (s2 :: rest') 0 Hok'). }
      assert (Hphase2 :
          step2 (mk_config (tlet v0 body) ps ledger0 (tr ++ tr0))
                (mk_config (eelab2 (env ++ v0 :: nil) 0 (s2 :: rest'))
                           ps ledger0
                           ((tr ++ tr0) ++ (LSilent :: nil)))).
      { rewrite <- Hsubst. apply S2_Let. eapply good_value; exact Hgood0. }
      (* Phase 3: the induction hypothesis on the rest *)
      assert (Hphase3 :
          multi_step2
            (mk_config (eelab2 (env ++ v0 :: nil) 0 (s2 :: rest'))
                       ps ledger0
                       ((tr ++ tr0) ++ (LSilent :: nil)))
            (mk_config vf ps ledgerf
                       (((tr ++ tr0) ++ (LSilent :: nil)) ++ tr_rest))
          /\ value vf).
      { eapply IH with (tys0 := tys0 ++ T :: nil); eauto.
        - apply Forall2_app; [exact Hf |].
          constructor; [exact Hgood0 | constructor].
        - repeat rewrite app_length. simpl. lia.
        - discriminate. }
      destruct Hphase3 as [Hphase3 Hvf].
      split; [| exact Hvf].
      eapply multi_trans2; [exact Hphase1 |].
      eapply MS2_Step; [exact Hphase2 |].
      replace (((tr ++ tr0) ++ (LSilent :: nil)) ++ tr_rest)
        with (tr ++ tr0 ++ LSilent :: tr_rest) in Hphase3
        by (repeat rewrite <- app_assoc; reflexivity).
      exact Hphase3.
Qed.

(* ================================================================== *)
(** ** THE THEOREM: the pipeline's run is computed by its text *)
(* ================================================================== *)

Theorem machine_runs2 :
  forall (m : mt_machine2) (tys : list ty) (ps : policy_set)
         v ledger tr,
    steps_ty2 nil (mm2_steps m) = Some tys ->
    mm2_steps m <> nil ->
    run_flow2 ps nil nil (mm2_steps m) = (v, ledger, tr) ->
    multi_step2 (mk_config (elab2 m) ps nil nil)
                (mk_config v ps ledger tr)
    /\ value v.
Proof.
  intros m tys ps v ledger tr Hty Hne Hrun.
  unfold elab2.
  rewrite <- (eelab2_nil (mm2_steps m) 0).
  destruct (run_steps2 (mm2_steps m) nil nil tys ps nil nil
              (Forall2_nil _) Hty eq_refl Hne v ledger tr Hrun)
    as [Hms Hval].
  simpl in Hms.
  split; [exact Hms | exact Hval].
Qed.

(* ================================================================== *)
(** ** The governance class sequence is text-pure *)
(* ================================================================== *)

(** The machine's action steps' classes, in flow order — a pure
    function of the TEXT. *)
Fixpoint action_classes2 (ss : list mt_step2) : list cap_class :=
  match ss with
  | nil => nil
  | MS2Action k _ _ _ :: rest => k :: action_classes2 rest
  | MS2ActionRef k _ _ _ :: rest => k :: action_classes2 rest
  | _ :: rest => action_classes2 rest
  end.

Definition gov_classes (tr : trace) : list cap_class :=
  List.map fst (gov_pairs tr).

Lemma gov_classes_app :
  forall t1 t2, gov_classes (t1 ++ t2) = gov_classes t1 ++ gov_classes t2.
Proof.
  intros t1 t2. unfold gov_classes.
  rewrite gov_pairs_app. apply map_app.
Qed.

Lemma gov_classes_silent :
  forall t, gov_classes (LSilent :: t) = gov_classes t.
Proof. reflexivity. Qed.

Lemma eff_classes_silent :
  forall t, eff_classes (LSilent :: t) = eff_classes t.
Proof. reflexivity. Qed.

Lemma gov_pairs_silent :
  forall t, gov_pairs (LSilent :: t) = gov_pairs t.
Proof. reflexivity. Qed.

(** Which actions govern, and in what order, is decided by the
    machine text alone — before any policy is consulted or any data
    flows. Every action step governs exactly once, at its declared
    class, in machine order. *)
Theorem run_flow_gov_classes2 :
  forall ss ps env ledger v ledger' tr,
    run_flow2 ps env ledger ss = (v, ledger', tr) ->
    gov_classes tr = action_classes2 ss.
Proof.
  induction ss as [| s rest IH]; intros ps env ledger v ledger' tr Hrun;
    simpl in Hrun.
  - inversion Hrun; subst. reflexivity.
  - destruct (run_step2 ps env ledger s) as [[v0 ledger0] tr0] eqn:Hrs.
    assert (Hgc0 : gov_classes tr0 = action_classes2 (s :: nil)).
    { destruct s as [e | k a tgt p | k a tgt g | c t f]; simpl in Hrs.
      - inversion Hrs; subst. reflexivity.
      - destruct (eval_policy_set ps (action_intent k a tgt p));
          inversion Hrs; subst; reflexivity.
      - destruct (eval_policy_set ps (ref_intent env k a tgt g));
          inversion Hrs; subst; reflexivity.
      - destruct (eexpr env 0 c) as
          [| b | | | | | | | | | | | | | | |] eqn:Hc;
          try (inversion Hrs; subst; reflexivity).
        destruct b; inversion Hrs; subst; reflexivity. }
    destruct rest as [| s2 rest'].
    + inversion Hrun; subst v0 ledger0 tr0.
      simpl in Hgc0.
      destruct s as [e | k a tgt p | k a tgt g | c t f];
        simpl in *; exact Hgc0.
    + destruct (run_flow2 ps (env ++ v0 :: nil) ledger0 (s2 :: rest'))
        as [[vf ledgerf] tr_rest] eqn:Hrf.
      inversion Hrun; subst v ledger' tr.
      rewrite gov_classes_app. cbn [app].
      rewrite gov_classes_silent.
      rewrite (IH _ _ _ _ _ _ Hrf).
      simpl in Hgc0.
      destruct s as [e | k a tgt p | k a tgt g | c t f]; simpl in *;
        rewrite Hgc0; simpl; reflexivity.
Qed.

(* ================================================================== *)
(** ** Effects are exactly the Allow-decided entries *)
(* ================================================================== *)

(** Classes of the Allow-decided governance entries, in order. *)
Fixpoint allowed_of (prs : list (cap_class * gov_decision))
  : list cap_class :=
  match prs with
  | nil => nil
  | (k, GovAllow) :: rest => k :: allowed_of rest
  | _ :: rest => allowed_of rest
  end.

Lemma allowed_of_app :
  forall p1 p2, allowed_of (p1 ++ p2) = allowed_of p1 ++ allowed_of p2.
Proof.
  induction p1 as [| [k d] p1 IH]; intros p2; simpl.
  - reflexivity.
  - destruct d; simpl; rewrite IH; reflexivity.
Qed.

(** The trace-internal mediation law, computed: the run's effect
    classes are exactly the classes of its Allow decisions, in
    order. Deny and Escalate contribute no effect; every effect
    sits behind its own Allow. *)
Theorem run_flow_eff_allowed2 :
  forall ss ps env ledger v ledger' tr,
    run_flow2 ps env ledger ss = (v, ledger', tr) ->
    eff_classes tr = allowed_of (gov_pairs tr).
Proof.
  induction ss as [| s rest IH]; intros ps env ledger v ledger' tr Hrun;
    simpl in Hrun.
  - inversion Hrun; subst. reflexivity.
  - destruct (run_step2 ps env ledger s) as [[v0 ledger0] tr0] eqn:Hrs.
    assert (Hea0 : eff_classes tr0 = allowed_of (gov_pairs tr0)).
    { destruct s as [e | k a tgt p | k a tgt g | c t f]; simpl in Hrs.
      - inversion Hrs; subst. reflexivity.
      - destruct (eval_policy_set ps (action_intent k a tgt p));
          inversion Hrs; subst; reflexivity.
      - destruct (eval_policy_set ps (ref_intent env k a tgt g));
          inversion Hrs; subst; reflexivity.
      - destruct (eexpr env 0 c) as
          [| b | | | | | | | | | | | | | | |] eqn:Hc;
          try (inversion Hrs; subst; reflexivity).
        destruct b; inversion Hrs; subst; reflexivity. }
    destruct rest as [| s2 rest'].
    + inversion Hrun; subst v0 ledger0 tr0. exact Hea0.
    + destruct (run_flow2 ps (env ++ v0 :: nil) ledger0 (s2 :: rest'))
        as [[vf ledgerf] tr_rest] eqn:Hrf.
      inversion Hrun; subst v ledger' tr.
      rewrite eff_classes_app, gov_pairs_app. cbn [app].
      rewrite eff_classes_silent, gov_pairs_silent, allowed_of_app.
      rewrite (IH _ _ _ _ _ _ Hrf).
      rewrite Hea0. reflexivity.
Qed.

(* ================================================================== *)
(** ** The capstone: machine text + policy = the whole run *)
(* ================================================================== *)

Theorem intent_machine_correspondence2 :
  forall (m : mt_machine2) (tys : list ty) (ps : policy_set),
    steps_ty2 nil (mm2_steps m) = Some tys ->
    mm2_steps m <> nil ->
    exists v ledger tr,
      run_flow2 ps nil nil (mm2_steps m) = (v, ledger, tr)
      /\ multi_step2 (mk_config (elab2 m) ps nil nil)
                     (mk_config v ps ledger tr)
      /\ value v
      /\ gov_classes tr = action_classes2 (mm2_steps m)
      /\ eff_classes tr = allowed_of (gov_pairs tr).
Proof.
  intros m tys ps Hty Hne.
  destruct (run_flow2 ps nil nil (mm2_steps m)) as [[v ledger] tr] eqn:Hrun.
  exists v, ledger, tr.
  split; [reflexivity |].
  destruct (machine_runs2 m tys ps v ledger tr Hty Hne Hrun)
    as [Hms Hval].
  repeat split; auto.
  - eapply run_flow_gov_classes2; eauto.
  - eapply run_flow_eff_allowed2; eauto.
Qed.

(* ================================================================== *)
(** ** The showcase: the data flow is in the receipt *)
(* ================================================================== *)

(** Running the fetch-then-email pipeline under the allow-all
    policy set, fully computed: five labels, and the SECOND
    action's intent — in its governance label's receipt and its
    effect — carries the FIRST action's realized response as its
    parameter. What flowed is exactly what was governed and exactly
    what was recorded. *)
Example pipeline_flows_data :
  let i_fetch :=
    mk_intent CapNetwork "http.get" "https://status" (tstr "") in
  let i_send :=
    mk_intent CapEmail "send" "ops@example.com" (realize i_fetch) in
  exists r1 r2,
    run_flow2 (allow_all :: nil) nil nil (mm2_steps pipeline_machine)
    = (realize i_send,
       r2 :: r1 :: nil,
       LGov CapNetwork GovAllow r1
         :: LEff CapNetwork (realize i_fetch)
         :: LSilent
         :: LGov CapEmail GovAllow r2
         :: LEff CapEmail (realize i_send)
         :: nil)
    /\ rec_intent r2 = i_send.
Proof.
  do 2 eexists. split; reflexivity.
Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                           | What It Says                                        |
    |----------------------------------|-----------------------------------------------------|
    | estep2 / eelab2 / eelab2_nil     | Environment elaboration; agrees with elab2 at nil   |
    | subst_eelab2                     | S2_Let's substitution IS environment extension      |
    | ref_intent / run_flow2           | The run, computed — data flow inside the intent     |
    | run_steps2 / machine_runs2       | The computed run is the actual run (any machine,    |
    |                                  | any policy) — ref-parameter actions included        |
    | run_flow_gov_classes2            | The governance class sequence is TEXT-pure          |
    | run_flow_eff_allowed2            | Effects = exactly the Allow entries, in order       |
    | intent_machine_correspondence2   | THE B2 CAPSTONE for data-flowing pipelines          |
    | pipeline_flows_data              | Computed: the flowed value is in the receipt        |

    With B1v2 + B3v2 (MTCoreV2.v) this completes theorem B for
    MT_core v2 as defined; MTCoreTheoremBV2.v states the bundle. *)
