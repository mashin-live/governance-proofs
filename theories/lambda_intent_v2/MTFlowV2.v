(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTFlowV2: Decide Over Step Suffixes — Branching Flows (Growth Ladder Rung 1)

    The first rung of the MT_core growth ladder (program doc §6):
    machines whose control flow BRANCHES BETWEEN STEP SUFFIXES, not
    merely between expressions. mashinTalk's decide selects which
    REST OF THE MACHINE runs; until now MT_core's MS2Decide selected
    only between values.

    A flow is a tree:

      MFDone e          — the machine's result
      MFStep s rest     — a step (compute / action / ref-action /
                          value-decide), then the rest of the flow
      MFDecide c t f    — branch: the condition selects which
                          SUFFIX FLOW becomes the rest of the run

    Both suffixes must agree on the machine's output type; refs
    resolve against the steps executed SO FAR (each branch sees the
    same prefix environment). The v2 list-machines embed as
    branch-free flows; nothing is lost.

    Results (the same four-theorem shape every rung re-proves):

    - B1  [flow_elaboration_preserves_declared_authority]: a
      well-formed flow machine elaborates to a has_type2 term whose
      effect annotation IS the declared header — actions on BOTH
      branches included — and [flow_machine_header_honest]: an
      undeclared class occurs nowhere, either branch, any parameter.
    - B2  [flow_machine_runs]: run_flow3 computes the entire run —
      final value, ledger, trace — TAKING THE BRANCH the data
      selects, and the v2 calculus realizes exactly that run.
    - Inv 5 as a theorem: [decide_takes_true]/[decide_takes_false] —
      the run's governance sequence IS the taken suffix's (behind
      one silent branch step); with [flow_run_eff_allowed] (effects
      = exactly the Allow-decided entries) and the witnesses
      [flow_branch_taken_governs] / [flow_untaken_ungoverned] (the
      taken branch's action governs; the untaken branch's class
      NEVER APPEARS — an unexecuted branch leaves no governance
      shadow).
    - B3  [flow_machine_run_confined] / [flow_machine_effects_authorized]:
      every governance decision in every run of a flow machine is at
      a DECLARED class, and every effect carries an Allow record —
      transferred through B1 from capability_confinement2 and
      governance_soundness2.

    Axiom note: the run theorem inherits the calculus's disclosed
    realize-oracle trust base; B1 and the witnesses are axiom-light
    as before.

    Reference: program doc §6 (the growth ladder), rung 1;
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

(* ================================================================== *)
(** ** Flows: step suffixes with branching *)
(* ================================================================== *)

Inductive mt_flow : Type :=
  | MFDone   : mt_expr -> mt_flow
  | MFStep   : mt_step2 -> mt_flow -> mt_flow
  | MFDecide : mt_expr -> mt_flow -> mt_flow -> mt_flow.

Record mt_flow_machine : Type := mk_mt_flow_machine {
  mfm_caps : cap_set;
  mfm_flow : mt_flow;
}.

(* ================================================================== *)
(** ** Surface typing (the flow checker) *)
(* ================================================================== *)

Fixpoint flow_ty (outs : list ty) (f : mt_flow) : option ty :=
  match f with
  | MFDone e => expr_ty outs e
  | MFStep s rest =>
      match step_ty2 outs s with
      | Some T => flow_ty (outs ++ (T :: nil)) rest
      | None => None
      end
  | MFDecide c t f' =>
      match expr_ty outs c, flow_ty outs t, flow_ty outs f' with
      | Some TBool, Some T1, Some T2 =>
          if ty_eq_dec T1 T2 then Some T1 else None
      | _, _, _ => None
      end
  end.

Fixpoint flow_caps_ok (caps : cap_set) (f : mt_flow) : bool :=
  match f with
  | MFDone _ => true
  | MFStep s rest => andb (step_caps_ok2 caps s) (flow_caps_ok caps rest)
  | MFDecide _ t f' => andb (flow_caps_ok caps t) (flow_caps_ok caps f')
  end.

(* ================================================================== *)
(** ** Elaboration into lambda^intent v2 *)
(* ================================================================== *)

Fixpoint elab_flow (depth : nat) (f : mt_flow) : tm :=
  match f with
  | MFDone e => elab_expr depth e
  | MFStep s rest => tlet (elab_step2 depth s) (elab_flow (S depth) rest)
  | MFDecide c t f' =>
      tif (elab_expr depth c) (elab_flow depth t) (elab_flow depth f')
  end.

Definition elab_fm (m : mt_flow_machine) : tm :=
  elab_flow 0 (mfm_flow m).

(** Environment-based elaboration for the run proofs. *)
Fixpoint eflow (env : list tm) (d : nat) (f : mt_flow) : tm :=
  match f with
  | MFDone e => eexpr env d e
  | MFStep s rest => tlet (estep2 env d s) (eflow env (S d) rest)
  | MFDecide c t f' =>
      tif (eexpr env d c) (eflow env d t) (eflow env d f')
  end.

Lemma eflow_nil : forall f d, eflow nil d f = elab_flow d f.
Proof.
  induction f as [e | s rest IH | c t IHt f' IHf]; intros d; simpl.
  - apply eexpr_nil.
  - rewrite estep2_nil. rewrite IH. reflexivity.
  - rewrite eexpr_nil. rewrite IHt. rewrite IHf. reflexivity.
Qed.

(* ================================================================== *)
(** ** B1: the header is the flow machine's authority *)
(* ================================================================== *)

Lemma elab_flow_typed :
  forall f outs T caps,
    flow_ty outs f = Some T ->
    flow_caps_ok caps f = true ->
    has_type2 (rev outs) (elab_flow (List.length outs) f) T caps.
Proof.
  induction f as [e | s rest IH | c t IHt f' IHf];
    intros outs T caps Hty Hcaps; simpl in *.
  - (* MFDone *)
    eapply T2_Sub.
    + apply elab_expr_typed2. exact Hty.
    + apply cap_subset_empty.
  - (* MFStep *)
    destruct (step_ty2 outs s) as [T' |] eqn:Hstep; try discriminate.
    apply andb_prop in Hcaps. destruct Hcaps as [Hthis Hrest].
    eapply T2_Sub.
    + apply T2_Let with (T1 := T').
      * apply elab_step_typed2; eassumption.
      * replace (S (List.length outs))
          with (List.length (outs ++ (T' :: nil)))
          by (rewrite app_length; simpl; lia).
        replace (T' :: rev outs) with (rev (outs ++ (T' :: nil)))
          by (rewrite rev_app_distr; reflexivity).
        apply IH; eassumption.
    + apply cap_subset_union_self.
  - (* MFDecide *)
    destruct (expr_ty outs c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (flow_ty outs t) as [T1 |] eqn:Ht; try discriminate.
    destruct (flow_ty outs f') as [T2 |] eqn:Hf; try discriminate.
    destruct (ty_eq_dec T1 T2) as [Heq |]; try discriminate.
    inversion Hty; subst.
    apply andb_prop in Hcaps. destruct Hcaps as [Hct Hcf].
    eapply T2_Sub.
    + apply T2_If.
      * apply elab_expr_typed2. exact Hc.
      * apply IHt; eassumption.
      * apply IHf; eassumption.
    + apply cap_subset_union_both.
      * apply cap_subset_empty.
      * apply cap_subset_union_self.
Qed.

Theorem flow_elaboration_preserves_declared_authority :
  forall (m : mt_flow_machine) (T : ty),
    flow_ty nil (mfm_flow m) = Some T ->
    flow_caps_ok (mfm_caps m) (mfm_flow m) = true ->
    has_type2 nil (elab_fm m) T (mfm_caps m).
Proof.
  intros m T Hty Hcaps.
  exact (elab_flow_typed (mfm_flow m) nil T (mfm_caps m) Hty Hcaps).
Qed.

(** An undeclared class occurs NOWHERE in the elaborated machine —
    either branch, any action parameter. *)
Corollary flow_machine_header_honest :
  forall (m : mt_flow_machine) (T : ty) (k : cap_class),
    flow_ty nil (mfm_flow m) = Some T ->
    flow_caps_ok (mfm_caps m) (mfm_flow m) = true ->
    cap_mem k (mfm_caps m) = false ->
    contains_ask_k2 (elab_fm m) k = false.
Proof.
  intros m T k Hty Hcaps Hk.
  eapply static_capability_confinement2.
  - apply (flow_elaboration_preserves_declared_authority m T); assumption.
  - exact Hk.
Qed.

(* ================================================================== *)
(** ** Reference bounds *)
(* ================================================================== *)

Fixpoint flow_ok (bound : nat) (f : mt_flow) : bool :=
  match f with
  | MFDone e => expr_ok bound e
  | MFStep s rest => andb (step_ok2 bound s) (flow_ok (S bound) rest)
  | MFDecide c t f' =>
      andb (expr_ok bound c) (andb (flow_ok bound t) (flow_ok bound f'))
  end.

Lemma step_ty2_step_ok2 :
  forall tys0 s T,
    step_ty2 tys0 s = Some T ->
    step_ok2 (List.length tys0) s = true.
Proof.
  intros tys0 s T H.
  destruct s as [e | k a tgt p | k a tgt g | c t f]; simpl in *.
  - eapply expr_ty_expr_ok; eauto.
  - reflexivity.
  - destruct (nth_error tys0 g) as [Tp |] eqn:Hg; try discriminate.
    apply Nat.ltb_lt. apply nth_error_Some. congruence.
  - destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (expr_ty tys0 t) as [T1 |] eqn:Ht; try discriminate.
    destruct (expr_ty tys0 f) as [T2 |] eqn:Hff; try discriminate.
    apply andb_true_intro. split.
    + eapply expr_ty_expr_ok; eauto.
    + apply andb_true_intro. split; eapply expr_ty_expr_ok; eauto.
Qed.

Lemma flow_ty_flow_ok :
  forall f tys0 T,
    flow_ty tys0 f = Some T ->
    flow_ok (List.length tys0) f = true.
Proof.
  induction f as [e | s rest IH | c t IHt f' IHf];
    intros tys0 T H; simpl in *.
  - eapply expr_ty_expr_ok; eauto.
  - destruct (step_ty2 tys0 s) as [T' |] eqn:Hs; try discriminate.
    apply andb_true_intro. split.
    + eapply step_ty2_step_ok2; eauto.
    + assert (Hrec : flow_ok (List.length (tys0 ++ T' :: nil)) rest = true)
        by (eapply IH; exact H).
      rewrite app_length in Hrec. simpl in Hrec.
      replace (List.length tys0 + 1)
        with (S (List.length tys0)) in Hrec by lia.
      exact Hrec.
  - destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (flow_ty tys0 t) as [T1 |] eqn:Ht; try discriminate.
    destruct (flow_ty tys0 f') as [T2 |] eqn:Hf; try discriminate.
    destruct (ty_eq_dec T1 T2); try discriminate.
    apply andb_true_intro. split.
    + eapply expr_ty_expr_ok; eauto.
    + apply andb_true_intro. split; [eapply IHt | eapply IHf]; eauto.
Qed.

(* ================================================================== *)
(** ** The substitution lemma for flows *)
(* ================================================================== *)

Section SubstFlow.

  Variable v : tm.
  Hypothesis Hv_shift : forall d c, shift d c v = v.
  Variable env : list tm.
  Hypothesis Henv_subst :
    Forall (fun w => forall x s, subst x s w = w) env.

  Lemma subst_eflow :
    forall f x,
      flow_ok (S (List.length env) + x) f = true ->
      subst x v (eflow env (S x) f) = eflow (env ++ v :: nil) x f.
  Proof.
    induction f as [e | s rest IH | c t IHt f' IHf]; intros x Hok;
      simpl in Hok.
    - apply subst_eexpr; assumption.
    - apply andb_prop in Hok. destruct Hok as [Hs Hrest].
      change (eflow env (S x) (MFStep s rest))
        with (tlet (estep2 env (S x) s) (eflow env (S (S x)) rest)).
      change (eflow (env ++ v :: nil) x (MFStep s rest))
        with (tlet (estep2 (env ++ v :: nil) x s)
                   (eflow (env ++ v :: nil) (S x) rest)).
      cbn [subst].
      rewrite (subst_estep2 v env Henv_subst s x Hs).
      rewrite Hv_shift.
      assert (Hrest' : flow_ok (S (List.length env) + S x) rest = true).
      { replace (S (List.length env) + S x)
          with (S (S (List.length env) + x)) by lia.
        exact Hrest. }
      rewrite (IH (S x) Hrest').
      reflexivity.
    - apply andb_prop in Hok. destruct Hok as [Hc Hok].
      apply andb_prop in Hok. destruct Hok as [Ht Hf].
      change (eflow env (S x) (MFDecide c t f'))
        with (tif (eexpr env (S x) c)
                  (eflow env (S x) t) (eflow env (S x) f')).
      change (eflow (env ++ v :: nil) x (MFDecide c t f'))
        with (tif (eexpr (env ++ v :: nil) x c)
                  (eflow (env ++ v :: nil) x t)
                  (eflow (env ++ v :: nil) x f')).
      cbn [subst].
      rewrite (subst_eexpr v env Henv_subst c x Hc).
      rewrite (IHt x Ht).
      rewrite (IHf x Hf).
      reflexivity.
  Qed.

End SubstFlow.

(* ================================================================== *)
(** ** The run, computed — taking the branch the data selects *)
(* ================================================================== *)

Fixpoint run_flow3 (ps : policy_set) (env : list tm)
  (ledger : list decision_record) (f : mt_flow)
  : tm * list decision_record * trace :=
  match f with
  | MFDone e => (eexpr env 0 e, ledger, nil)
  | MFStep s rest =>
      match run_step2 ps env ledger s with
      | (v, ledger', tr_s) =>
          match run_flow3 ps (env ++ v :: nil) ledger' rest with
          | (vf, ledgerf, tr_rest) =>
              (vf, ledgerf, tr_s ++ (LSilent :: nil) ++ tr_rest)
          end
      end
  | MFDecide c t f' =>
      match eexpr env 0 c with
      | tbool true =>
          match run_flow3 ps env ledger t with
          | (v, l, tr) => (v, l, LSilent :: tr)
          end
      | tbool false =>
          match run_flow3 ps env ledger f' with
          | (v, l, tr) => (v, l, LSilent :: tr)
          end
      | _ => (tint 0, ledger, nil)   (* unreachable when well-formed *)
      end
  end.

(** How a step's bound term reduces to its run value: zero or one
    small steps (extracted from run_steps2's inline argument, as a
    reusable lemma). *)
Lemma run_step2_red :
  forall s env tys0 T ps ledger tr v0 ledger0 tr0,
    Forall2 good env tys0 ->
    step_ty2 tys0 s = Some T ->
    run_step2 ps env ledger s = (v0, ledger0, tr0) ->
    (estep2 env 0 s = v0 /\ ledger0 = ledger /\ tr0 = nil)
    \/ step2 (mk_config (estep2 env 0 s) ps ledger tr)
             (mk_config v0 ps ledger0 (tr ++ tr0)).
Proof.
  intros s env tys0 T ps ledger tr v0 ledger0 tr0 Hf HstepT Hrs.
  destruct s as [e | k a tgt p | k a tgt g | c t f];
    simpl in Hrs; simpl.
  - left. inversion Hrs; subst. auto.
  - right.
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
  - right.
    simpl in HstepT.
    destruct (nth_error tys0 g) as [Tp |] eqn:Hg; try discriminate.
    destruct (Forall2_nth_error _ _ _ _ _ _ _ Hf Hg) as [w [Hw Hgw]].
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
  - right.
    simpl in HstepT.
    destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (eexpr_good env tys0 c TBool Hf Hc) as [Hcv Hct].
    destruct (value_typed_bool_shape _ _ (atomic_value _ Hcv) Hct)
      as [Hb | Hb];
      rewrite Hb in Hrs |- *; inversion Hrs; subst.
    + apply S2_IfTrue.
    + apply S2_IfFalse.
Qed.

(* ================================================================== *)
(** ** B2: the computed run is the actual run *)
(* ================================================================== *)

Lemma run_flow3_runs :
  forall f env tys0 T ps ledger tr,
    Forall2 good env tys0 ->
    flow_ty tys0 f = Some T ->
    List.length env = List.length tys0 ->
    forall v ledger' tr',
      run_flow3 ps env ledger f = (v, ledger', tr') ->
      multi_step2 (mk_config (eflow env 0 f) ps ledger tr)
                  (mk_config v ps ledger' (tr ++ tr'))
      /\ value v.
Proof.
  induction f as [e | s rest IH | c t IHt f' IHf];
    intros env tys0 T ps ledger tr Hf Hty Hlen v ledger' tr' Hrun;
    simpl in Hty; simpl in Hrun.
  - (* MFDone: the result is already a value; zero steps *)
    inversion Hrun; subst.
    rewrite app_nil_r.
    destruct (eexpr_good env tys0 e T Hf Hty) as [Ha Htyv].
    split.
    + simpl. apply MS2_Refl.
    + apply atomic_value. exact Ha.
  - (* MFStep *)
    destruct (step_ty2 tys0 s) as [T' |] eqn:HstepT; try discriminate.
    destruct (run_step2 ps env ledger s) as [[v0 ledger0] tr0] eqn:Hrs.
    destruct (run_flow3 ps (env ++ v0 :: nil) ledger0 rest)
      as [[vf ledgerf] tr_rest] eqn:Hrf.
    inversion Hrun; subst v ledger' tr'.
    assert (Hgood0 : good v0 T')
      by (eapply run_step2_good; eauto).
    simpl eflow.
    set (body := eflow env 1 rest).
    (* Phase 1: reduce the bound term to v0 *)
    assert (Hphase1 :
        multi_step2 (mk_config (tlet (estep2 env 0 s) body) ps ledger tr)
                    (mk_config (tlet v0 body) ps ledger0 (tr ++ tr0))).
    { destruct (run_step2_red s env tys0 T' ps ledger tr v0 ledger0 tr0
                  Hf HstepT Hrs) as [[Hval [Hl Ht0]] | Hstep].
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
    assert (Hok' : flow_ok (S (List.length env) + 0) rest = true).
    { replace (S (List.length env) + 0)
        with (S (List.length env)) by lia.
      rewrite Hlen.
      replace (S (List.length tys0))
        with (List.length (tys0 ++ T' :: nil))
        by (rewrite app_length; simpl; lia).
      eapply flow_ty_flow_ok; eauto. }
    assert (Hsubst :
        subst_top v0 body = eflow (env ++ v0 :: nil) 0 rest).
    { unfold subst_top, body.
      exact (subst_eflow v0
               (good_shift_id v0 T' Hgood0)
               env
               (env_good_subst_inv env tys0 Hf)
               rest 0 Hok'). }
    assert (Hphase2 :
        step2 (mk_config (tlet v0 body) ps ledger0 (tr ++ tr0))
              (mk_config (eflow (env ++ v0 :: nil) 0 rest)
                         ps ledger0
                         ((tr ++ tr0) ++ (LSilent :: nil)))).
    { rewrite <- Hsubst. apply S2_Let. eapply good_value; exact Hgood0. }
    (* Phase 3: the induction hypothesis on the rest *)
    assert (Hphase3 :
        multi_step2
          (mk_config (eflow (env ++ v0 :: nil) 0 rest)
                     ps ledger0
                     ((tr ++ tr0) ++ (LSilent :: nil)))
          (mk_config vf ps ledgerf
                     (((tr ++ tr0) ++ (LSilent :: nil)) ++ tr_rest))
        /\ value vf).
    { eapply IH with (tys0 := tys0 ++ T' :: nil); eauto.
      - apply Forall2_app; [exact Hf |].
        constructor; [exact Hgood0 | constructor].
      - repeat rewrite app_length. simpl. lia. }
    destruct Hphase3 as [Hphase3 Hvf].
    split; [| exact Hvf].
    eapply multi_trans2; [exact Hphase1 |].
    eapply MS2_Step; [exact Hphase2 |].
    replace (((tr ++ tr0) ++ (LSilent :: nil)) ++ tr_rest)
      with (tr ++ tr0 ++ LSilent :: tr_rest) in Hphase3
      by (repeat rewrite <- app_assoc; reflexivity).
    exact Hphase3.
  - (* MFDecide: the data selects the suffix *)
    destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (flow_ty tys0 t) as [T1 |] eqn:Ht; try discriminate.
    destruct (flow_ty tys0 f') as [T2 |] eqn:Hff; try discriminate.
    destruct (ty_eq_dec T1 T2) as [Heq |]; try discriminate.
    inversion Hty; subst.
    destruct (eexpr_good env tys0 c TBool Hf Hc) as [Hcv Hct].
    destruct (value_typed_bool_shape _ _ (atomic_value _ Hcv) Hct)
      as [Hb | Hb]; rewrite Hb in Hrun.
    + (* condition true: the TRUE suffix is the rest of the run *)
      destruct (run_flow3 ps env ledger t) as [[vt lt] trt] eqn:Hrt.
      inversion Hrun; subst v ledger' tr'.
      destruct (IHt env tys0 T ps ledger (tr ++ (LSilent :: nil))
                  Hf Ht Hlen vt lt trt Hrt) as [Hms Hval].
      split; [| exact Hval].
      simpl eflow. rewrite Hb.
      eapply MS2_Step.
      * apply S2_IfTrue.
      * replace (tr ++ LSilent :: trt)
          with ((tr ++ (LSilent :: nil)) ++ trt)
          by (rewrite <- app_assoc; reflexivity).
        exact Hms.
    + (* condition false: the FALSE suffix is the rest of the run *)
      destruct (run_flow3 ps env ledger f') as [[vf lf] trf] eqn:Hrff.
      inversion Hrun; subst v ledger' tr'.
      destruct (IHf env tys0 T ps ledger (tr ++ (LSilent :: nil))
                  Hf Hff Hlen vf lf trf Hrff) as [Hms Hval].
      split; [| exact Hval].
      simpl eflow. rewrite Hb.
      eapply MS2_Step.
      * apply S2_IfFalse.
      * replace (tr ++ LSilent :: trf)
          with ((tr ++ (LSilent :: nil)) ++ trf)
          by (rewrite <- app_assoc; reflexivity).
        exact Hms.
Qed.

Theorem flow_machine_runs :
  forall (m : mt_flow_machine) (T : ty) (ps : policy_set) v ledger tr,
    flow_ty nil (mfm_flow m) = Some T ->
    run_flow3 ps nil nil (mfm_flow m) = (v, ledger, tr) ->
    multi_step2 (mk_config (elab_fm m) ps nil nil)
                (mk_config v ps ledger tr)
    /\ value v.
Proof.
  intros m T ps v ledger tr Hty Hrun.
  unfold elab_fm.
  rewrite <- (eflow_nil (mfm_flow m) 0).
  destruct (run_flow3_runs (mfm_flow m) nil nil T ps nil nil
              (Forall2_nil _) Hty eq_refl v ledger tr Hrun)
    as [Hms Hval].
  simpl in Hms.
  split; [exact Hms | exact Hval].
Qed.

(* ================================================================== *)
(** ** Inv 5 as a theorem: the branch decision is observable, and the
       governance sequence is the TAKEN suffix's *)
(* ================================================================== *)

Theorem decide_takes_true :
  forall ps env ledger c t f' v l tr,
    eexpr env 0 c = tbool true ->
    run_flow3 ps env ledger (MFDecide c t f') = (v, l, tr) ->
    exists tr_t,
      run_flow3 ps env ledger t = (v, l, tr_t)
      /\ tr = LSilent :: tr_t
      /\ gov_pairs tr = gov_pairs tr_t.
Proof.
  intros ps env ledger c t f' v l tr Hc Hrun.
  simpl in Hrun. rewrite Hc in Hrun.
  destruct (run_flow3 ps env ledger t) as [[vt lt] trt] eqn:Hrt.
  inversion Hrun; subst.
  exists trt. repeat split; reflexivity.
Qed.

Theorem decide_takes_false :
  forall ps env ledger c t f' v l tr,
    eexpr env 0 c = tbool false ->
    run_flow3 ps env ledger (MFDecide c t f') = (v, l, tr) ->
    exists tr_f,
      run_flow3 ps env ledger f' = (v, l, tr_f)
      /\ tr = LSilent :: tr_f
      /\ gov_pairs tr = gov_pairs tr_f.
Proof.
  intros ps env ledger c t f' v l tr Hc Hrun.
  simpl in Hrun. rewrite Hc in Hrun.
  destruct (run_flow3 ps env ledger f') as [[vf lf] trf] eqn:Hrf.
  inversion Hrun; subst.
  exists trf. repeat split; reflexivity.
Qed.

(** Trace-internal mediation survives branching: effects are exactly
    the Allow-decided entries, in order, whatever path the data
    selects. *)
Theorem flow_run_eff_allowed :
  forall f ps env ledger v ledger' tr,
    run_flow3 ps env ledger f = (v, ledger', tr) ->
    eff_classes tr = allowed_of (gov_pairs tr).
Proof.
  induction f as [e | s rest IH | c t IHt f' IHf];
    intros ps env ledger v ledger' tr Hrun; simpl in Hrun.
  - inversion Hrun; subst. reflexivity.
  - destruct (run_step2 ps env ledger s) as [[v0 ledger0] tr0] eqn:Hrs.
    destruct (run_flow3 ps (env ++ v0 :: nil) ledger0 rest)
      as [[vf ledgerf] tr_rest] eqn:Hrf.
    inversion Hrun; subst v ledger' tr.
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
    rewrite eff_classes_app, gov_pairs_app. cbn [app].
    rewrite eff_classes_silent, gov_pairs_silent, allowed_of_app.
    rewrite (IH _ _ _ _ _ _ Hrf).
    rewrite Hea0. reflexivity.
  - destruct (eexpr env 0 c) as
      [| b | | | | | | | | | | | | | | |] eqn:Hc;
      try (inversion Hrun; subst; reflexivity).
    destruct b.
    + destruct (run_flow3 ps env ledger t) as [[vt lt] trt] eqn:Hrt.
      inversion Hrun; subst.
      change (eff_classes (LSilent :: trt)) with (eff_classes trt).
      change (gov_pairs (LSilent :: trt)) with (gov_pairs trt).
      eapply IHt; eauto.
    + destruct (run_flow3 ps env ledger f') as [[vf lf] trf] eqn:Hrf.
      inversion Hrun; subst.
      change (eff_classes (LSilent :: trf)) with (eff_classes trf).
      change (gov_pairs (LSilent :: trf)) with (gov_pairs trf).
      eapply IHf; eauto.
Qed.

(* ================================================================== *)
(** ** B3: confinement and mediation transfer to flow machines *)
(* ================================================================== *)

Section FlowMachineRuns.

  Variable m : mt_flow_machine.
  Variable T : ty.

  Hypothesis Hty   : flow_ty nil (mfm_flow m) = Some T.
  Hypothesis Hcaps : flow_caps_ok (mfm_caps m) (mfm_flow m) = true.

  Lemma flow_machine_typed : has_type2 nil (elab_fm m) T (mfm_caps m).
  Proof.
    apply (flow_elaboration_preserves_declared_authority m T);
      assumption.
  Qed.

  (** Every governance decision in any run — whichever branches the
      data takes — is at a DECLARED class. *)
  Theorem flow_machine_run_confined :
    forall ps c',
      multi_step2 (mk_config (elab_fm m) ps nil nil) c' ->
      forall k d r,
        In (LGov k d r) (cfg_trace c') ->
        cap_mem k (mfm_caps m) = true.
  Proof.
    intros ps c' Hrun k d r Hin.
    eapply capability_confinement2.
    - apply flow_machine_typed.
    - exact Hrun.
    - exact Hin.
    - simpl. intro Habs. exact Habs.
  Qed.

  (** Every effect in any run has an Allow record in the trace. *)
  Theorem flow_machine_effects_authorized :
    forall ps c',
      multi_step2 (mk_config (elab_fm m) ps nil nil) c' ->
      forall k v,
        In (LEff k v) (cfg_trace c') ->
        exists r, In (LGov k GovAllow r) (cfg_trace c').
  Proof.
    intros ps c' Hrun k v Hin.
    eapply governance_soundness2.
    - exact Hrun.
    - exact Hin.
    - simpl. intro Habs. exact Habs.
  Qed.

End FlowMachineRuns.

(* ================================================================== *)
(** ** Witnesses: the taken branch governs; the untaken one leaves
       no governance shadow *)
(* ================================================================== *)

(** A machine that computes a bool, then DECIDES WHICH SUFFIX RUNS:
    the true branch performs a network action; the false branch
    would perform an email action. *)
Definition branch_demo : mt_flow :=
  MFStep (MS2Compute (MELit (MLBool true)))
    (MFDecide (MERef 0)
       (MFStep (MS2Action CapNetwork "http.get" "https://status" (MLStr ""))
          (MFDone (MERef 0)))
       (MFStep (MS2Action CapEmail "send" "ops@example.com" (MLStr ""))
          (MFDone (MERef 0)))).

Definition branch_machine : mt_flow_machine :=
  mk_mt_flow_machine (CapNetwork :: CapEmail :: nil) branch_demo.

Example branch_machine_checks :
  flow_ty nil branch_demo = Some TBool
  /\ flow_caps_ok (CapNetwork :: CapEmail :: nil) branch_demo = true.
Proof. split; reflexivity. Qed.

(** Fully computed under the allow-all policy set: the run takes
    the true branch — ONE governance decision, at CapNetwork. *)
Example flow_branch_taken_governs :
  let i := mk_intent CapNetwork "http.get" "https://status" (tstr "") in
  exists r,
    run_flow3 (allow_all :: nil) nil nil branch_demo
    = (tbool true,
       r :: nil,
       LSilent
         :: LSilent
         :: LGov CapNetwork GovAllow r
         :: LEff CapNetwork (realize i)
         :: LSilent
         :: nil).
Proof.
  eexists. reflexivity.
Qed.

(** The untaken branch's class NEVER APPEARS: an unexecuted suffix
    leaves no governance shadow. Inv 5, concretely. *)
Example flow_untaken_ungoverned :
  forall v ledger tr,
    run_flow3 (allow_all :: nil) nil nil branch_demo = (v, ledger, tr) ->
    gov_classes tr = (CapNetwork :: nil)
    /\ (forall d r, ~ In (LGov CapEmail d r) tr).
Proof.
  intros v ledger tr Hrun.
  vm_compute in Hrun.
  inversion Hrun; subst.
  split.
  - reflexivity.
  - intros d r Hin.
    simpl in Hin.
    destruct Hin as [H | [H | [H | [H | [H | H]]]]];
      try discriminate; try contradiction.
Qed.

(* ================================================================== *)
(** ** A [when:] guard is a decide over the guarded step's suffix *)
(* ================================================================== *)

(** mashinTalk's [when:] guard runs one step only when its condition
    holds, then the rest of the machine either way. In this calculus
    that is a decide whose true branch is the step followed by the
    rest and whose false branch is the rest alone, so no new run
    rule is needed: every rung-1 theorem above already covers it.

    What the predicted TRACE says about a guard (GAP-7384, ruling
    [guard-skip-record:1] (a)): the guard's verdict is ONE observable
    branch event, [LSilent], in both directions. When the guard is
    false that event is the whole record of the step: the run then
    continues as the rest alone, and the skipped step's class never
    appears in the governance sequence. The shipped runtime writes
    exactly that event for a false guard, a decision row under the
    step's name closed [:skipped] with [selected_arm "skip"]
    ([Runtime.ControlFlow.when_gate_skipped/3]), and the conformance
    oracle reads it back as the guard node's recorded verdict. *)
Definition MFGuard (c : mt_expr) (s : mt_step2) (rest : mt_flow) : mt_flow :=
  MFDecide c (MFStep s rest) rest.

(** A false guard: one branch event, then exactly the run of the
    rest; the governance sequence is the rest's, so the skipped step
    is never mediated and never effects. *)
Theorem guard_false_records_verdict :
  forall ps env ledger c s rest v l tr,
    eexpr env 0 c = tbool false ->
    run_flow3 ps env ledger (MFGuard c s rest) = (v, l, tr) ->
    exists tr_r,
      run_flow3 ps env ledger rest = (v, l, tr_r)
      /\ tr = LSilent :: tr_r
      /\ gov_pairs tr = gov_pairs tr_r.
Proof.
  intros ps env ledger c s rest v l tr Hc Hrun.
  unfold MFGuard in Hrun.
  exact (decide_takes_false ps env ledger c (MFStep s rest) rest v l tr Hc Hrun).
Qed.

(** A true guard: the same one branch event, then the step and the
    rest, so a step that ran is governed exactly as an unguarded one. *)
Theorem guard_true_runs_step :
  forall ps env ledger c s rest v l tr,
    eexpr env 0 c = tbool true ->
    run_flow3 ps env ledger (MFGuard c s rest) = (v, l, tr) ->
    exists tr_s,
      run_flow3 ps env ledger (MFStep s rest) = (v, l, tr_s)
      /\ tr = LSilent :: tr_s
      /\ gov_pairs tr = gov_pairs tr_s.
Proof.
  intros ps env ledger c s rest v l tr Hc Hrun.
  unfold MFGuard in Hrun.
  exact (decide_takes_true ps env ledger c (MFStep s rest) rest v l tr Hc Hrun).
Qed.

(** Witness: a guarded network action whose guard is false. The run
    records the verdict and nothing else: no governance decision, no
    effect. *)
Definition guard_demo : mt_flow :=
  MFGuard (MELit (MLBool false))
    (MS2Action CapNetwork "http.get" "https://status" (MLStr ""))
    (MFDone (MELit (MLBool true))).

Example guard_false_leaves_only_the_verdict :
  run_flow3 (allow_all :: nil) nil nil guard_demo
  = (tbool true, nil, LSilent :: nil).
Proof. reflexivity. Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                                    | What It Says                                       |
    |-------------------------------------------|----------------------------------------------------|
    | mt_flow / flow_ty / elab_flow             | Branching flows: decide selects a STEP SUFFIX      |
    | flow_elaboration_preserves_declared_authority | B1: header = effect type, both branches        |
    | flow_machine_header_honest                | Undeclared class: nowhere, either branch           |
    | subst_eflow                               | S2_Let substitution IS environment extension       |
    | run_step2_red                             | A step's term reduces to its run value in 0/1 steps|
    | run_flow3 / flow_machine_runs             | B2: text + policy compute the run, branch included |
    | decide_takes_true / decide_takes_false    | Inv 5: the governance sequence is the TAKEN suffix |
    | flow_run_eff_allowed                      | Mediation survives branching                       |
    | flow_machine_run_confined / _authorized   | B3: confinement + mediation, all runs, all branches|
    | branch witnesses                          | Taken branch governs; untaken leaves NO shadow     |
    | MFGuard / guard_false_records_verdict     | A false when: guard: one recorded verdict, no gov  |
    | guard_true_runs_step                      | A true when: guard: the verdict, then the step     |

    Rung 1 of the growth ladder complete. Next rungs (program doc
    §6): iteration (bounded, then tfix), approvals/suspension as a
    surface construct, the remaining effect kinds as capability
    classes, expressions as a disclosed pure oracle. *)
