(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTCoreCorrespondence: The Exact-Sequence Theorem (B2 proper)

    The run of ANY well-formed MT_core machine is COMPUTED by the
    machine's text and the policy — and the computation is realized,
    step for step, by the calculus's governed semantics.

    - [run_flow] computes, from the machine's steps and a policy
      set, the run's final value, its ledger, and its full trace.
    - [machine_runs] (the main theorem): the elaborated machine
      multi-steps to exactly that value, that ledger, and that
      trace. Every well-formed machine, every policy.
    - [run_flow_gov_exact]: the trace's governance labels are
      exactly the machine's action steps — same capability classes,
      same order — each with the decision the policy assigns to that
      action's intent. The machine's text and the policy determine
      the governance sequence; nothing else does.
    - [run_flow_eff_allowed]: effect labels appear exactly for the
      allowed actions, in order.

    Together with B1 (MTCore.v: the header is the term's authority),
    B3 (MTCoreTransfer.v: confinement/mediation/type safety for all
    runs), and the witnesses (MTCoreSemantics.v), this completes
    theorem B for MT_core as defined: the machine you read is the
    behavior you get, as one machine-checked correspondence.

    Axiom note: uses the calculus's two disclosed oracle axioms
    ([realize_is_value], [realize_well_typed]) — allowed actions
    bind the oracle's response, so the run theorem inherits the
    stated trust base. The pure trace lemmas
    ([run_flow_gov_exact], [run_flow_eff_allowed]) are axiom-free
    computations over [run_flow].

    Reference: extension program, theorem B, in
    docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool
  Arith.Arith
  Lia.

From MashinGov.lambda_intent Require Import
  Syntax Typing Semantics Metatheory MTCore.

Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(* ================================================================== *)
(** ** Multi-step transitivity *)
(* ================================================================== *)

Lemma multi_trans :
  forall a b c, multi_step a b -> multi_step b c -> multi_step a c.
Proof.
  intros a b c H. induction H; intros; eauto using MS_Step.
Qed.

(* ================================================================== *)
(** ** Closed terms are fixed by shift and subst *)
(* ================================================================== *)

(** ** Atomic values

    Every value an MT_core run ever binds is ATOMIC: a literal,
    [tdenied], or [tsuspended]. Literals are atomic by construction;
    the oracle's responses are atomic by canonical forms at
    [TResponse] (proved below). Atomic terms are definitionally
    fixed by [shift] and [subst], which is exactly what the
    substitution lemma needs. *)

Inductive atomic : tm -> Prop :=
  | at_int  : forall n, atomic (tint n)
  | at_bool : forall b, atomic (tbool b)
  | at_str  : forall st, atomic (tstr st)
  | at_denied : atomic tdenied
  | at_susp   : atomic tsuspended.

Lemma atomic_value : forall v, atomic v -> value v.
Proof. intros v H; destruct H; constructor. Qed.

Lemma atomic_shift_id : forall v, atomic v -> forall d c, shift d c v = v.
Proof. intros v H d c; destruct H; reflexivity. Qed.

Lemma atomic_subst_id : forall v, atomic v -> forall x s, subst x s v = v.
Proof. intros v H x s; destruct H; reflexivity. Qed.

(** Canonical forms at [TResponse]: a VALUE of response type is
    [tdenied] or [tsuspended] — no other value constructor types at
    [TResponse]. In particular the oracle's well-typed value
    responses are atomic. *)

Lemma value_typed_response_shape :
  forall v k kap,
    value v ->
    has_type nil v (TResponse k) kap ->
    v = tdenied \/ v = tsuspended.
Proof.
  intros v k kap Hval Htype.
  remember (@nil ty) as G eqn:HG.
  remember (TResponse k) as T eqn:HT.
  revert k HT.
  induction Htype; intros k0 HT; subst; try discriminate;
    try (inversion Hval; fail).
  - (* T_Denied *) left; reflexivity.
  - (* T_Suspended *) right; reflexivity.
  - (* T_Sub *) eauto.
Qed.

(** Good values: atomic and typed. The run's environment entries. *)
Definition good (v : tm) (T : ty) : Prop :=
  atomic v /\ has_type nil v T cap_empty.

Lemma good_value : forall v T, good v T -> value v.
Proof. intros v T [Ha _]; apply atomic_value; exact Ha. Qed.

Lemma good_shift_id :
  forall v T, good v T -> forall d c, shift d c v = v.
Proof. intros v T [Ha _]; apply atomic_shift_id; exact Ha. Qed.

Lemma good_subst_id :
  forall v T, good v T -> forall x s, subst x s v = v.
Proof. intros v T [Ha _]; apply atomic_subst_id; exact Ha. Qed.

Lemma elab_lit_atomic : forall l, atomic (elab_lit l).
Proof. destruct l; constructor. Qed.

(* ================================================================== *)
(** ** Forall2 helpers *)
(* ================================================================== *)

Lemma Forall2_length_eq :
  forall (A B : Type) (P : A -> B -> Prop) l1 l2,
    Forall2 P l1 l2 -> List.length l1 = List.length l2.
Proof.
  intros A B P l1 l2 H; induction H; simpl; auto.
Qed.

Lemma Forall2_nth_error :
  forall (A B : Type) (P : A -> B -> Prop) l1 l2 n y,
    Forall2 P l1 l2 ->
    nth_error l2 n = Some y ->
    exists x, nth_error l1 n = Some x /\ P x y.
Proof.
  intros A B P l1 l2 n y H. revert n.
  induction H; intros n Hn.
  - destruct n; discriminate.
  - destruct n; simpl in *.
    + inversion Hn; subst. eauto.
    + eauto.
Qed.

(* ================================================================== *)
(** ** Environment-based elaboration *)
(* ================================================================== *)

(** [env] holds the VALUES of already-executed steps (global
    positions 0..|env|-1). Refs into env resolve immediately; refs
    to in-flow steps become de Bruijn indices under the flow's own
    let binders ([d] counts them). *)

Definition eexpr (env : list tm) (d : nat) (e : mt_expr) : tm :=
  match e with
  | MELit l => elab_lit l
  | MERef g =>
      match nth_error env g with
      | Some v => v
      | None => tvar (d - S (g - List.length env))
      end
  end.

Definition estep (env : list tm) (d : nat) (s : mt_step) : tm :=
  match s with
  | MSCompute e => eexpr env d e
  | MSAction k a tgt p => task k a tgt (elab_lit p)
  | MSDecide c t f =>
      tif (eexpr env d c) (eexpr env d t) (eexpr env d f)
  end.

Fixpoint eelab (env : list tm) (d : nat) (ss : list mt_step) : tm :=
  match ss with
  | nil => tint 0
  | s :: nil => estep env d s
  | s :: rest => tlet (estep env d s) (eelab env (S d) rest)
  end.

(** At the empty environment, [eelab] IS the machine elaboration. *)

Lemma eexpr_nil : forall d e, eexpr nil d e = elab_expr d e.
Proof.
  intros d e. destruct e as [l | g]; simpl.
  - reflexivity.
  - destruct g; reflexivity.
Qed.

Lemma estep_nil : forall d s, estep nil d s = elab_step d s.
Proof.
  intros d s. destruct s; simpl; repeat rewrite eexpr_nil; reflexivity.
Qed.

Lemma eelab_nil : forall ss d, eelab nil d ss = elab_steps d ss.
Proof.
  induction ss as [| s rest IH]; intros d; simpl.
  - reflexivity.
  - destruct rest as [| s2 rest'].
    + apply estep_nil.
    + rewrite estep_nil. rewrite IH. reflexivity.
Qed.

(* ================================================================== *)
(** ** Reference bounds (from well-formedness) *)
(* ================================================================== *)

Definition expr_ok (bound : nat) (e : mt_expr) : bool :=
  match e with
  | MELit _ => true
  | MERef g => (g <? bound)%nat
  end.

Definition step_ok (bound : nat) (s : mt_step) : bool :=
  match s with
  | MSCompute e => expr_ok bound e
  | MSAction _ _ _ _ => true
  | MSDecide c t f =>
      andb (expr_ok bound c) (andb (expr_ok bound t) (expr_ok bound f))
  end.

Fixpoint flow_ok (bound : nat) (ss : list mt_step) : bool :=
  match ss with
  | nil => true
  | s :: rest => andb (step_ok bound s) (flow_ok (S bound) rest)
  end.

Lemma expr_ty_expr_ok :
  forall tys0 e T, expr_ty tys0 e = Some T -> expr_ok (List.length tys0) e = true.
Proof.
  intros tys0 e T H. destruct e as [l | g]; simpl in *.
  - reflexivity.
  - apply Nat.ltb_lt. apply nth_error_Some. congruence.
Qed.

Lemma steps_ty_flow_ok :
  forall ss tys0 tys,
    steps_ty tys0 ss = Some tys ->
    flow_ok (List.length tys0) ss = true.
Proof.
  induction ss as [| s rest IH]; intros tys0 tys H; simpl in *.
  - reflexivity.
  - destruct (step_ty tys0 s) as [T |] eqn:Hs; try discriminate.
    apply andb_true_intro. split.
    + destruct s as [e | k a tgt p | c t f]; simpl in *.
      * eapply expr_ty_expr_ok; eauto.
      * reflexivity.
      * destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
        destruct Tc; try discriminate.
        destruct (expr_ty tys0 t) as [T1 |] eqn:Ht; try discriminate.
        destruct (expr_ty tys0 f) as [T2 |] eqn:Hf; try discriminate.
        apply andb_true_intro. split.
        -- eapply expr_ty_expr_ok; eauto.
        -- apply andb_true_intro. split;
             eapply expr_ty_expr_ok; eauto.
    + assert (Hrec : flow_ok (List.length (tys0 ++ T :: nil)) rest = true)
        by (eapply IH; exact H).
      rewrite app_length in Hrec. simpl in Hrec.
      replace (List.length tys0 + 1) with (S (List.length tys0)) in Hrec by lia.
      exact Hrec.
Qed.

(* ================================================================== *)
(** ** The substitution lemma (the crux) *)
(* ================================================================== *)

Section SubstElab.

  Variable v : tm.
  Hypothesis Hv_shift : forall d c, shift d c v = v.
  Hypothesis Hv_subst : forall x s, subst x s v = v.
  Variable env : list tm.
  Hypothesis Henv_subst :
    Forall (fun w => forall x s, subst x s w = w) env.

  Lemma env_subst_id :
    forall g w, nth_error env g = Some w -> forall x s, subst x s w = w.
  Proof.
    intros g w Hg x s.
    rewrite Forall_forall in Henv_subst.
    apply Henv_subst. eapply nth_error_In; eauto.
  Qed.

  Lemma subst_elab_lit :
    forall l x, subst x v (elab_lit l) = elab_lit l.
  Proof. destruct l; reflexivity. Qed.

  Lemma subst_eexpr :
    forall e y,
      expr_ok (S (List.length env) + y) e = true ->
      subst y v (eexpr env (S y) e) = eexpr (env ++ v :: nil) y e.
  Proof.
    intros e y Hok.
    destruct e as [l | g]; simpl in *.
    - apply subst_elab_lit.
    - apply Nat.ltb_lt in Hok.
      destruct (nth_error env g) as [w |] eqn:Hg.
      + (* ref into env *)
        rewrite nth_error_app1
          by (apply nth_error_Some; congruence).
        rewrite Hg.
        eapply env_subst_id; eauto.
      + (* ref at or beyond env *)
        apply nth_error_None in Hg.
        destruct (Nat.eq_dec g (List.length env)) as [Heq | Hneq].
        * (* the just-bound step *)
          subst g.
          rewrite Nat.sub_diag. simpl.
          rewrite Nat.sub_0_r.
          rewrite nth_error_app2 by lia.
          rewrite Nat.sub_diag. simpl.
          rewrite Nat.eqb_refl. reflexivity.
        * (* a later in-flow step, bound within *)
          assert (Hgt : g > List.length env) by lia.
          assert (Hlt : g < S (List.length env) + y) by exact Hok.
          rewrite nth_error_app2 by lia.
          destruct (nth_error (v :: nil) (g - List.length env)) eqn:Hn.
          { destruct (g - List.length env) as [| q] eqn:Hq; [lia |].
            destruct q; simpl in Hn; discriminate. }
          rewrite app_length. simpl.
          replace (S y - S (g - List.length env))
            with (y - (g - List.length env)) by lia.
          set (n := y - (g - List.length env)).
          assert (Hn_lt : n < y) by (unfold n; lia).
          destruct (Nat.eqb_spec n y); [lia |].
          destruct (Nat.ltb_spec y n); [lia |].
          f_equal. unfold n. lia.
  Qed.

  Lemma subst_estep :
    forall s y,
      step_ok (S (List.length env) + y) s = true ->
      subst y v (estep env (S y) s) = estep (env ++ v :: nil) y s.
  Proof.
    intros s y Hok.
    destruct s as [e | k a tgt p | c t f]; simpl in *.
    - apply subst_eexpr; exact Hok.
    - rewrite subst_elab_lit. reflexivity.
    - apply andb_prop in Hok. destruct Hok as [Hc Hok].
      apply andb_prop in Hok. destruct Hok as [Ht Hf].
      rewrite (subst_eexpr c y Hc).
      rewrite (subst_eexpr t y Ht).
      rewrite (subst_eexpr f y Hf).
      reflexivity.
  Qed.

  Lemma subst_eelab :
    forall ss x,
      flow_ok (S (List.length env) + x) ss = true ->
      subst x v (eelab env (S x) ss) = eelab (env ++ v :: nil) x ss.
  Proof.
    induction ss as [| s rest IH]; intros x Hok.
    - reflexivity.
    - simpl in Hok. apply andb_prop in Hok. destruct Hok as [Hs Hrest].
      destruct rest as [| s2 rest'].
      + apply subst_estep. exact Hs.
      + change (eelab env (S x) (s :: s2 :: rest'))
          with (tlet (estep env (S x) s)
                     (eelab env (S (S x)) (s2 :: rest'))).
        change (eelab (env ++ v :: nil) x (s :: s2 :: rest'))
          with (tlet (estep (env ++ v :: nil) x s)
                     (eelab (env ++ v :: nil) (S x) (s2 :: rest'))).
        cbn [subst].
        rewrite (subst_estep s x Hs).
        rewrite Hv_shift.
        assert (Hrest' :
            flow_ok (S (List.length env) + S x) (s2 :: rest') = true).
        { replace (S (List.length env) + S x)
            with (S (S (List.length env) + x)) by lia.
          exact Hrest. }
        rewrite (IH (S x) Hrest').
        reflexivity.
  Qed.

End SubstElab.

(* ================================================================== *)
(** ** Typing of environment-resolved expressions *)
(* ================================================================== *)

Lemma eexpr_good :
  forall env tys0 e T,
    Forall2 good env tys0 ->
    expr_ty tys0 e = Some T ->
    good (eexpr env 0 e) T.
Proof.
  intros env tys0 e T Hf He.
  destruct e as [l | g]; simpl in *.
  - inversion He; subst. split.
    + apply elab_lit_atomic.
    + apply elab_lit_typed.
  - destruct (Forall2_nth_error _ _ _ _ _ _ _ Hf He)
      as [w [Hw Hgood]].
    rewrite Hw. exact Hgood.
Qed.

(* ================================================================== *)
(** ** The run, computed *)
(* ================================================================== *)

Definition action_intent (k : cap_class) (a tgt : string) (p : mt_lit)
  : intent_val :=
  mk_intent k a tgt (elab_lit p).

Definition run_step (ps : policy_set) (env : list tm)
  (ledger : list decision_record) (s : mt_step)
  : tm * list decision_record * trace :=
  match s with
  | MSCompute e => (eexpr env 0 e, ledger, nil)
  | MSAction k a tgt p =>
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
  | MSDecide c t f =>
      match eexpr env 0 c with
      | tbool true => (eexpr env 0 t, ledger, LSilent :: nil)
      | tbool false => (eexpr env 0 f, ledger, LSilent :: nil)
      | _ => (tint 0, ledger, nil)   (* unreachable when well-formed *)
      end
  end.

Fixpoint run_flow (ps : policy_set) (env : list tm)
  (ledger : list decision_record) (ss : list mt_step)
  : tm * list decision_record * trace :=
  match ss with
  | nil => (tint 0, ledger, nil)
  | s :: rest =>
      match run_step ps env ledger s with
      | (v, ledger', tr_s) =>
          match rest with
          | nil => (v, ledger', tr_s)
          | _ :: _ =>
              match run_flow ps (env ++ v :: nil) ledger' rest with
              | (vf, ledgerf, tr_rest) =>
                  (vf, ledgerf, tr_s ++ (LSilent :: nil) ++ tr_rest)
              end
          end
      end
  end.

(** The step's computed value is good at the step's checked type. *)
Lemma run_step_good :
  forall ps env tys0 ledger s T v ledger' tr_s,
    Forall2 good env tys0 ->
    step_ty tys0 s = Some T ->
    run_step ps env ledger s = (v, ledger', tr_s) ->
    good v T.
Proof.
  intros ps env tys0 ledger s T v ledger' tr_s Hf Hty Hrun.
  destruct s as [e | k a tgt p | c t f]; simpl in *.
  - inversion Hrun; subst.
    eapply eexpr_good; eauto.
  - inversion Hty; subst T.
    destruct (eval_policy_set ps (action_intent k a tgt p)) eqn:Hd;
      inversion Hrun; subst; split.
    + (* atomic (realize i): canonical forms at TResponse *)
      destruct (value_typed_response_shape
                  (realize (action_intent k a tgt p)) k cap_empty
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

Lemma env_good_subst_inv :
  forall env tys0,
    Forall2 good env tys0 ->
    Forall (fun w => forall x s, subst x s w = w) env.
Proof.
  intros env tys0 H. induction H; constructor.
  - intros x0 s0. eapply good_subst_id; eauto.
  - exact IHForall2.
Qed.

Lemma run_steps :
  forall ss env tys0 tys ps ledger tr,
    Forall2 good env tys0 ->
    steps_ty tys0 ss = Some tys ->
    List.length env = List.length tys0 ->
    ss <> nil ->
    forall v ledger' tr',
      run_flow ps env ledger ss = (v, ledger', tr') ->
      multi_step (mk_config (eelab env 0 ss) ps ledger tr)
                 (mk_config v ps ledger' (tr ++ tr'))
      /\ value v.
Proof.
  induction ss as [| s rest IH];
    intros env tys0 tys ps ledger tr Hf Hty Hlen Hne v ledger' tr' Hrun.
  - exfalso; apply Hne; reflexivity.
  - simpl in Hty.
    destruct (step_ty tys0 s) as [T |] eqn:HstepT; try discriminate.
    simpl in Hrun.
    destruct (run_step ps env ledger s) as [[v0 ledger0] tr0] eqn:Hrs.
    assert (Hgood0 : good v0 T)
      by (eapply run_step_good; eauto).
    (* How the bound term reduces to v0: 0 or 1 small steps. *)
    assert (Hred :
               (estep env 0 s = v0 /\ ledger0 = ledger /\ tr0 = nil)
               \/ step (mk_config (estep env 0 s) ps ledger tr)
                       (mk_config v0 ps ledger0 (tr ++ tr0))).
    { destruct s as [e | k a tgt p | c t f]; simpl in Hrs; simpl.
      - (* compute: already the value *)
        left. inversion Hrs; subst. auto.
      - (* action: one governed step *)
        right.
        destruct (eval_policy_set ps (action_intent k a tgt p)) eqn:Hd;
          inversion Hrs; subst.
        + apply E_Allow.
          * unfold gov_interpret.
            unfold action_intent in Hd. rewrite Hd. reflexivity.
          * reflexivity.
          * apply elab_lit_value.
        + apply E_Deny.
          * unfold gov_interpret.
            unfold action_intent in Hd. rewrite Hd. reflexivity.
          * apply elab_lit_value.
        + apply E_Escalate.
          * unfold gov_interpret.
            unfold action_intent in Hd. rewrite Hd. reflexivity.
          * apply elab_lit_value.
      - (* decide: one pure step *)
        right.
        simpl in HstepT.
        destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
        destruct Tc; try discriminate.
        destruct (eexpr_good env tys0 c TBool Hf Hc) as [Hcv Hct].
        destruct (value_typed_bool_shape _ _ (atomic_value _ Hcv) Hct)
          as [Hb | Hb];
          rewrite Hb in Hrs |- *; inversion Hrs; subst.
        + apply E_IfTrue.
        + apply E_IfFalse. }
    destruct rest as [| s2 rest'].
    + (* LAST step *)
      simpl in Hty. inversion Hty; subst tys.
      inversion Hrun; subst v0 ledger0 tr0.
      simpl eelab.
      destruct Hred as [[Hval [Hl Ht0]] | Hstep].
      * (* compute: zero steps *)
        subst. rewrite app_nil_r.
        split; [apply MS_Refl | eapply good_value; exact Hgood0].
      * split; [| eapply good_value; exact Hgood0].
        eapply MS_Step; [exact Hstep | apply MS_Refl].
    + (* INTERIOR step *)
      destruct (run_flow ps (env ++ v0 :: nil) ledger0 (s2 :: rest'))
        as [[vf ledgerf] tr_rest] eqn:Hrf.
      inversion Hrun; subst v ledger' tr'.
      (* the term: tlet (estep env 0 s) (eelab env 1 (s2::rest')) *)
      simpl eelab.
      set (body := eelab env 1 (s2 :: rest')).
      (* Phase 1: reduce the bound term to v0 *)
      assert (Hphase1 :
          multi_step (mk_config (tlet (estep env 0 s) body) ps ledger tr)
                     (mk_config (tlet v0 body) ps ledger0 (tr ++ tr0))).
      { destruct Hred as [[Hval [Hl Ht0]] | Hstep].
        - subst. rewrite app_nil_r. apply MS_Refl.
        - eapply MS_Step; [| apply MS_Refl].
          change (tlet (estep env 0 s) body)
            with (plug (EC_LetBind EC_Hole body) (estep env 0 s)).
          change (tlet v0 body)
            with (plug (EC_LetBind EC_Hole body) v0).
          apply E_Ctx.
          + discriminate.
          + exact Hstep. }
      (* Phase 2: E_Let, with the substitution lemma *)
      assert (Hok' : flow_ok (S (List.length env) + 0) (s2 :: rest') = true).
      { replace (S (List.length env) + 0)
          with (S (List.length env)) by lia.
        rewrite Hlen.
        replace (S (List.length tys0))
          with (List.length (tys0 ++ T :: nil))
          by (rewrite app_length; simpl; lia).
        eapply steps_ty_flow_ok; eauto. }
      assert (Hsubst :
          subst_top v0 body = eelab (env ++ v0 :: nil) 0 (s2 :: rest')).
      { unfold subst_top, body.
        exact (subst_eelab v0
                 (good_shift_id v0 T Hgood0)
                 env
                 (env_good_subst_inv env tys0 Hf)
                 (s2 :: rest') 0 Hok'). }
      assert (Hphase2 :
          step (mk_config (tlet v0 body) ps ledger0 (tr ++ tr0))
               (mk_config (eelab (env ++ v0 :: nil) 0 (s2 :: rest'))
                          ps ledger0
                          ((tr ++ tr0) ++ (LSilent :: nil)))).
      { rewrite <- Hsubst. apply E_Let. eapply good_value; exact Hgood0. }
      (* Phase 3: the induction hypothesis on the rest *)
      assert (Hphase3 :
          multi_step
            (mk_config (eelab (env ++ v0 :: nil) 0 (s2 :: rest'))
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
      eapply multi_trans; [exact Hphase1 |].
      eapply MS_Step; [exact Hphase2 |].
      replace (((tr ++ tr0) ++ (LSilent :: nil)) ++ tr_rest)
        with (tr ++ tr0 ++ LSilent :: tr_rest) in Hphase3
        by (repeat rewrite <- app_assoc; reflexivity).
      exact Hphase3.
Qed.

(* ================================================================== *)
(** ** THE THEOREM: the machine's run is computed by its text *)
(* ================================================================== *)

Theorem machine_runs :
  forall (m : mt_machine) (tys : list ty) (ps : policy_set)
         v ledger tr,
    steps_ty nil (mm_steps m) = Some tys ->
    mm_steps m <> nil ->
    run_flow ps nil nil (mm_steps m) = (v, ledger, tr) ->
    multi_step (mk_config (elab m) ps nil nil)
               (mk_config v ps ledger tr)
    /\ value v.
Proof.
  intros m tys ps v ledger tr Hty Hne Hrun.
  unfold elab.
  rewrite <- (eelab_nil (mm_steps m) 0).
  destruct (run_steps (mm_steps m) nil nil tys ps nil nil
              (Forall2_nil _) Hty eq_refl Hne v ledger tr Hrun)
    as [Hms Hval].
  simpl in Hms.
  split; [exact Hms | exact Hval].
Qed.

(* ================================================================== *)
(** ** The exact governance sequence *)
(* ================================================================== *)

(** Governance labels of a trace, as (class, decision) pairs. *)
Fixpoint gov_pairs (tr : trace) : list (cap_class * gov_decision) :=
  match tr with
  | nil => nil
  | LGov k d _ :: rest => (k, d) :: gov_pairs rest
  | _ :: rest => gov_pairs rest
  end.

(** The machine's action steps, with the policy's decision on each. *)
Fixpoint action_pairs (ps : policy_set) (ss : list mt_step)
  : list (cap_class * gov_decision) :=
  match ss with
  | nil => nil
  | MSAction k a tgt p :: rest =>
      (k, eval_policy_set ps (action_intent k a tgt p))
        :: action_pairs ps rest
  | _ :: rest => action_pairs ps rest
  end.

Lemma gov_pairs_app :
  forall t1 t2, gov_pairs (t1 ++ t2) = gov_pairs t1 ++ gov_pairs t2.
Proof.
  induction t1 as [| l t1 IH]; intros t2; simpl.
  - reflexivity.
  - destruct l; simpl; rewrite IH; reflexivity.
Qed.

(** THE EXACT SEQUENCE: the run's governance labels are exactly the
    machine's action steps, same classes, same order, each with the
    decision the policy assigns to that action's intent. The
    machine's text and the policy determine the governance sequence
    of every run. Axiom-free (a pure computation over run_flow). *)

Theorem run_flow_gov_exact :
  forall ss ps env ledger v ledger' tr,
    run_flow ps env ledger ss = (v, ledger', tr) ->
    gov_pairs tr = action_pairs ps ss.
Proof.
  induction ss as [| s rest IH]; intros ps env ledger v ledger' tr Hrun;
    simpl in Hrun.
  - inversion Hrun; subst. reflexivity.
  - destruct (run_step ps env ledger s) as [[v0 ledger0] tr0] eqn:Hrs.
    assert (Hgp0 : gov_pairs tr0 = action_pairs ps (s :: nil)).
    { destruct s as [e | k a tgt p | c t f]; simpl in Hrs.
      - inversion Hrs; subst. reflexivity.
      - destruct (eval_policy_set ps (action_intent k a tgt p)) eqn:Hd;
          inversion Hrs; subst; simpl; rewrite Hd; reflexivity.
      - destruct (eexpr env 0 c) as
          [| b | | | | | | | | | | | | | | |] eqn:Hc;
          try (inversion Hrs; subst; reflexivity).
        destruct b; inversion Hrs; subst; reflexivity. }
    destruct rest as [| s2 rest'].
    + inversion Hrun; subst v0 ledger0 tr0.
      simpl in Hgp0.
      destruct s as [e | k a tgt p | c t f]; simpl in *; exact Hgp0.
    + destruct (run_flow ps (env ++ v0 :: nil) ledger0 (s2 :: rest'))
        as [[vf ledgerf] tr_rest] eqn:Hrf.
      inversion Hrun; subst v ledger' tr.
      rewrite gov_pairs_app. cbn [gov_pairs].
      rewrite (IH _ _ _ _ _ _ Hrf).
      simpl in Hgp0.
      destruct s as [e | k a tgt p | c t f]; simpl in *;
        rewrite Hgp0; simpl; reflexivity.
Qed.

(** Effects appear exactly for the ALLOWED actions, in order. *)

Fixpoint eff_classes (tr : trace) : list cap_class :=
  match tr with
  | nil => nil
  | LEff k _ :: rest => k :: eff_classes rest
  | _ :: rest => eff_classes rest
  end.

Fixpoint allowed_classes (ps : policy_set) (ss : list mt_step)
  : list cap_class :=
  match ss with
  | nil => nil
  | MSAction k a tgt p :: rest =>
      match eval_policy_set ps (action_intent k a tgt p) with
      | GovAllow => k :: allowed_classes ps rest
      | _ => allowed_classes ps rest
      end
  | _ :: rest => allowed_classes ps rest
  end.

Lemma eff_classes_app :
  forall t1 t2, eff_classes (t1 ++ t2) = eff_classes t1 ++ eff_classes t2.
Proof.
  induction t1 as [| l t1 IH]; intros t2; simpl.
  - reflexivity.
  - destruct l; simpl; rewrite IH; reflexivity.
Qed.

Theorem run_flow_eff_allowed :
  forall ss ps env ledger v ledger' tr,
    run_flow ps env ledger ss = (v, ledger', tr) ->
    eff_classes tr = allowed_classes ps ss.
Proof.
  induction ss as [| s rest IH]; intros ps env ledger v ledger' tr Hrun;
    simpl in Hrun.
  - inversion Hrun; subst. reflexivity.
  - destruct (run_step ps env ledger s) as [[v0 ledger0] tr0] eqn:Hrs.
    assert (Hec0 : eff_classes tr0 = allowed_classes ps (s :: nil)).
    { destruct s as [e | k a tgt p | c t f]; simpl in Hrs.
      - inversion Hrs; subst. reflexivity.
      - destruct (eval_policy_set ps (action_intent k a tgt p)) eqn:Hd;
          inversion Hrs; subst; simpl; rewrite Hd; reflexivity.
      - destruct (eexpr env 0 c) as
          [| b | | | | | | | | | | | | | | |] eqn:Hc;
          try (inversion Hrs; subst; reflexivity).
        destruct b; inversion Hrs; subst; reflexivity. }
    destruct rest as [| s2 rest'].
    + inversion Hrun; subst v0 ledger0 tr0.
      simpl in Hec0.
      destruct s as [e | k a tgt p | c t f]; simpl in *; exact Hec0.
    + destruct (run_flow ps (env ++ v0 :: nil) ledger0 (s2 :: rest'))
        as [[vf ledgerf] tr_rest] eqn:Hrf.
      inversion Hrun; subst v ledger' tr.
      rewrite eff_classes_app. cbn [eff_classes].
      rewrite (IH _ _ _ _ _ _ Hrf).
      simpl in Hec0.
      destruct s as [e | k a tgt p | c t f]; simpl in *;
        rewrite Hec0; simpl; try reflexivity.
      destruct (eval_policy_set ps (action_intent k a tgt p));
        reflexivity.
Qed.

(* ================================================================== *)
(** ** The capstone: machine text + policy = the whole run *)
(* ================================================================== *)

Theorem intent_machine_correspondence :
  forall (m : mt_machine) (tys : list ty) (ps : policy_set),
    steps_ty nil (mm_steps m) = Some tys ->
    mm_steps m <> nil ->
    exists v ledger tr,
      run_flow ps nil nil (mm_steps m) = (v, ledger, tr)
      /\ multi_step (mk_config (elab m) ps nil nil)
                    (mk_config v ps ledger tr)
      /\ value v
      /\ gov_pairs tr = action_pairs ps (mm_steps m)
      /\ eff_classes tr = allowed_classes ps (mm_steps m).
Proof.
  intros m tys ps Hty Hne.
  destruct (run_flow ps nil nil (mm_steps m)) as [[v ledger] tr] eqn:Hrun.
  exists v, ledger, tr.
  split; [reflexivity |].
  destruct (machine_runs m tys ps v ledger tr Hty Hne Hrun)
    as [Hms Hval].
  repeat split; auto.
  - eapply run_flow_gov_exact; eauto.
  - eapply run_flow_eff_allowed; eauto.
Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                          | What It Says                                        |
    |---------------------------------|-----------------------------------------------------|
    | typed_shift_id / typed_subst_id | Closed terms are fixed by shift and subst           |
    | eelab / eelab_nil               | Environment elaboration; agrees with elab at nil    |
    | subst_eelab                     | E_Let's substitution IS environment extension       |
    | run_flow                        | The run, computed from machine text + policy        |
    | run_steps / machine_runs        | The computed run is the actual run (any machine,    |
    |                                 | any policy)                                         |
    | run_flow_gov_exact              | Governance labels = the action steps, in order,     |
    |                                 | with the policy's decisions (axiom-free)            |
    | run_flow_eff_allowed            | Effects = exactly the allowed actions, in order     |
    | intent_machine_correspondence   | THE B2 CAPSTONE: text + policy determine the run    |

    This completes theorem B for MT_core as defined. Remaining scope
    growth (deliberate, separately gated): ref-valued action
    parameters (a T_Ask extension in the PUBLIC calculus artifact)
    and richer step forms toward full mashinTalk. *)
