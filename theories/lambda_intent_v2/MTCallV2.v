(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTCallV2: Machine Calls — Delegation Cannot Escalate (Growth Ladder Rung 4)

    The composition rung of the MT_core growth ladder (program doc
    §6): a machine CALLS another machine. The call discipline is
    the runtime's (DelegationNonEscalation / GAP-228, anchored in
    AuthorityNonAmplification.call_step_models_delegation): a
    callee executes under a capability ceiling bounded by the
    caller's envelope, at its own machine boundary.

    Program flows [mt_prog] extend the flow language with

        MPCall ccaps callee rest

    — invoke [callee] (itself a full program: calls NEST), whose
    DECLARED capability set is [ccaps], then continue with the
    callee's result bound. The checker enforces the delegation
    discipline: the call is admitted only if [ccaps] is WITHIN the
    caller's header ([cap_subset_b]) — the surface form of the
    intersection ceiling (an overreaching callee is REFUSED, not
    silently narrowed) — and the callee's body is checked against
    ITS OWN header, from a FRESH environment: the machine boundary
    means a callee cannot reference the caller's steps.

    Results (the four-theorem shape, plus the rung's own):

    - B1  [prog_elaboration_preserves_declared_authority]: the
      composed machine types at the CALLER's header — a call
      cannot smuggle capabilities into the composition; and
      [call_cannot_smuggle]: a class undeclared by the CALLER
      occurs nowhere in the elaborated composition — not even
      inside the callee. Static delegation non-escalation.
    - B2  [prog_machine_runs]: run_prog computes the composed run —
      the callee executes at its boundary (fresh environment), its
      receipts CHAIN INTO THE SAME LEDGER, and its result flows to
      the caller.
    - THE RUNG'S THEOREM [callee_segment_confined] +
      [delegation_cannot_escalate]: in the composed run's trace,
      every governance decision of the CALLEE SEGMENT is at a class
      within the callee's declared set — and therefore within the
      caller's envelope. The effective-capability ceiling, at trace
      granularity.
    - B3 by instantiation: composed runs are confined and mediated
      ([prog_machine_run_confined] / [_effects_authorized]).
    - Witnesses: a caller {network, email} invoking a {network}
      sub-machine — checked, run computed end to end (the callee's
      receipt chains before the caller's); and an overreaching
      callee (declares file access the caller lacks) REJECTED by
      the checker.

    Proof machinery built for the rung: closed elaborations are
    shift/subst-fixed ([shift_elab_prog_id] / [subst_elab_prog_id],
    syntactic, from the reference bounds) and type in ANY context
    ([closed_weaken]) — which is exactly the machine boundary
    stated de Bruijn-ly: a machine's meaning does not depend on
    where it is called from.

    Reference: program doc §6, rung 4;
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
  TypingV2 SemanticsV2 MediationV2 PreservationV2 ConfinementV2
  MTCoreV2 MTCoreCorrespondenceV2 MTFlowV2.

Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(* ================================================================== *)
(** ** Boolean capability inclusion, reflected *)
(* ================================================================== *)

Definition cap_subset_b (A B : cap_set) : bool :=
  forallb (fun k => cap_mem k B) A.

Lemma cap_subset_b_sound :
  forall A B, cap_subset_b A B = true -> cap_subset A B.
Proof.
  intros A B H k Hk.
  unfold cap_mem in Hk. apply existsb_exists in Hk.
  destruct Hk as [k' [Hin Heq]].
  destruct (cap_class_eq_dec k k') as [-> | ]; [| discriminate].
  unfold cap_subset_b in H.
  rewrite forallb_forall in H.
  apply H. exact Hin.
Qed.

(* ================================================================== *)
(** ** Programs: flows with machine calls (calls nest) *)
(* ================================================================== *)

Inductive mt_prog : Type :=
  | MPDone   : mt_expr -> mt_prog
  | MPStep   : mt_step2 -> mt_prog -> mt_prog
  | MPDecide : mt_expr -> mt_prog -> mt_prog -> mt_prog
  | MPCall   : cap_set -> mt_prog -> mt_prog -> mt_prog.

Record mt_prog_machine : Type := mk_mt_prog_machine {
  mpm_caps : cap_set;
  mpm_prog : mt_prog;
}.

(* ================================================================== *)
(** ** The checker *)
(* ================================================================== *)

Fixpoint prog_ty (outs : list ty) (p : mt_prog) : option ty :=
  match p with
  | MPDone e => expr_ty outs e
  | MPStep s rest =>
      match step_ty2 outs s with
      | Some T => prog_ty (outs ++ (T :: nil)) rest
      | None => None
      end
  | MPDecide c t f =>
      match expr_ty outs c, prog_ty outs t, prog_ty outs f with
      | Some TBool, Some T1, Some T2 =>
          if ty_eq_dec T1 T2 then Some T1 else None
      | _, _, _ => None
      end
  | MPCall _ callee rest =>
      (* THE MACHINE BOUNDARY: the callee is checked from a FRESH
         environment — it cannot reference the caller's steps. *)
      match prog_ty nil callee with
      | Some Tc => prog_ty (outs ++ (Tc :: nil)) rest
      | None => None
      end
  end.

Fixpoint prog_caps_ok (caps : cap_set) (p : mt_prog) : bool :=
  match p with
  | MPDone _ => true
  | MPStep s rest =>
      andb (step_caps_ok2 caps s) (prog_caps_ok caps rest)
  | MPDecide _ t f =>
      andb (prog_caps_ok caps t) (prog_caps_ok caps f)
  | MPCall ccaps callee rest =>
      (* THE DELEGATION DISCIPLINE: the callee's declared set must
         sit within the caller's, and the callee's body is checked
         against ITS OWN header. *)
      andb (cap_subset_b ccaps caps)
        (andb (prog_caps_ok ccaps callee) (prog_caps_ok caps rest))
  end.

(** Reference bounds. *)
Fixpoint prog_ok (bound : nat) (p : mt_prog) : bool :=
  match p with
  | MPDone e => expr_ok bound e
  | MPStep s rest => andb (step_ok2 bound s) (prog_ok (S bound) rest)
  | MPDecide c t f =>
      andb (expr_ok bound c) (andb (prog_ok bound t) (prog_ok bound f))
  | MPCall _ callee rest =>
      andb (prog_ok 0 callee) (prog_ok (S bound) rest)
  end.

Lemma prog_ty_prog_ok :
  forall p tys0 T,
    prog_ty tys0 p = Some T ->
    prog_ok (List.length tys0) p = true.
Proof.
  induction p as [e | s rest IH | c t IHt f IHf | ccaps callee IHc rest IH];
    intros tys0 T H; simpl in *.
  - eapply expr_ty_expr_ok; eauto.
  - destruct (step_ty2 tys0 s) as [T' |] eqn:Hs; try discriminate.
    apply andb_true_intro. split.
    + eapply step_ty2_step_ok2; eauto.
    + assert (Hrec : prog_ok (List.length (tys0 ++ T' :: nil)) rest = true)
        by (eapply IH; exact H).
      rewrite app_length in Hrec. simpl in Hrec.
      replace (List.length tys0 + 1)
        with (S (List.length tys0)) in Hrec by lia.
      exact Hrec.
  - destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (prog_ty tys0 t) as [T1 |] eqn:Ht; try discriminate.
    destruct (prog_ty tys0 f) as [T2 |] eqn:Hf; try discriminate.
    destruct (ty_eq_dec T1 T2); try discriminate.
    apply andb_true_intro. split.
    + eapply expr_ty_expr_ok; eauto.
    + apply andb_true_intro. split; [eapply IHt | eapply IHf]; eauto.
  - destruct (prog_ty nil callee) as [Tc |] eqn:Hc; try discriminate.
    apply andb_true_intro. split.
    + change 0 with (List.length (@nil ty)). eapply IHc; eauto.
    + assert (Hrec : prog_ok (List.length (tys0 ++ Tc :: nil)) rest = true)
        by (eapply IH; exact H).
      rewrite app_length in Hrec. simpl in Hrec.
      replace (List.length tys0 + 1)
        with (S (List.length tys0)) in Hrec by lia.
      exact Hrec.
Qed.

(* ================================================================== *)
(** ** Elaboration *)
(* ================================================================== *)

Fixpoint elab_prog (depth : nat) (p : mt_prog) : tm :=
  match p with
  | MPDone e => elab_expr depth e
  | MPStep s rest => tlet (elab_step2 depth s) (elab_prog (S depth) rest)
  | MPDecide c t f =>
      tif (elab_expr depth c) (elab_prog depth t) (elab_prog depth f)
  | MPCall _ callee rest =>
      (* the callee elaborates at ITS OWN depth 0: a closed term *)
      tlet (elab_prog 0 callee) (elab_prog (S depth) rest)
  end.

Definition elab_pm (m : mt_prog_machine) : tm :=
  elab_prog 0 (mpm_prog m).

Fixpoint eprog (env : list tm) (d : nat) (p : mt_prog) : tm :=
  match p with
  | MPDone e => eexpr env d e
  | MPStep s rest => tlet (estep2 env d s) (eprog env (S d) rest)
  | MPDecide c t f =>
      tif (eexpr env d c) (eprog env d t) (eprog env d f)
  | MPCall _ callee rest =>
      tlet (elab_prog 0 callee) (eprog env (S d) rest)
  end.

Lemma eprog_nil : forall p d, eprog nil d p = elab_prog d p.
Proof.
  induction p as [e | s rest IH | c t IHt f IHf | ccaps callee IHc rest IH];
    intros d; simpl.
  - apply eexpr_nil.
  - rewrite estep2_nil. rewrite IH. reflexivity.
  - rewrite eexpr_nil. rewrite IHt. rewrite IHf. reflexivity.
  - rewrite IH. reflexivity.
Qed.

(* ================================================================== *)
(** ** Closed elaborations are shift- and subst-fixed *)
(* ================================================================== *)

Lemma shift_elab_expr_id :
  forall e d n c,
    expr_ok d e = true -> d <= c ->
    shift n c (elab_expr d e) = elab_expr d e.
Proof.
  intros e d n c Hok Hle.
  destruct e as [l | g]; simpl in *.
  - destruct l; reflexivity.
  - apply Nat.ltb_lt in Hok.
    destruct (Nat.leb c (d - S g)) eqn:E.
    + apply Nat.leb_le in E. lia.
    + reflexivity.
Qed.

Lemma subst_elab_expr_id :
  forall e d x s,
    expr_ok d e = true -> d <= x ->
    subst x s (elab_expr d e) = elab_expr d e.
Proof.
  intros e d x s Hok Hle.
  destruct e as [l | g]; simpl in *.
  - destruct l; reflexivity.
  - apply Nat.ltb_lt in Hok.
    destruct (Nat.eqb (d - S g) x) eqn:E1.
    + apply Nat.eqb_eq in E1. lia.
    + destruct (Nat.ltb x (d - S g)) eqn:E2.
      * apply Nat.ltb_lt in E2. lia.
      * reflexivity.
Qed.

Lemma shift_elab_step2_id :
  forall s0 d n c,
    step_ok2 d s0 = true -> d <= c ->
    shift n c (elab_step2 d s0) = elab_step2 d s0.
Proof.
  intros s0 d n c Hok Hle.
  destruct s0 as [e | k a tgt p | k a tgt g | cc t f]; simpl in *.
  - apply shift_elab_expr_id; assumption.
  - destruct p; reflexivity.
  - f_equal. apply (shift_elab_expr_id (MERef g)); assumption.
  - apply andb_prop in Hok. destruct Hok as [H1 Hok].
    apply andb_prop in Hok. destruct Hok as [H2 H3].
    rewrite (shift_elab_expr_id cc d n c H1 Hle).
    rewrite (shift_elab_expr_id t d n c H2 Hle).
    rewrite (shift_elab_expr_id f d n c H3 Hle).
    reflexivity.
Qed.

Lemma subst_elab_step2_id :
  forall s0 d x s,
    step_ok2 d s0 = true -> d <= x ->
    subst x s (elab_step2 d s0) = elab_step2 d s0.
Proof.
  intros s0 d x s Hok Hle.
  destruct s0 as [e | k a tgt p | k a tgt g | cc t f]; simpl in *.
  - apply subst_elab_expr_id; assumption.
  - destruct p; reflexivity.
  - f_equal. apply (subst_elab_expr_id (MERef g)); assumption.
  - apply andb_prop in Hok. destruct Hok as [H1 Hok].
    apply andb_prop in Hok. destruct Hok as [H2 H3].
    rewrite (subst_elab_expr_id cc d x s H1 Hle).
    rewrite (subst_elab_expr_id t d x s H2 Hle).
    rewrite (subst_elab_expr_id f d x s H3 Hle).
    reflexivity.
Qed.

Lemma shift_elab_prog_id :
  forall p d n c,
    prog_ok d p = true -> d <= c ->
    shift n c (elab_prog d p) = elab_prog d p.
Proof.
  induction p as [e | s rest IH | cc t IHt f IHf | ccaps callee IHc rest IH];
    intros d n c Hok Hle; simpl in *.
  - apply shift_elab_expr_id; assumption.
  - apply andb_prop in Hok. destruct Hok as [Hs Hrest].
    rewrite (shift_elab_step2_id s d n c Hs Hle).
    rewrite (IH (S d) n (S c) Hrest); [reflexivity | lia].
  - apply andb_prop in Hok. destruct Hok as [Hc Hok].
    apply andb_prop in Hok. destruct Hok as [Ht Hf].
    rewrite (shift_elab_expr_id cc d n c Hc Hle).
    rewrite (IHt d n c Ht Hle).
    rewrite (IHf d n c Hf Hle).
    reflexivity.
  - apply andb_prop in Hok. destruct Hok as [Hcallee Hrest].
    rewrite (IHc 0 n c Hcallee); [| lia].
    rewrite (IH (S d) n (S c) Hrest); [reflexivity | lia].
Qed.

Lemma subst_elab_prog_id :
  forall p d x s,
    prog_ok d p = true -> d <= x ->
    subst x s (elab_prog d p) = elab_prog d p.
Proof.
  induction p as [e | s0 rest IH | cc t IHt f IHf | ccaps callee IHc rest IH];
    intros d x s Hok Hle; simpl in *.
  - apply subst_elab_expr_id; assumption.
  - apply andb_prop in Hok. destruct Hok as [Hs Hrest].
    rewrite (subst_elab_step2_id s0 d x s Hs Hle).
    rewrite (IH (S d) (S x) (shift 1 0 s) Hrest); [reflexivity | lia].
  - apply andb_prop in Hok. destruct Hok as [Hc Hok].
    apply andb_prop in Hok. destruct Hok as [Ht Hf].
    rewrite (subst_elab_expr_id cc d x s Hc Hle).
    rewrite (IHt d x s Ht Hle).
    rewrite (IHf d x s Hf Hle).
    reflexivity.
  - apply andb_prop in Hok. destruct Hok as [Hcallee Hrest].
    rewrite (IHc 0 x s Hcallee); [| lia].
    rewrite (IH (S d) (S x) (shift 1 0 s) Hrest); [reflexivity | lia].
Qed.

(** A closed, shift-fixed term types in ANY context: the machine
    boundary, stated de Bruijn-ly. *)
Lemma closed_weaken :
  forall Gamma e T kap,
    has_type2 nil e T kap ->
    (forall n c, shift n c e = e) ->
    has_type2 Gamma e T kap.
Proof.
  induction Gamma as [| U G IH]; intros e T kap Htype Hsh.
  - exact Htype.
  - specialize (IH e T kap Htype Hsh).
    pose proof (shift_preserves_typing2 G e T kap U IH) as Hw.
    rewrite Hsh in Hw. exact Hw.
Qed.

(* ================================================================== *)
(** ** B1: the composed machine's authority is the CALLER's header *)
(* ================================================================== *)

Lemma elab_prog_typed :
  forall p outs T caps,
    prog_ty outs p = Some T ->
    prog_caps_ok caps p = true ->
    has_type2 (rev outs) (elab_prog (List.length outs) p) T caps.
Proof.
  induction p as [e | s rest IH | c t IHt f IHf | ccaps callee IHc rest IH];
    intros outs T caps Hty Hcaps; simpl in *.
  - eapply T2_Sub.
    + apply elab_expr_typed2. exact Hty.
    + apply cap_subset_empty.
  - destruct (step_ty2 outs s) as [T' |] eqn:Hstep; try discriminate.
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
  - destruct (expr_ty outs c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (prog_ty outs t) as [T1 |] eqn:Ht; try discriminate.
    destruct (prog_ty outs f) as [T2 |] eqn:Hf; try discriminate.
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
  - (* MPCall: the callee types at ITS header, weakens across the
       machine boundary, and subsumes into the caller's *)
    destruct (prog_ty nil callee) as [Tc |] eqn:Hcallee_ty; try discriminate.
    apply andb_prop in Hcaps. destruct Hcaps as [Hsub Hcaps].
    apply andb_prop in Hcaps. destruct Hcaps as [Hcallee_caps Hrest].
    eapply T2_Sub.
    + apply T2_Let with (T1 := Tc).
      * eapply T2_Sub.
        -- apply closed_weaken.
           ++ exact (IHc nil Tc ccaps Hcallee_ty Hcallee_caps).
           ++ intros n c.
              apply (shift_elab_prog_id callee 0 n c); [| lia].
              change 0 with (List.length (@nil ty)).
              eapply prog_ty_prog_ok; eauto.
        -- apply cap_subset_b_sound. exact Hsub.
      * replace (S (List.length outs))
          with (List.length (outs ++ (Tc :: nil)))
          by (rewrite app_length; simpl; lia).
        replace (Tc :: rev outs) with (rev (outs ++ (Tc :: nil)))
          by (rewrite rev_app_distr; reflexivity).
        apply IH; eassumption.
    + apply cap_subset_union_self.
Qed.

Theorem prog_elaboration_preserves_declared_authority :
  forall (m : mt_prog_machine) (T : ty),
    prog_ty nil (mpm_prog m) = Some T ->
    prog_caps_ok (mpm_caps m) (mpm_prog m) = true ->
    has_type2 nil (elab_pm m) T (mpm_caps m).
Proof.
  intros m T Hty Hcaps.
  exact (elab_prog_typed (mpm_prog m) nil T (mpm_caps m) Hty Hcaps).
Qed.

(** A class the CALLER does not declare occurs NOWHERE in the
    elaborated composition — not even inside the callee. A call
    cannot smuggle capabilities. Static delegation non-escalation. *)
Corollary call_cannot_smuggle :
  forall (m : mt_prog_machine) (T : ty) (k : cap_class),
    prog_ty nil (mpm_prog m) = Some T ->
    prog_caps_ok (mpm_caps m) (mpm_prog m) = true ->
    cap_mem k (mpm_caps m) = false ->
    contains_ask_k2 (elab_pm m) k = false.
Proof.
  intros m T k Hty Hcaps Hk.
  eapply static_capability_confinement2.
  - apply (prog_elaboration_preserves_declared_authority m T); assumption.
  - exact Hk.
Qed.

(* ================================================================== *)
(** ** Multi-step under a context *)
(* ================================================================== *)

Lemma multi_ctx2 :
  forall E, E <> EC2_Hole ->
  forall e ps l t e' ps' l' t',
    multi_step2 (mk_config e ps l t) (mk_config e' ps' l' t') ->
    multi_step2 (mk_config (plug2 E e) ps l t)
                (mk_config (plug2 E e') ps' l' t').
Proof.
  intros E HE e ps l t e' ps' l' t' Hm.
  remember (mk_config e ps l t) as c1.
  remember (mk_config e' ps' l' t') as c2.
  revert e ps l t Heqc1 e' ps' l' t' Heqc2.
  induction Hm; intros; subst.
  - inversion Heqc2; subst. apply MS2_Refl.
  - destruct c2 as [e2 ps2 l2 t2].
    eapply MS2_Step.
    + apply S2_Ctx; [exact HE |].
      exact H.
    + apply IHHm; reflexivity.
Qed.

(* ================================================================== *)
(** ** The run, computed — the callee at its boundary *)
(* ================================================================== *)

Fixpoint run_prog (ps : policy_set) (env : list tm)
  (ledger : list decision_record) (p : mt_prog)
  : tm * list decision_record * trace :=
  match p with
  | MPDone e => (eexpr env 0 e, ledger, nil)
  | MPStep s rest =>
      match run_step2 ps env ledger s with
      | (v, ledger', tr_s) =>
          match run_prog ps (env ++ v :: nil) ledger' rest with
          | (vf, ledgerf, tr_rest) =>
              (vf, ledgerf, tr_s ++ (LSilent :: nil) ++ tr_rest)
          end
      end
  | MPDecide c t f =>
      match eexpr env 0 c with
      | tbool true =>
          match run_prog ps env ledger t with
          | (v, l, tr) => (v, l, LSilent :: tr)
          end
      | tbool false =>
          match run_prog ps env ledger f with
          | (v, l, tr) => (v, l, LSilent :: tr)
          end
      | _ => (tint 0, ledger, nil)
      end
  | MPCall _ callee rest =>
      (* the callee runs from a FRESH environment; its receipts
         chain into the SAME ledger *)
      match run_prog ps nil ledger callee with
      | (vc, ledgerc, tr_c) =>
          match run_prog ps (env ++ vc :: nil) ledgerc rest with
          | (vf, ledgerf, tr_rest) =>
              (vf, ledgerf, tr_c ++ (LSilent :: nil) ++ tr_rest)
          end
      end
  end.

Lemma run_prog_good :
  forall p ps env tys0 ledger T v ledger' tr,
    Forall2 good env tys0 ->
    prog_ty tys0 p = Some T ->
    run_prog ps env ledger p = (v, ledger', tr) ->
    good v T.
Proof.
  induction p as [e | s rest IH | c t IHt f IHf | ccaps callee IHc rest IH];
    intros ps env tys0 ledger T v ledger' tr Hf Hty Hrun;
    simpl in Hty; simpl in Hrun.
  - inversion Hrun; subst. eapply eexpr_good; eauto.
  - destruct (step_ty2 tys0 s) as [T' |] eqn:Hs; try discriminate.
    destruct (run_step2 ps env ledger s) as [[v0 ledger0] tr0] eqn:Hrs.
    destruct (run_prog ps (env ++ v0 :: nil) ledger0 rest)
      as [[vf lf] trf] eqn:Hrf.
    inversion Hrun; subst.
    eapply IH with (tys0 := tys0 ++ T' :: nil); eauto.
    apply Forall2_app; [exact Hf |].
    constructor; [| constructor].
    eapply run_step2_good; eauto.
  - destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (prog_ty tys0 t) as [T1 |] eqn:Ht; try discriminate.
    destruct (prog_ty tys0 f) as [T2 |] eqn:Hff; try discriminate.
    destruct (ty_eq_dec T1 T2) as [Heq |]; try discriminate.
    inversion Hty; subst.
    destruct (eexpr_good env tys0 c TBool Hf Hc) as [Hcv Hct].
    destruct (value_typed_bool_shape _ _ (atomic_value _ Hcv) Hct)
      as [Hb | Hb]; rewrite Hb in Hrun.
    + destruct (run_prog ps env ledger t) as [[vt lt] trt] eqn:Hrt.
      inversion Hrun; subst. eapply IHt; eauto.
    + destruct (run_prog ps env ledger f) as [[vf lf] trf] eqn:Hrf.
      inversion Hrun; subst. eapply IHf; eauto.
  - destruct (prog_ty nil callee) as [Tc |] eqn:Hcallee; try discriminate.
    destruct (run_prog ps nil ledger callee) as [[vc lc] trc] eqn:Hrc.
    destruct (run_prog ps (env ++ vc :: nil) lc rest)
      as [[vf lf] trf] eqn:Hrf.
    inversion Hrun; subst.
    eapply IH with (tys0 := tys0 ++ Tc :: nil); eauto.
    apply Forall2_app; [exact Hf |].
    constructor; [| constructor].
    eapply IHc with (tys0 := @nil ty); eauto using Forall2.
Qed.

(* ================================================================== *)
(** ** The substitution lemma for programs *)
(* ================================================================== *)

Section SubstProg.

  Variable v : tm.
  Hypothesis Hv_shift : forall d c, shift d c v = v.
  Variable env : list tm.
  Hypothesis Henv_subst :
    Forall (fun w => forall x s, subst x s w = w) env.

  Lemma subst_eprog :
    forall p x,
      prog_ok (S (List.length env) + x) p = true ->
      subst x v (eprog env (S x) p) = eprog (env ++ v :: nil) x p.
  Proof.
    induction p as [e | s rest IH | c t IHt f IHf
                   | ccaps callee IHc rest IH];
      intros x Hok; simpl in Hok.
    - apply subst_eexpr; assumption.
    - apply andb_prop in Hok. destruct Hok as [Hs Hrest].
      change (eprog env (S x) (MPStep s rest))
        with (tlet (estep2 env (S x) s) (eprog env (S (S x)) rest)).
      change (eprog (env ++ v :: nil) x (MPStep s rest))
        with (tlet (estep2 (env ++ v :: nil) x s)
                   (eprog (env ++ v :: nil) (S x) rest)).
      cbn [subst].
      rewrite (subst_estep2 v env Henv_subst s x Hs).
      rewrite Hv_shift.
      assert (Hrest' : prog_ok (S (List.length env) + S x) rest = true).
      { replace (S (List.length env) + S x)
          with (S (S (List.length env) + x)) by lia.
        exact Hrest. }
      rewrite (IH (S x) Hrest').
      reflexivity.
    - apply andb_prop in Hok. destruct Hok as [Hc Hok].
      apply andb_prop in Hok. destruct Hok as [Ht Hf].
      change (eprog env (S x) (MPDecide c t f))
        with (tif (eexpr env (S x) c)
                  (eprog env (S x) t) (eprog env (S x) f)).
      change (eprog (env ++ v :: nil) x (MPDecide c t f))
        with (tif (eexpr (env ++ v :: nil) x c)
                  (eprog (env ++ v :: nil) x t)
                  (eprog (env ++ v :: nil) x f)).
      cbn [subst].
      rewrite (subst_eexpr v env Henv_subst c x Hc).
      rewrite (IHt x Ht).
      rewrite (IHf x Hf).
      reflexivity.
    - (* MPCall: the callee is CLOSED — substitution passes it by *)
      apply andb_prop in Hok. destruct Hok as [Hcallee Hrest].
      change (eprog env (S x) (MPCall ccaps callee rest))
        with (tlet (elab_prog 0 callee) (eprog env (S (S x)) rest)).
      change (eprog (env ++ v :: nil) x (MPCall ccaps callee rest))
        with (tlet (elab_prog 0 callee)
                   (eprog (env ++ v :: nil) (S x) rest)).
      cbn [subst].
      rewrite (subst_elab_prog_id callee 0 x v Hcallee); [| lia].
      rewrite Hv_shift.
      assert (Hrest' : prog_ok (S (List.length env) + S x) rest = true).
      { replace (S (List.length env) + S x)
          with (S (S (List.length env) + x)) by lia.
        exact Hrest. }
      rewrite (IH (S x) Hrest').
      reflexivity.
  Qed.

End SubstProg.

(* ================================================================== *)
(** ** B2: the composed run is the actual run *)
(* ================================================================== *)

Lemma run_prog_runs :
  forall p env tys0 T ps ledger tr,
    Forall2 good env tys0 ->
    prog_ty tys0 p = Some T ->
    List.length env = List.length tys0 ->
    forall v ledger' tr',
      run_prog ps env ledger p = (v, ledger', tr') ->
      multi_step2 (mk_config (eprog env 0 p) ps ledger tr)
                  (mk_config v ps ledger' (tr ++ tr'))
      /\ value v.
Proof.
  induction p as [e | s rest IH | c t IHt f IHf | ccaps callee IHc rest IH];
    intros env tys0 T ps ledger tr Hf Hty Hlen v ledger' tr' Hrun;
    simpl in Hty; simpl in Hrun.
  - (* MPDone *)
    inversion Hrun; subst.
    rewrite app_nil_r.
    destruct (eexpr_good env tys0 e T Hf Hty) as [Ha _].
    split; [simpl; apply MS2_Refl | apply atomic_value; exact Ha].
  - (* MPStep: as MTFlowV2's step case *)
    destruct (step_ty2 tys0 s) as [T' |] eqn:HstepT; try discriminate.
    destruct (run_step2 ps env ledger s) as [[v0 ledger0] tr0] eqn:Hrs.
    destruct (run_prog ps (env ++ v0 :: nil) ledger0 rest)
      as [[vf ledgerf] tr_rest] eqn:Hrf.
    inversion Hrun; subst v ledger' tr'.
    assert (Hgood0 : good v0 T') by (eapply run_step2_good; eauto).
    simpl eprog.
    set (body := eprog env 1 rest).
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
        apply S2_Ctx; [discriminate | exact Hstep]. }
    assert (Hok' : prog_ok (S (List.length env) + 0) rest = true).
    { replace (S (List.length env) + 0)
        with (S (List.length env)) by lia.
      rewrite Hlen.
      replace (S (List.length tys0))
        with (List.length (tys0 ++ T' :: nil))
        by (rewrite app_length; simpl; lia).
      eapply prog_ty_prog_ok; eauto. }
    assert (Hsubst :
        subst_top v0 body = eprog (env ++ v0 :: nil) 0 rest).
    { unfold subst_top, body.
      exact (subst_eprog v0
               (good_shift_id v0 T' Hgood0)
               env
               (env_good_subst_inv env tys0 Hf)
               rest 0 Hok'). }
    assert (Hphase2 :
        step2 (mk_config (tlet v0 body) ps ledger0 (tr ++ tr0))
              (mk_config (eprog (env ++ v0 :: nil) 0 rest)
                         ps ledger0
                         ((tr ++ tr0) ++ (LSilent :: nil)))).
    { rewrite <- Hsubst. apply S2_Let. eapply good_value; exact Hgood0. }
    assert (Hphase3 :
        multi_step2
          (mk_config (eprog (env ++ v0 :: nil) 0 rest)
                     ps ledger0 ((tr ++ tr0) ++ (LSilent :: nil)))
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
  - (* MPDecide: as MTFlowV2's decide case *)
    destruct (expr_ty tys0 c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (prog_ty tys0 t) as [T1 |] eqn:Ht; try discriminate.
    destruct (prog_ty tys0 f) as [T2 |] eqn:Hff; try discriminate.
    destruct (ty_eq_dec T1 T2) as [Heq |]; try discriminate.
    inversion Hty; subst.
    destruct (eexpr_good env tys0 c TBool Hf Hc) as [Hcv Hct].
    destruct (value_typed_bool_shape _ _ (atomic_value _ Hcv) Hct)
      as [Hb | Hb]; rewrite Hb in Hrun.
    + destruct (run_prog ps env ledger t) as [[vt lt] trt] eqn:Hrt.
      inversion Hrun; subst v ledger' tr'.
      destruct (IHt env tys0 T ps ledger (tr ++ (LSilent :: nil))
                  Hf Ht Hlen vt lt trt Hrt) as [Hms Hval].
      split; [| exact Hval].
      simpl eprog. rewrite Hb.
      eapply MS2_Step.
      * apply S2_IfTrue.
      * replace (tr ++ LSilent :: trt)
          with ((tr ++ (LSilent :: nil)) ++ trt)
          by (rewrite <- app_assoc; reflexivity).
        exact Hms.
    + destruct (run_prog ps env ledger f) as [[vf lf] trf] eqn:Hrff2.
      inversion Hrun; subst v ledger' tr'.
      destruct (IHf env tys0 T ps ledger (tr ++ (LSilent :: nil))
                  Hf Hff Hlen vf lf trf Hrff2) as [Hms Hval].
      split; [| exact Hval].
      simpl eprog. rewrite Hb.
      eapply MS2_Step.
      * apply S2_IfFalse.
      * replace (tr ++ LSilent :: trf)
          with ((tr ++ (LSilent :: nil)) ++ trf)
          by (rewrite <- app_assoc; reflexivity).
        exact Hms.
  - (* MPCall: the callee runs at its boundary, then the rest *)
    destruct (prog_ty nil callee) as [Tc |] eqn:Hcallee_ty; try discriminate.
    destruct (run_prog ps nil ledger callee) as [[vc ledgerc] tr_c] eqn:Hrc.
    destruct (run_prog ps (env ++ vc :: nil) ledgerc rest)
      as [[vf ledgerf] tr_rest] eqn:Hrf.
    inversion Hrun; subst v ledger' tr'.
    assert (Hgoodc : good vc Tc).
    { eapply run_prog_good with (tys0 := @nil ty); eauto using Forall2. }
    simpl eprog.
    set (body := eprog env 1 rest).
    (* Phase A: the callee runs to its value, under the let context *)
    assert (HphaseA :
        multi_step2
          (mk_config (tlet (elab_prog 0 callee) body) ps ledger tr)
          (mk_config (tlet vc body) ps ledgerc (tr ++ tr_c))).
    { change (tlet (elab_prog 0 callee) body)
        with (plug2 (EC2_LetBind EC2_Hole body) (elab_prog 0 callee)).
      change (tlet vc body)
        with (plug2 (EC2_LetBind EC2_Hole body) vc).
      apply multi_ctx2; [discriminate |].
      rewrite <- (eprog_nil callee 0).
      destruct (IHc nil nil Tc ps ledger tr
                  (Forall2_nil _) Hcallee_ty eq_refl
                  vc ledgerc tr_c Hrc) as [Hms _].
      exact Hms. }
    (* Phase B: bind the callee's result *)
    assert (Hok' : prog_ok (S (List.length env) + 0) rest = true).
    { replace (S (List.length env) + 0)
        with (S (List.length env)) by lia.
      rewrite Hlen.
      replace (S (List.length tys0))
        with (List.length (tys0 ++ Tc :: nil))
        by (rewrite app_length; simpl; lia).
      eapply prog_ty_prog_ok; eauto. }
    assert (Hsubst :
        subst_top vc body = eprog (env ++ vc :: nil) 0 rest).
    { unfold subst_top, body.
      exact (subst_eprog vc
               (good_shift_id vc Tc Hgoodc)
               env
               (env_good_subst_inv env tys0 Hf)
               rest 0 Hok'). }
    assert (HphaseB :
        step2 (mk_config (tlet vc body) ps ledgerc (tr ++ tr_c))
              (mk_config (eprog (env ++ vc :: nil) 0 rest)
                         ps ledgerc
                         ((tr ++ tr_c) ++ (LSilent :: nil)))).
    { rewrite <- Hsubst. apply S2_Let. eapply good_value; exact Hgoodc. }
    (* Phase C: the rest *)
    assert (HphaseC :
        multi_step2
          (mk_config (eprog (env ++ vc :: nil) 0 rest)
                     ps ledgerc ((tr ++ tr_c) ++ (LSilent :: nil)))
          (mk_config vf ps ledgerf
                     (((tr ++ tr_c) ++ (LSilent :: nil)) ++ tr_rest))
        /\ value vf).
    { eapply IH with (tys0 := tys0 ++ Tc :: nil); eauto.
      - apply Forall2_app; [exact Hf |].
        constructor; [exact Hgoodc | constructor].
      - repeat rewrite app_length. simpl. lia. }
    destruct HphaseC as [HphaseC Hvf].
    split; [| exact Hvf].
    eapply multi_trans2; [exact HphaseA |].
    eapply MS2_Step; [exact HphaseB |].
    replace (((tr ++ tr_c) ++ (LSilent :: nil)) ++ tr_rest)
      with (tr ++ tr_c ++ LSilent :: tr_rest) in HphaseC
      by (repeat rewrite <- app_assoc; reflexivity).
    exact HphaseC.
Qed.

Theorem prog_machine_runs :
  forall (m : mt_prog_machine) (T : ty) (ps : policy_set) v ledger tr,
    prog_ty nil (mpm_prog m) = Some T ->
    run_prog ps nil nil (mpm_prog m) = (v, ledger, tr) ->
    multi_step2 (mk_config (elab_pm m) ps nil nil)
                (mk_config v ps ledger tr)
    /\ value v.
Proof.
  intros m T ps v ledger tr Hty Hrun.
  unfold elab_pm.
  rewrite <- (eprog_nil (mpm_prog m) 0).
  destruct (run_prog_runs (mpm_prog m) nil nil T ps nil nil
              (Forall2_nil _) Hty eq_refl v ledger tr Hrun)
    as [Hms Hval].
  simpl in Hms.
  split; [exact Hms | exact Hval].
Qed.

(* ================================================================== *)
(** ** THE RUNG'S THEOREM: the callee segment is ceiling-confined *)
(* ================================================================== *)

(** Every governance decision the CALLEE's segment of the composed
    run contains is at a class within the callee's DECLARED set. *)
Theorem callee_segment_confined :
  forall callee ccaps Tc ps ledger vc ledgerc tr_c,
    prog_ty nil callee = Some Tc ->
    prog_caps_ok ccaps callee = true ->
    run_prog ps nil ledger callee = (vc, ledgerc, tr_c) ->
    forall k d r,
      In (LGov k d r) tr_c ->
      cap_mem k ccaps = true.
Proof.
  intros callee ccaps Tc ps ledger vc ledgerc tr_c Hty Hcaps Hrun
    k d r Hin.
  pose proof (elab_prog_typed callee nil Tc ccaps Hty Hcaps) as Htyped.
  simpl in Htyped.
  eapply capability_confinement2 with (tr := @nil label).
  - exact Htyped.
  - rewrite <- (eprog_nil callee 0).
    destruct (run_prog_runs callee nil nil Tc ps ledger nil
                (Forall2_nil _) Hty eq_refl vc ledgerc tr_c Hrun)
      as [Hms _].
    simpl in Hms. exact Hms.
  - exact Hin.
  - simpl. intro Habs. exact Habs.
Qed.

(** ...and therefore within the CALLER's envelope: the runtime's
    effective-capability ceiling, at trace granularity. Delegation
    cannot escalate. *)
Corollary delegation_cannot_escalate :
  forall callee ccaps caller_caps Tc ps ledger vc ledgerc tr_c,
    prog_ty nil callee = Some Tc ->
    prog_caps_ok ccaps callee = true ->
    cap_subset_b ccaps caller_caps = true ->
    run_prog ps nil ledger callee = (vc, ledgerc, tr_c) ->
    forall k d r,
      In (LGov k d r) tr_c ->
      cap_mem k ccaps = true /\ cap_mem k caller_caps = true.
Proof.
  intros callee ccaps caller_caps Tc ps ledger vc ledgerc tr_c
    Hty Hcaps Hsub Hrun k d r Hin.
  assert (Hk : cap_mem k ccaps = true)
    by (eapply callee_segment_confined; eauto).
  split; [exact Hk |].
  apply (cap_subset_b_sound ccaps caller_caps Hsub). exact Hk.
Qed.

(* ================================================================== *)
(** ** B3 by instantiation *)
(* ================================================================== *)

Section ProgMachineRuns.

  Variable m : mt_prog_machine.
  Variable T : ty.

  Hypothesis Hty   : prog_ty nil (mpm_prog m) = Some T.
  Hypothesis Hcaps : prog_caps_ok (mpm_caps m) (mpm_prog m) = true.

  Theorem prog_machine_run_confined :
    forall ps c',
      multi_step2 (mk_config (elab_pm m) ps nil nil) c' ->
      forall k d r,
        In (LGov k d r) (cfg_trace c') ->
        cap_mem k (mpm_caps m) = true.
  Proof.
    intros ps c' Hrun k d r Hin.
    eapply capability_confinement2.
    - apply (prog_elaboration_preserves_declared_authority m T);
        assumption.
    - exact Hrun.
    - exact Hin.
    - simpl. intro Habs. exact Habs.
  Qed.

  Theorem prog_machine_effects_authorized :
    forall ps c',
      multi_step2 (mk_config (elab_pm m) ps nil nil) c' ->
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

End ProgMachineRuns.

(* ================================================================== *)
(** ** Witnesses *)
(* ================================================================== *)

(** A {network} sub-machine... *)
Definition sub_machine : mt_prog :=
  MPStep (MS2Action CapNetwork "http.get" "https://inner" (MLStr ""))
    (MPDone (MERef 0)).

(** ...called by a {network, email} caller that then emails. *)
Definition caller_prog : mt_prog :=
  MPCall (cap_singleton CapNetwork) sub_machine
    (MPStep (MS2Action CapEmail "send" "ops@example.com" (MLStr ""))
       (MPDone (MERef 1))).

Definition caller_machine : mt_prog_machine :=
  mk_mt_prog_machine (CapNetwork :: CapEmail :: nil) caller_prog.

Example caller_machine_checks :
  prog_ty nil caller_prog = Some (TResponse CapEmail)
  /\ prog_caps_ok (CapNetwork :: CapEmail :: nil) caller_prog = true.
Proof. split; reflexivity. Qed.

(** An overreaching callee — declares file access the caller lacks —
    is REJECTED by the checker: no silent narrowing, no smuggling. *)
Example overreaching_callee_rejected :
  prog_caps_ok (CapNetwork :: CapEmail :: nil)
    (MPCall (cap_singleton CapFile) sub_machine (MPDone (MERef 0)))
  = false.
Proof. reflexivity. Qed.

(** The composed run, computed end to end under the allow-all
    policy: the callee's receipt chains FIRST, into the same
    ledger, then the caller's — machine boundary in the values,
    one ledger in the record. *)
Example composed_run_computed :
  let i_inner := mk_intent CapNetwork "http.get" "https://inner" (tstr "") in
  let i_outer := mk_intent CapEmail "send" "ops@example.com" (tstr "") in
  exists r1 r2,
    run_prog (allow_all :: nil) nil nil caller_prog
    = (realize i_outer,
       r2 :: r1 :: nil,
       LGov CapNetwork GovAllow r1
         :: LEff CapNetwork (realize i_inner)
         :: LSilent
         :: LSilent
         :: LGov CapEmail GovAllow r2
         :: LEff CapEmail (realize i_outer)
         :: LSilent :: nil).
Proof.
  do 2 eexists. reflexivity.
Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                                    | What It Says                                       |
    |-------------------------------------------|----------------------------------------------------|
    | mt_prog / MPCall / prog_ty / prog_caps_ok | Machine calls; the delegation discipline           |
    | shift/subst_elab_prog_id / closed_weaken  | The machine boundary, de Bruijn-ly                 |
    | prog_elaboration_preserves_declared_authority | B1: composition types at the CALLER's header   |
    | call_cannot_smuggle                       | Undeclared-by-caller: nowhere, callee included     |
    | run_prog / prog_machine_runs              | B2: composed run computed; one ledger, two boundaries |
    | callee_segment_confined                   | THE RUNG: callee decisions within its declared set |
    | delegation_cannot_escalate                | ...and within the caller's envelope (the ceiling)  |
    | prog_machine_run_confined / _authorized   | B3 for compositions                                |
    | witnesses                                 | Checked, computed; overreaching callee REJECTED    |

    Rung 4 complete. Remaining rung: expressions as a disclosed
    pure oracle. *)
