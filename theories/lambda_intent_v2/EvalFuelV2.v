(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * EvalFuelV2: General Recursion — Non-Termination Cannot Evade Governance (Rung 2b)

    The general-recursion rung of the MT_core growth ladder
    (program doc §6). The calculus has carried `tfix` all along —
    Turing-complete under governance — but every run theorem so far
    computed TOTAL runs. General recursion makes the runner
    partial, and the honest statements are Rice-shaped:

    - [eval_fuel]: a deterministic FUEL-BASED evaluator for the
      full v2 calculus (one function, all constructs, the standard
      call-by-value strategy including the v2 parameter position).
      Running out of fuel returns the partial state; it never
      guesses.
    - [eval_fuel_sound]: every fuel run — terminated or not — is a
      genuine multi-step of the v2 semantics. Hence:
    - [terminating_runs_correspond] (B2, Rice-shaped): every
      TERMINATING run corresponds — the fuel evaluator's completed
      results are exactly what the calculus prescribes.
    - THE RUNG'S THEOREMS:
      [nontermination_cannot_evade_mediation] — for ANY fuel bound,
      the partial trace already satisfies the mediation law: every
      effect it contains has its Allow receipt. And
      [nontermination_cannot_evade_confinement] — every governance
      decision in any partial trace is at a class in the term's
      typing capability set. A machine that runs FOREVER never gets
      an unreceipted or out-of-envelope moment: governance is
      enforced per crossing, not per completion.
    - The witness, computed: [looping_ask] — `fix f. let _ = ask in
      f` — a well-typed machine that provably cycles forever, one
      governed network ask per cycle: [loop_cycle] (each 3-fuel
      cycle returns EXACTLY to the loop with one fresh receipt) and
      [loop_runs_forever_governed] (after n cycles: the term is
      back, and the trace holds EXACTLY n effects — every one
      Allow-receipted by the general theorem). Unbounded execution,
      unbounded receipts, zero ungoverned moments.

    This also discharges the ladder's iteration endpoint: bounded
    repetition (MTIterV2) covered "n times"; `tfix` covers "as long
    as it takes", with the guarantee degrading exactly as honesty
    requires — from "the run corresponds" to "every prefix of the
    run corresponds and is governed".

    Axiom note: the evaluator meets the realize oracle's opacity
    exactly once — deciding that an oracle response is a value —
    and resolves it by the DISCLOSED axiom realize_is_value, via
    the proved reflection [value_value_b]. No new axioms.

    Reference: program doc §6, rung 2b;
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
(** ** Boolean value test, reflected *)
(* ================================================================== *)

Fixpoint value_b (t : tm) : bool :=
  match t with
  | tint _ => true
  | tbool _ => true
  | tstr _ => true
  | tabs _ _ => true
  | tnil => true
  | tdenied => true
  | tsuspended => true
  | tpair a b => andb (value_b a) (value_b b)
  | tcons a b => andb (value_b a) (value_b b)
  | _ => false
  end.

Lemma value_b_value : forall t, value_b t = true -> value t.
Proof.
  induction t; simpl; intros H; try discriminate; try constructor.
  - apply andb_prop in H. destruct H. apply IHt1; assumption.
  - apply andb_prop in H. destruct H. apply IHt2; assumption.
  - apply andb_prop in H. destruct H. apply IHt1; assumption.
  - apply andb_prop in H. destruct H. apply IHt2; assumption.
Qed.

Lemma value_value_b : forall t, value t -> value_b t = true.
Proof.
  intros t H. induction H; simpl; try reflexivity;
    rewrite IHvalue1; rewrite IHvalue2; reflexivity.
Qed.

(* ================================================================== *)
(** ** One deterministic step *)
(* ================================================================== *)

Definition bind_step (f : tm -> tm)
  (r : option (tm * list decision_record * list label))
  : option (tm * list decision_record * list label) :=
  match r with
  | Some (e', l', labs) => Some (f e', l', labs)
  | None => None
  end.

Fixpoint step_eval (ps : policy_set) (ledger : list decision_record)
  (e : tm) : option (tm * list decision_record * list label) :=
  match e with
  | tapp e1 e2 =>
      if value_b e1 then
        if value_b e2 then
          match e1 with
          | tabs T body => Some (subst_top e2 body, ledger, LSilent :: nil)
          | _ => None
          end
        else bind_step (fun e2' => tapp e1 e2') (step_eval ps ledger e2)
      else bind_step (fun e1' => tapp e1' e2) (step_eval ps ledger e1)
  | tlet e1 e2 =>
      if value_b e1 then Some (subst_top e1 e2, ledger, LSilent :: nil)
      else bind_step (fun e1' => tlet e1' e2) (step_eval ps ledger e1)
  | tif e1 e2 e3 =>
      if value_b e1 then
        match e1 with
        | tbool true => Some (e2, ledger, LSilent :: nil)
        | tbool false => Some (e3, ledger, LSilent :: nil)
        | _ => None
        end
      else bind_step (fun e1' => tif e1' e2 e3) (step_eval ps ledger e1)
  | tfix T body =>
      Some (subst_top (tfix T body) body, ledger, LSilent :: nil)
  | tfst e0 =>
      if value_b e0 then
        match e0 with
        | tpair v1 v2 => Some (v1, ledger, LSilent :: nil)
        | _ => None
        end
      else bind_step (fun e0' => tfst e0') (step_eval ps ledger e0)
  | tsnd e0 =>
      if value_b e0 then
        match e0 with
        | tpair v1 v2 => Some (v2, ledger, LSilent :: nil)
        | _ => None
        end
      else bind_step (fun e0' => tsnd e0') (step_eval ps ledger e0)
  | tpair e1 e2 =>
      if value_b e1 then
        if value_b e2 then None
        else bind_step (fun e2' => tpair e1 e2') (step_eval ps ledger e2)
      else bind_step (fun e1' => tpair e1' e2) (step_eval ps ledger e1)
  | tcons e1 e2 =>
      if value_b e1 then
        if value_b e2 then None
        else bind_step (fun e2' => tcons e1 e2') (step_eval ps ledger e2)
      else bind_step (fun e1' => tcons e1' e2) (step_eval ps ledger e1)
  | task k a tgt p =>
      if value_b p then
        let i := mk_intent k a tgt p in
        let h := ledger_hash ledger in
        match gov_interpret ps i h with
        | (GovAllow, r) =>
            Some (realize i, r :: ledger,
                  LGov k GovAllow r :: LEff k (realize i) :: nil)
        | (GovDeny, r) =>
            Some (tdenied, r :: ledger, LGov k GovDeny r :: nil)
        | (GovEscalate, r) =>
            Some (tsuspended, r :: ledger, LGov k GovEscalate r :: nil)
        end
      else bind_step (fun p' => task k a tgt p') (step_eval ps ledger p)
  | _ => None
  end.

Lemma step_eval_value :
  forall ps ledger t, value_b t = true -> step_eval ps ledger t = None.
Proof.
  intros ps ledger t H.
  destruct t; simpl in *; try reflexivity; try discriminate;
    apply andb_prop in H; destruct H as [H1 H2];
    rewrite H1; rewrite H2; reflexivity.
Qed.

(* ================================================================== *)
(** ** Soundness: every evaluator step is a semantics step *)
(* ================================================================== *)

Lemma step_eval_sound :
  forall e ps ledger tr e' ledger' labs,
    step_eval ps ledger e = Some (e', ledger', labs) ->
    step2 (mk_config e ps ledger tr)
          (mk_config e' ps ledger' (tr ++ labs)).
Proof.
  induction e; intros ps ledger tr e' ledger' labs H; simpl in H;
    try discriminate.
  - (* tpair *)
    destruct (value_b e1) eqn:V1.
    + destruct (value_b e2) eqn:V2; [discriminate |].
      destruct (step_eval ps ledger e2) as [[[e2' l2] labs2] |] eqn:H2;
        simpl in H; [injection H as <- <- <- | discriminate].
      change (tpair e1 e2)
        with (plug2 (EC2_PairR e1 EC2_Hole) e2).
      change (tpair e1 e2')
        with (plug2 (EC2_PairR e1 EC2_Hole) e2').
      apply S2_Ctx; [discriminate | apply IHe2; exact H2].
    + destruct (step_eval ps ledger e1) as [[[e1' l1] labs1] |] eqn:H1;
        simpl in H; [injection H as <- <- <- | discriminate].
      change (tpair e1 e2)
        with (plug2 (EC2_PairL EC2_Hole e2) e1).
      change (tpair e1' e2)
        with (plug2 (EC2_PairL EC2_Hole e2) e1').
      apply S2_Ctx; [discriminate | apply IHe1; exact H1].
  - (* tcons *)
    destruct (value_b e1) eqn:V1.
    + destruct (value_b e2) eqn:V2; [discriminate |].
      destruct (step_eval ps ledger e2) as [[[e2' l2] labs2] |] eqn:H2;
        simpl in H; [injection H as <- <- <- | discriminate].
      change (tcons e1 e2)
        with (plug2 (EC2_ConsR e1 EC2_Hole) e2).
      change (tcons e1 e2')
        with (plug2 (EC2_ConsR e1 EC2_Hole) e2').
      apply S2_Ctx; [discriminate | apply IHe2; exact H2].
    + destruct (step_eval ps ledger e1) as [[[e1' l1] labs1] |] eqn:H1;
        simpl in H; [injection H as <- <- <- | discriminate].
      change (tcons e1 e2)
        with (plug2 (EC2_ConsL EC2_Hole e2) e1).
      change (tcons e1' e2)
        with (plug2 (EC2_ConsL EC2_Hole e2) e1').
      apply S2_Ctx; [discriminate | apply IHe1; exact H1].
  - (* tapp *)
    destruct (value_b e1) eqn:V1.
    + destruct (value_b e2) eqn:V2.
      * destruct e1; try discriminate.
        injection H as <- <- <-.
        apply S2_App. apply value_b_value. exact V2.
      * destruct (step_eval ps ledger e2) as [[[e2' l2] labs2] |] eqn:H2;
          simpl in H; [injection H as <- <- <- | discriminate].
        change (tapp e1 e2)
          with (plug2 (EC2_AppR e1 EC2_Hole) e2).
        change (tapp e1 e2')
          with (plug2 (EC2_AppR e1 EC2_Hole) e2').
        apply S2_Ctx; [discriminate | apply IHe2; exact H2].
    + destruct (step_eval ps ledger e1) as [[[e1' l1] labs1] |] eqn:H1;
        simpl in H; [injection H as <- <- <- | discriminate].
      change (tapp e1 e2)
        with (plug2 (EC2_AppL EC2_Hole e2) e1).
      change (tapp e1' e2)
        with (plug2 (EC2_AppL EC2_Hole e2) e1').
      apply S2_Ctx; [discriminate | apply IHe1; exact H1].
  - (* tlet *)
    destruct (value_b e1) eqn:V1.
    + injection H as <- <- <-.
      apply S2_Let. apply value_b_value. exact V1.
    + destruct (step_eval ps ledger e1) as [[[e1' l1] labs1] |] eqn:H1;
        simpl in H; [injection H as <- <- <- | discriminate].
      change (tlet e1 e2)
        with (plug2 (EC2_LetBind EC2_Hole e2) e1).
      change (tlet e1' e2)
        with (plug2 (EC2_LetBind EC2_Hole e2) e1').
      apply S2_Ctx; [discriminate | apply IHe1; exact H1].
  - (* tif *)
    destruct (value_b e1) eqn:V1.
    + destruct e1; try discriminate.
      destruct b; injection H as <- <- <-.
      * apply S2_IfTrue.
      * apply S2_IfFalse.
    + destruct (step_eval ps ledger e1) as [[[e1' l1] labs1] |] eqn:H1;
        simpl in H; [injection H as <- <- <- | discriminate].
      change (tif e1 e2 e3)
        with (plug2 (EC2_IfCond EC2_Hole e2 e3) e1).
      change (tif e1' e2 e3)
        with (plug2 (EC2_IfCond EC2_Hole e2 e3) e1').
      apply S2_Ctx; [discriminate | apply IHe1; exact H1].
  - (* tfst *)
    destruct (value_b e) eqn:V0.
    + destruct e; try discriminate.
      injection H as <- <- <-.
      simpl in V0. apply andb_prop in V0. destruct V0 as [Va Vb].
      apply S2_Fst; apply value_b_value; assumption.
    + destruct (step_eval ps ledger e) as [[[e0' l0] labs0] |] eqn:H0;
        simpl in H; [injection H as <- <- <- | discriminate].
      change (tfst e) with (plug2 (EC2_Fst EC2_Hole) e).
      change (tfst e0') with (plug2 (EC2_Fst EC2_Hole) e0').
      apply S2_Ctx; [discriminate | apply IHe; exact H0].
  - (* tsnd *)
    destruct (value_b e) eqn:V0.
    + destruct e; try discriminate.
      injection H as <- <- <-.
      simpl in V0. apply andb_prop in V0. destruct V0 as [Va Vb].
      apply S2_Snd; apply value_b_value; assumption.
    + destruct (step_eval ps ledger e) as [[[e0' l0] labs0] |] eqn:H0;
        simpl in H; [injection H as <- <- <- | discriminate].
      change (tsnd e) with (plug2 (EC2_Snd EC2_Hole) e).
      change (tsnd e0') with (plug2 (EC2_Snd EC2_Hole) e0').
      apply S2_Ctx; [discriminate | apply IHe; exact H0].
  - (* tfix *)
    injection H as <- <- <-.
    apply S2_Fix.
  - (* task *)
    destruct (value_b e) eqn:Vp.
    + destruct (eval_policy_set ps (mk_intent c s s0 e)) eqn:Hd;
        cbn in H; injection H as <- <- <-.
      * eapply S2_Allow.
        -- unfold gov_interpret. rewrite Hd. reflexivity.
        -- reflexivity.
        -- apply value_b_value. exact Vp.
      * eapply S2_Deny.
        -- unfold gov_interpret. rewrite Hd. reflexivity.
        -- apply value_b_value. exact Vp.
      * eapply S2_Escalate.
        -- unfold gov_interpret. rewrite Hd. reflexivity.
        -- apply value_b_value. exact Vp.
    + destruct (step_eval ps ledger e) as [[[p' l0] labs0] |] eqn:H0;
        simpl in H; [injection H as <- <- <- | discriminate].
      change (task c s s0 e)
        with (plug2 (EC2_AskParam c s s0 EC2_Hole) e).
      change (task c s s0 p')
        with (plug2 (EC2_AskParam c s s0 EC2_Hole) p').
      apply S2_Ctx; [discriminate | apply IHe; exact H0].
Qed.

(* ================================================================== *)
(** ** The fuel evaluator *)
(* ================================================================== *)

Fixpoint eval_fuel (n : nat) (ps : policy_set)
  (ledger : list decision_record) (tr : trace) (e : tm)
  : tm * list decision_record * trace :=
  match n with
  | 0 => (e, ledger, tr)
  | S n' =>
      match step_eval ps ledger e with
      | None => (e, ledger, tr)
      | Some (e', ledger', labs) =>
          eval_fuel n' ps ledger' (tr ++ labs) e'
      end
  end.

Theorem eval_fuel_sound :
  forall n e ps ledger tr e' ledger' tr',
    eval_fuel n ps ledger tr e = (e', ledger', tr') ->
    multi_step2 (mk_config e ps ledger tr)
                (mk_config e' ps ledger' tr').
Proof.
  induction n as [| n IH]; intros e ps ledger tr e' ledger' tr' Heq;
    simpl in Heq.
  - injection Heq as <- <- <-. apply MS2_Refl.
  - destruct (step_eval ps ledger e) as [[[e1 l1] labs] |] eqn:Hs.
    + eapply MS2_Step.
      * eapply step_eval_sound. exact Hs.
      * apply IH. exact Heq.
    + injection Heq as <- <- <-. apply MS2_Refl.
Qed.

(** Values are fixed points of the evaluator: reaching one is
    terminal, and extra fuel changes nothing. *)
Lemma eval_fuel_value_stable :
  forall n ps ledger tr v,
    value_b v = true ->
    eval_fuel n ps ledger tr v = (v, ledger, tr).
Proof.
  induction n as [| n IH]; intros ps ledger tr v Hv; simpl.
  - reflexivity.
  - rewrite (step_eval_value ps ledger v Hv). reflexivity.
Qed.

(** Fuel composes: a long run is the continuation of a short one. *)
Lemma eval_fuel_add :
  forall a b ps ledger tr e,
    eval_fuel (a + b) ps ledger tr e
    = match eval_fuel a ps ledger tr e with
      | (e', l', t') => eval_fuel b ps l' t' e'
      end.
Proof.
  induction a as [| a IH]; intros b ps ledger tr e; simpl.
  - reflexivity.
  - destruct (step_eval ps ledger e) as [[[e1 l1] labs] |] eqn:Hs.
    + apply IH.
    + destruct b; simpl; try rewrite Hs; reflexivity.
Qed.

(* ================================================================== *)
(** ** B2, Rice-shaped: every terminating run corresponds *)
(* ================================================================== *)

Theorem terminating_runs_correspond :
  forall n e ps v ledger tr,
    eval_fuel n ps nil nil e = (v, ledger, tr) ->
    value_b v = true ->
    multi_step2 (mk_config e ps nil nil) (mk_config v ps ledger tr)
    /\ value v.
Proof.
  intros n e ps v ledger tr Heq Hv.
  split.
  - eapply eval_fuel_sound. exact Heq.
  - apply value_b_value. exact Hv.
Qed.

(* ================================================================== *)
(** ** THE RUNG'S THEOREMS: no fuel bound evades governance *)
(* ================================================================== *)

(** Whatever the fuel — the run finished, parked mid-loop, or was
    cut off inside an infinite recursion — every effect in the
    partial trace already carries its Allow receipt. *)
Theorem nontermination_cannot_evade_mediation :
  forall n e ps e' ledger' tr' k v,
    eval_fuel n ps nil nil e = (e', ledger', tr') ->
    In (LEff k v) tr' ->
    exists r, In (LGov k GovAllow r) tr'.
Proof.
  intros n e ps e' ledger' tr' k v Heq Hin.
  eapply (governance_soundness2
            (mk_config e ps nil nil)
            (mk_config e' ps ledger' tr')).
  - eapply eval_fuel_sound. exact Heq.
  - exact Hin.
  - simpl. intro Habs. exact Habs.
Qed.

(** And every governance decision in any partial trace is at a
    class within the term's typing capability set: recursion cannot
    escape the envelope, no matter how long it runs. *)
Theorem nontermination_cannot_evade_confinement :
  forall n e T kap ps e' ledger' tr' k d r,
    has_type2 nil e T kap ->
    eval_fuel n ps nil nil e = (e', ledger', tr') ->
    In (LGov k d r) tr' ->
    cap_mem k kap = true.
Proof.
  intros n e T kap ps e' ledger' tr' k d r Htype Heq Hin.
  eapply capability_confinement2.
  - exact Htype.
  - eapply eval_fuel_sound. exact Heq.
  - exact Hin.
  - simpl. intro Habs. exact Habs.
Qed.

(* ================================================================== *)
(** ** The witness: an infinite governed loop *)
(* ================================================================== *)

(** `fix f. let _ = ask_network in f` — polls forever, one governed
    ask per cycle. *)
Definition loop_body : tm :=
  tlet (task CapNetwork "http.get" "https://poll" (tstr "")) (tvar 1).

Definition looping_ask : tm :=
  tfix (TResponse CapNetwork) loop_body.

Example looping_ask_typed :
  has_type2 nil looping_ask (TResponse CapNetwork)
    (cap_singleton CapNetwork).
Proof.
  apply T2_Fix.
  eapply T2_Sub.
  - eapply T2_Let.
    + eapply T2_Ask. apply T2_Str.
    + apply T2_Var. reflexivity.
  - apply cap_subset_union_both.
    + apply cap_subset_union_both.
      * apply cap_subset_empty.
      * apply cap_subset_refl.
    + apply cap_subset_empty.
Qed.

Example looping_ask_not_value : value_b looping_ask = false.
Proof. reflexivity. Qed.

(** One cycle: three fuel, one fresh receipt, and the term returns
    EXACTLY to the loop. The oracle's opacity is crossed once, via
    the disclosed realize_is_value axiom. *)
Lemma loop_cycle :
  forall ledger tr,
    exists r v,
      eval_fuel 3 (allow_all :: nil) ledger tr looping_ask
      = (looping_ask, r :: ledger,
         ((tr ++ (LSilent :: nil))
            ++ (LGov CapNetwork GovAllow r
                  :: LEff CapNetwork v :: nil))
           ++ (LSilent :: nil)).
Proof.
  intros ledger tr.
  do 2 eexists.
  cbn.
  rewrite (value_value_b _ (realize_is_value _)).
  reflexivity.
Qed.

(** The cycle preserves the effect ledger's shape: each pass
    appends exactly one CapNetwork effect and one Allow entry. *)
Lemma repeat_snoc :
  forall (k : cap_class) n,
    List.repeat k n ++ (k :: nil) = List.repeat k (S n).
Proof.
  intros k n. induction n as [| n IH]; simpl.
  - reflexivity.
  - rewrite IH. reflexivity.
Qed.

(** After n full cycles: the term is BACK AT THE LOOP (it will run
    forever), and the trace holds exactly n effects — each one
    Allow-receipted by [nontermination_cannot_evade_mediation], and
    each at CapNetwork by [.._confinement] with
    [looping_ask_typed]. Unbounded execution, zero ungoverned
    moments. *)
Theorem loop_runs_forever_governed :
  forall n,
    exists ledger tr,
      eval_fuel (3 * n) (allow_all :: nil) nil nil looping_ask
      = (looping_ask, ledger, tr)
      /\ eff_classes tr = List.repeat CapNetwork n
      /\ List.length ledger = n.
Proof.
  induction n as [| n IH].
  - exists nil, nil. repeat split; reflexivity.
  - destruct IH as [ledger [tr [Heq [Heff Hlen]]]].
    replace (3 * S n) with (3 * n + 3) by lia.
    rewrite eval_fuel_add.
    rewrite Heq.
    destruct (loop_cycle ledger tr) as [r [v Hc]].
    rewrite Hc.
    do 2 eexists.
    repeat split.
    + repeat rewrite eff_classes_app.
      cbn [eff_classes].
      repeat rewrite app_nil_r.
      rewrite Heff.
      apply repeat_snoc.
    + simpl. rewrite Hlen. reflexivity.
Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                                  | What It Says                                        |
    |-----------------------------------------|-----------------------------------------------------|
    | value_b / reflections                   | The value judgment, decidable                       |
    | step_eval / step_eval_sound             | One deterministic step; every step is a real step2  |
    | eval_fuel / eval_fuel_sound             | The fuel runner; every fuel run is a real run       |
    | eval_fuel_add / _value_stable           | Fuel composes; values are terminal                  |
    | terminating_runs_correspond             | B2, Rice-shaped: terminating runs correspond        |
    | nontermination_cannot_evade_mediation   | ANY fuel bound: every effect already receipted      |
    | nontermination_cannot_evade_confinement | ANY fuel bound: every decision within the envelope  |
    | looping_ask / loop_cycle                | The infinite governed loop, one receipt per cycle   |
    | loop_runs_forever_governed              | n cycles: n effects, term unchanged — forever       |

    Rung 2b complete: general recursion is in the model, and the
    guarantee it carries is the right one — not "the run ends
    well" but "every moment of the run is governed". Remaining
    rungs: effect kinds / call-composition, expressions as a
    disclosed pure oracle. *)
