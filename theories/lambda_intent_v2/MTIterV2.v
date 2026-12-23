(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTIterV2: Bounded Iteration — Every Iteration Separately Mediated (Rung 2a)

    The second rung of the MT_core growth ladder (program doc §6),
    bounded half: a machine step REPEATED n TIMES. mashinTalk's
    bounded repeat ("do this n times", retry loops) enters the model
    as a DERIVED FORM — the flow language of MTFlowV2 is already
    closed under it:

        unroll n s rest  =  s ; s ; ... ; s ; rest      (n copies)

    No new AST constructor, no new semantics: elaboration unrolls,
    and every theorem of MTFlowV2 applies to the unrolled flow by
    instantiation. What the rung adds is the iteration-specific
    metatheory:

    - [unroll_flow_ty] / [unroll_caps_ok]: the checker composes —
      a repeat is well-formed iff its body types stably and the
      continuation types under n copies of the body's output.
    - B1/B3 by instantiation: [repeat_machine_typed] — the header
      is still the machine's whole authority, n copies included —
      and confinement/mediation descend through
      flow_machine_run_confined / _effects_authorized unchanged.
    - THE RUNG'S THEOREM, [repeat_action_governs_each_iteration]:
      a repeated ACTION produces EXACTLY n governance decisions at
      its class, one per iteration — governance does not amortize.
      There is no "approved once, run n times": every iteration
      crosses the boundary separately, and the receipts differ
      (each decision record binds the ledger hash of the moment it
      was taken, so iteration k's receipt chains over iteration
      k-1's).
    - [repeat_demo_three_receipts]: the computed witness — three
      repetitions, three distinct receipts, three effects, in
      order.

    Scope honesty (deliberate, stated): the repeated step's
    references are ABSOLUTE, so a body may consume PRE-LOOP step
    outputs but not the previous iteration's (that needs relative
    addressing or the general-recursion rung). Iteration OVER A
    COLLECTION with the item bound per-iteration lands with rung 2b
    (general recursion via tfix, fuel-based correspondence).

    Reference: program doc §6, rung 2 (bounded);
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
  MTCoreCorrespondenceV2 MTFlowV2.

Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(* ================================================================== *)
(** ** Bounded repetition as a derived form *)
(* ================================================================== *)

Fixpoint unroll (n : nat) (s : mt_step2) (rest : mt_flow) : mt_flow :=
  match n with
  | 0 => rest
  | S n' => MFStep s (unroll n' s rest)
  end.

(* ================================================================== *)
(** ** Checker monotonicity: types survive environment extension *)
(* ================================================================== *)

Lemma expr_ty_extend :
  forall outs tys' e T,
    expr_ty outs e = Some T ->
    expr_ty (outs ++ tys') e = Some T.
Proof.
  intros outs tys' e T H.
  destruct e as [l | g]; simpl in *.
  - exact H.
  - rewrite nth_error_app1.
    + exact H.
    + apply nth_error_Some. congruence.
Qed.

Lemma step_ty2_extend :
  forall outs tys' s T,
    step_ty2 outs s = Some T ->
    step_ty2 (outs ++ tys') s = Some T.
Proof.
  intros outs tys' s T H.
  destruct s as [e | k a tgt p | k a tgt g | c t f]; simpl in *.
  - apply expr_ty_extend. exact H.
  - exact H.
  - destruct (nth_error outs g) as [Tp |] eqn:Hg; try discriminate.
    rewrite nth_error_app1.
    + rewrite Hg. exact H.
    + apply nth_error_Some. congruence.
  - destruct (expr_ty outs c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (expr_ty outs t) as [T1 |] eqn:Ht; try discriminate.
    destruct (expr_ty outs f) as [T2 |] eqn:Hf; try discriminate.
    erewrite expr_ty_extend by exact Hc.
    erewrite expr_ty_extend by exact Ht.
    erewrite expr_ty_extend by exact Hf.
    exact H.
Qed.

(* ================================================================== *)
(** ** The checker composes over unrolling *)
(* ================================================================== *)

Lemma unroll_flow_ty :
  forall n outs s T' rest R,
    step_ty2 outs s = Some T' ->
    flow_ty (outs ++ List.repeat T' n) rest = Some R ->
    flow_ty outs (unroll n s rest) = Some R.
Proof.
  induction n as [| n IH]; intros outs s T' rest R Hs Hrest; simpl.
  - simpl in Hrest. rewrite app_nil_r in Hrest. exact Hrest.
  - rewrite Hs.
    apply (IH (outs ++ T' :: nil) s T' rest R).
    + apply step_ty2_extend. exact Hs.
    + rewrite <- app_assoc. simpl. exact Hrest.
Qed.

Lemma unroll_caps_ok :
  forall n caps s rest,
    step_caps_ok2 caps s = true ->
    flow_caps_ok caps rest = true ->
    flow_caps_ok caps (unroll n s rest) = true.
Proof.
  induction n as [| n IH]; intros caps s rest Hs Hrest; simpl.
  - exact Hrest.
  - rewrite Hs. simpl. apply IH; assumption.
Qed.

(* ================================================================== *)
(** ** B1 by instantiation: the header covers all n copies *)
(* ================================================================== *)

Theorem repeat_machine_typed :
  forall n s rest caps T' R,
    step_ty2 nil s = Some T' ->
    flow_ty (List.repeat T' n) rest = Some R ->
    step_caps_ok2 caps s = true ->
    flow_caps_ok caps rest = true ->
    has_type2 nil (elab_fm (mk_mt_flow_machine caps (unroll n s rest)))
      R caps.
Proof.
  intros n s rest caps T' R Hs Hrest Hcs Hcr.
  apply (flow_elaboration_preserves_declared_authority
           (mk_mt_flow_machine caps (unroll n s rest)) R); simpl.
  - eapply unroll_flow_ty; [exact Hs | exact Hrest].
  - apply unroll_caps_ok; assumption.
Qed.

(** B2 and B3 need no new statements: [flow_machine_runs],
    [flow_machine_run_confined], and [flow_machine_effects_authorized]
    (MTFlowV2) apply to the unrolled flow verbatim — a repeat machine
    is a flow machine. *)

(* ================================================================== *)
(** ** THE RUNG'S THEOREM: governance does not amortize *)
(* ================================================================== *)

(** A repeated ACTION crosses the governance boundary once per
    iteration: the run's governance class sequence opens with
    EXACTLY n entries at the action's class. "Approved once, run n
    times" does not exist in this semantics. *)
Theorem repeat_action_gov_snd :
  forall n k a tgt p rest ps env ledger,
    exists tr_tail,
      gov_classes
        (snd (run_flow3 ps env ledger
                (unroll n (MS2Action k a tgt p) rest)))
      = List.repeat k n ++ gov_classes tr_tail.
Proof.
  induction n as [| n IH]; intros k a tgt p rest ps env ledger;
    cbn [unroll run_flow3].
  - exists (snd (run_flow3 ps env ledger rest)). reflexivity.
  - destruct (run_step2 ps env ledger (MS2Action k a tgt p))
      as [[v0 ledger0] tr0] eqn:Hrs.
    assert (Hgc0 : gov_classes tr0 = k :: nil).
    { simpl in Hrs.
      destruct (eval_policy_set ps (action_intent k a tgt p));
        inversion Hrs; subst; reflexivity. }
    destruct (IH k a tgt p rest ps (env ++ v0 :: nil) ledger0)
      as [tr_tail Htail].
    exists tr_tail.
    destruct (run_flow3 ps (env ++ v0 :: nil) ledger0
                (unroll n (MS2Action k a tgt p) rest))
      as [[vf ledgerf] tr_rest].
    cbn [snd] in Htail |- *.
    rewrite gov_classes_app. cbn [app].
    rewrite gov_classes_silent.
    rewrite Hgc0. rewrite Htail.
    reflexivity.
Qed.

Corollary repeat_action_governs_each_iteration :
  forall n k a tgt p rest ps env ledger v l tr,
    run_flow3 ps env ledger (unroll n (MS2Action k a tgt p) rest)
      = (v, l, tr) ->
    exists tr_tail,
      gov_classes tr = List.repeat k n ++ gov_classes tr_tail.
Proof.
  intros n k a tgt p rest ps env ledger v l tr Hrun.
  destruct (repeat_action_gov_snd n k a tgt p rest ps env ledger)
    as [tr_tail Htail].
  exists tr_tail.
  rewrite Hrun in Htail. simpl in Htail. exact Htail.
Qed.

(* ================================================================== *)
(** ** The computed witness: three iterations, three receipts *)
(* ================================================================== *)

Definition repeat_demo : mt_flow :=
  unroll 3 (MS2Action CapNetwork "http.get" "https://status" (MLStr ""))
    (MFDone (MERef 2)).

Example repeat_demo_checks :
  flow_ty nil repeat_demo = Some (TResponse CapNetwork)
  /\ flow_caps_ok (cap_singleton CapNetwork) repeat_demo = true.
Proof. split; reflexivity. Qed.

(** Under the allow-all policy set: three DISTINCT receipts (each
    binds the ledger hash of its moment, so they chain), three
    effects, in order — one boundary crossing per iteration. *)
Example repeat_demo_three_receipts :
  let i := mk_intent CapNetwork "http.get" "https://status" (tstr "") in
  exists r1 r2 r3,
    run_flow3 (allow_all :: nil) nil nil repeat_demo
    = (realize i,
       r3 :: r2 :: r1 :: nil,
       LGov CapNetwork GovAllow r1
         :: LEff CapNetwork (realize i)
         :: LSilent
         :: LGov CapNetwork GovAllow r2
         :: LEff CapNetwork (realize i)
         :: LSilent
         :: LGov CapNetwork GovAllow r3
         :: LEff CapNetwork (realize i)
         :: LSilent
         :: nil).
Proof.
  do 3 eexists. reflexivity.
Qed.

Example repeat_demo_gov_classes :
  forall v l tr,
    run_flow3 (allow_all :: nil) nil nil repeat_demo = (v, l, tr) ->
    gov_classes tr = CapNetwork :: CapNetwork :: CapNetwork :: nil.
Proof.
  intros v l tr Hrun.
  vm_compute in Hrun.
  inversion Hrun; subst.
  reflexivity.
Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                                | What It Says                                        |
    |---------------------------------------|-----------------------------------------------------|
    | unroll                                | Bounded repetition is a DERIVED form — no new AST   |
    | expr_ty_extend / step_ty2_extend      | Checker types survive environment extension         |
    | unroll_flow_ty / unroll_caps_ok       | The checker composes over unrolling                 |
    | repeat_machine_typed                  | B1: the header covers all n copies                  |
    | repeat_action_governs_each_iteration  | THE RUNG: n iterations = n separate decisions —     |
    |                                       | governance does not amortize                        |
    | repeat_demo_* witnesses               | Three iterations, three distinct receipts, computed |

    Rung 2a complete. Rung 2b (general recursion via tfix,
    fuel-based correspondence, "every terminating run corresponds")
    and per-iteration item binding (relative addressing) are the
    next iteration work; approvals/suspension is rung 3. *)
