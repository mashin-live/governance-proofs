(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTApprovalV2: Approvals — Suspension and Resume (Growth Ladder Rung 3)

    The third rung of the MT_core growth ladder (program doc §6):
    the approval construct — mashinTalk's `:await` shape. When
    governance ESCALATES an action, the machine does not fail and
    does not continue: it PARKS. The parked run holds a receipt for
    the escalation, the pending intent (with its already-resolved
    parameter), and the rest of the flow. RESUME re-governs exactly
    that intent under the approver's policy and, on Allow, fires
    the effect and continues the suffix.

    The runner [run_flow_susp] refines [run_flow3] (MTFlowV2) with
    a two-constructor result:

      RCompleted v ledger tr            — the run finished
      RSuspended env ledger tr k a tgt pv rest
                                        — parked: receipted intent
                                          (k, a, tgt, pv) + suffix

    Results:

    - [susp_agrees_no_escalate]: CONSERVATIVITY — under a policy
      set that never escalates, the suspension-aware runner IS
      run_flow3. Approvals change nothing until one happens.
    - [suspended_ends_with_receipt]: a parked run's trace ends with
      EXACTLY the escalation receipt — the parked action produced
      no effect, and the un-run suffix produced NO LABELS AT ALL.
      Parking leaves no governance shadow.
    - [susp_eff_allowed] / [resume_eff_allowed]: the mediation law
      (effects = exactly the Allow-decided entries, in order)
      holds for parked runs, completed runs, and resumed runs.
    - [resume] fires the parked effect ONLY on the approver's
      Allow; a denial resumes the suffix with the denied response;
      a re-escalation re-parks with a fresh receipt.
    - Witnesses, computed: [park_witness] (escalate-all policy:
      parked, one receipt, no effect), [resume_witness] (approval:
      the effect fires AT RESUME, the composite trace shows
      escalate-then-allow-then-effect), and
      [approval_adds_receipts_not_effects] — the composite run has
      ONE effect and TWO governance entries: approval adds
      receipts, never effects.

    Scope honesty: resume is modeled as re-governing the parked
    intent under a (possibly different) policy set — the approver's
    ruling IS a policy. Durable parking (persistence of the parked
    state) is the runtime's business (PendingApproval +
    StepResumed, already shipped and receipted); this rung proves
    the semantics those records implement.

    Reference: program doc §6, rung 3;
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
(** ** The suspension-aware result *)
(* ================================================================== *)

Inductive susp_result : Type :=
  | RCompleted : tm -> list decision_record -> trace -> susp_result
  | RSuspended : list tm -> list decision_record -> trace ->
                 cap_class -> string -> string -> tm -> mt_flow ->
                 susp_result.

Definition susp_trace (res : susp_result) : trace :=
  match res with
  | RCompleted _ _ t => t
  | RSuspended _ _ t _ _ _ _ _ => t
  end.

Definition susp_prefix (pre : trace) (res : susp_result) : susp_result :=
  match res with
  | RCompleted v l t => RCompleted v l (pre ++ t)
  | RSuspended env l t k a tgt pv rest =>
      RSuspended env l (pre ++ t) k a tgt pv rest
  end.

Lemma susp_prefix_trace :
  forall pre res, susp_trace (susp_prefix pre res) = pre ++ susp_trace res.
Proof.
  intros pre res. destruct res; reflexivity.
Qed.

(* ================================================================== *)
(** ** The suspension-aware runner *)
(* ================================================================== *)

Fixpoint run_flow_susp (ps : policy_set) (env : list tm)
  (ledger : list decision_record) (f : mt_flow) : susp_result :=
  match f with
  | MFDone e => RCompleted (eexpr env 0 e) ledger nil
  | MFDecide c t f' =>
      match eexpr env 0 c with
      | tbool true =>
          susp_prefix (LSilent :: nil) (run_flow_susp ps env ledger t)
      | tbool false =>
          susp_prefix (LSilent :: nil) (run_flow_susp ps env ledger f')
      | _ => RCompleted (tint 0) ledger nil
      end
  | MFStep (MS2Action k a tgt p) rest =>
      let i := action_intent k a tgt p in
      let h := ledger_hash ledger in
      let d := eval_policy_set ps i in
      let r := mk_record i d "policy"%string h in
      match d with
      | GovAllow =>
          susp_prefix
            (LGov k GovAllow r :: LEff k (realize i) :: LSilent :: nil)
            (run_flow_susp ps (env ++ realize i :: nil) (r :: ledger) rest)
      | GovDeny =>
          susp_prefix (LGov k GovDeny r :: LSilent :: nil)
            (run_flow_susp ps (env ++ tdenied :: nil) (r :: ledger) rest)
      | GovEscalate =>
          RSuspended env (r :: ledger) (LGov k GovEscalate r :: nil)
            k a tgt (elab_lit p) rest
      end
  | MFStep (MS2ActionRef k a tgt g) rest =>
      let pv := eexpr env 0 (MERef g) in
      let i := ref_intent env k a tgt g in
      let h := ledger_hash ledger in
      let d := eval_policy_set ps i in
      let r := mk_record i d "policy"%string h in
      match d with
      | GovAllow =>
          susp_prefix
            (LGov k GovAllow r :: LEff k (realize i) :: LSilent :: nil)
            (run_flow_susp ps (env ++ realize i :: nil) (r :: ledger) rest)
      | GovDeny =>
          susp_prefix (LGov k GovDeny r :: LSilent :: nil)
            (run_flow_susp ps (env ++ tdenied :: nil) (r :: ledger) rest)
      | GovEscalate =>
          RSuspended env (r :: ledger) (LGov k GovEscalate r :: nil)
            k a tgt pv rest
      end
  | MFStep s rest =>
      match run_step2 ps env ledger s with
      | (v, ledger', tr_s) =>
          susp_prefix (tr_s ++ (LSilent :: nil))
            (run_flow_susp ps (env ++ v :: nil) ledger' rest)
      end
  end.

(* ================================================================== *)
(** ** Resume: the approver's ruling is a policy *)
(* ================================================================== *)

Definition resume (ps' : policy_set) (res : susp_result) : susp_result :=
  match res with
  | RCompleted v l t => RCompleted v l t
  | RSuspended env ledger tr k a tgt pv rest =>
      let i := mk_intent k a tgt pv in
      let h := ledger_hash ledger in
      let d := eval_policy_set ps' i in
      let r := mk_record i d "policy"%string h in
      match d with
      | GovAllow =>
          susp_prefix
            (tr ++ LGov k GovAllow r :: LEff k (realize i) :: LSilent :: nil)
            (run_flow_susp ps' (env ++ realize i :: nil) (r :: ledger) rest)
      | GovDeny =>
          susp_prefix (tr ++ LGov k GovDeny r :: LSilent :: nil)
            (run_flow_susp ps' (env ++ tdenied :: nil) (r :: ledger) rest)
      | GovEscalate =>
          RSuspended env (r :: ledger)
            (tr ++ LGov k GovEscalate r :: nil) k a tgt pv rest
      end
  end.

Lemma resume_completed_id :
  forall ps' v l t, resume ps' (RCompleted v l t) = RCompleted v l t.
Proof. reflexivity. Qed.

(* ================================================================== *)
(** ** Conservativity: no escalation, no difference *)
(* ================================================================== *)

Definition of_triple (x : tm * list decision_record * trace)
  : susp_result :=
  match x with (v, l, t) => RCompleted v l t end.

Ltac close_agrees :=
  match goal with
  | |- context [run_flow3 ?ps ?e ?l ?rest] =>
      destruct (run_flow3 ps e l rest) as [[?vf ?lf] ?trf];
      cbn [of_triple susp_prefix];
      try (rewrite <- app_assoc); reflexivity
  end.

Theorem susp_agrees_no_escalate :
  forall f ps env ledger,
    (forall i, eval_policy_set ps i <> GovEscalate) ->
    run_flow_susp ps env ledger f = of_triple (run_flow3 ps env ledger f).
Proof.
  induction f as [e | s rest IH | c t IHt f' IHf];
    intros ps env ledger Hne.
  - reflexivity.
  - destruct s as [e | k a tgt p | k a tgt g | c t f];
      cbn [run_flow_susp run_flow3]; cbn [run_step2].
    + (* compute *)
      rewrite (IH ps (env ++ eexpr env 0 e :: nil) ledger Hne).
      close_agrees.
    + (* literal-parameter action *)
      destruct (eval_policy_set ps (action_intent k a tgt p)) eqn:Hd.
      * rewrite (IH ps _ _ Hne). close_agrees.
      * rewrite (IH ps _ _ Hne). close_agrees.
      * exfalso. exact (Hne _ Hd).
    + (* ref-parameter action *)
      destruct (eval_policy_set ps (ref_intent env k a tgt g)) eqn:Hd.
      * rewrite (IH ps _ _ Hne). close_agrees.
      * rewrite (IH ps _ _ Hne). close_agrees.
      * exfalso. exact (Hne _ Hd).
    + (* value-level decide *)
      destruct (eexpr env 0 c) as
        [| b | | | | | | | | | | | | | | |] eqn:Hc;
        try (rewrite (IH ps (env ++ tint 0 :: nil) ledger Hne);
             close_agrees).
      destruct b.
      * rewrite (IH ps (env ++ eexpr env 0 t :: nil) ledger Hne).
        close_agrees.
      * rewrite (IH ps (env ++ eexpr env 0 f :: nil) ledger Hne).
        close_agrees.
  - cbn [run_flow_susp run_flow3].
    destruct (eexpr env 0 c) as
      [| b | | | | | | | | | | | | | | |] eqn:Hc; try reflexivity.
    destruct b.
    + rewrite (IHt ps env ledger Hne). close_agrees.
    + rewrite (IHf ps env ledger Hne). close_agrees.
Qed.

(* ================================================================== *)
(** ** A parked run ends with exactly the escalation receipt *)
(* ================================================================== *)

Lemma ends_with_prefix :
  forall pre t k,
    (exists t0 r, t = t0 ++ (LGov k GovEscalate r :: nil)) ->
    exists t0 r, pre ++ t = t0 ++ (LGov k GovEscalate r :: nil).
Proof.
  intros pre t k [t0 [r ->]]. exists (pre ++ t0), r. apply app_assoc.
Qed.

Ltac split_susp Hrun Hin :=
  match type of Hrun with
  | context [run_flow_susp ?ps ?e ?l ?r] =>
      destruct (run_flow_susp ps e l r)
        as [?v1 ?l1 ?t1 | ?env1 ?l1 ?t1 ?k1 ?a1 ?tgt1 ?pv1 ?rest1]
        eqn:Hin
  end.

Theorem suspended_ends_with_receipt :
  forall f ps env ledger env' l' tr' k a tgt pv rest,
    run_flow_susp ps env ledger f
      = RSuspended env' l' tr' k a tgt pv rest ->
    exists tr0 r,
      tr' = tr0 ++ (LGov k GovEscalate r :: nil).
Proof.
  induction f as [e | s rest0 IH | c t IHt f' IHf];
    intros ps env ledger env' l' tr' k a tgt pv rest Hrun;
    cbn [run_flow_susp] in Hrun.
  - discriminate.
  - destruct s as [e | k0 a0 tgt0 p0 | k0 a0 tgt0 g0 | c0 t0 f0].
    + (* compute *)
      destruct (run_step2 ps env ledger (MS2Compute e))
        as [[v0 ledger0] tr0] eqn:Hrs.
      split_susp Hrun Hin; simpl in Hrun; inversion Hrun; subst.
      apply (ends_with_prefix (tr0 ++ (LSilent :: nil)) t1 k).
      exact (IH _ _ _ _ _ _ _ _ _ _ _ Hin).
    + (* literal-parameter action *)
      destruct (eval_policy_set ps (action_intent k0 a0 tgt0 p0)) eqn:Hd.
      * split_susp Hrun Hin; simpl in Hrun; inversion Hrun; subst.
        match type of Hin with
        | run_flow_susp _ _ _ _ = RSuspended _ _ ?t _ _ _ _ _ =>
            apply (ends_with_prefix
                     (LGov k0 GovAllow
                        (mk_record (action_intent k0 a0 tgt0 p0) GovAllow
                           "policy"%string (ledger_hash ledger))
                        :: LEff k0 (realize (action_intent k0 a0 tgt0 p0))
                        :: LSilent :: nil) t k)
        end.
        exact (IH _ _ _ _ _ _ _ _ _ _ _ Hin).
      * split_susp Hrun Hin; simpl in Hrun; inversion Hrun; subst.
        match type of Hin with
        | run_flow_susp _ _ _ _ = RSuspended _ _ ?t _ _ _ _ _ =>
            apply (ends_with_prefix
                     (LGov k0 GovDeny
                        (mk_record (action_intent k0 a0 tgt0 p0) GovDeny
                           "policy"%string (ledger_hash ledger))
                        :: LSilent :: nil) t k)
        end.
        exact (IH _ _ _ _ _ _ _ _ _ _ _ Hin).
      * inversion Hrun; subst.
        exists nil. eexists. reflexivity.
    + (* ref-parameter action *)
      destruct (eval_policy_set ps (ref_intent env k0 a0 tgt0 g0)) eqn:Hd.
      * split_susp Hrun Hin; simpl in Hrun; inversion Hrun; subst.
        match type of Hin with
        | run_flow_susp _ _ _ _ = RSuspended _ _ ?t _ _ _ _ _ =>
            apply (ends_with_prefix
                     (LGov k0 GovAllow
                        (mk_record (ref_intent env k0 a0 tgt0 g0) GovAllow
                           "policy"%string (ledger_hash ledger))
                        :: LEff k0 (realize (ref_intent env k0 a0 tgt0 g0))
                        :: LSilent :: nil) t k)
        end.
        exact (IH _ _ _ _ _ _ _ _ _ _ _ Hin).
      * split_susp Hrun Hin; simpl in Hrun; inversion Hrun; subst.
        match type of Hin with
        | run_flow_susp _ _ _ _ = RSuspended _ _ ?t _ _ _ _ _ =>
            apply (ends_with_prefix
                     (LGov k0 GovDeny
                        (mk_record (ref_intent env k0 a0 tgt0 g0) GovDeny
                           "policy"%string (ledger_hash ledger))
                        :: LSilent :: nil) t k)
        end.
        exact (IH _ _ _ _ _ _ _ _ _ _ _ Hin).
      * inversion Hrun; subst.
        exists nil. eexists. reflexivity.
    + (* value-level decide *)
      destruct (run_step2 ps env ledger (MS2Decide c0 t0 f0))
        as [[v0 ledger0] tr0] eqn:Hrs.
      split_susp Hrun Hin; simpl in Hrun; inversion Hrun; subst.
      apply (ends_with_prefix (tr0 ++ (LSilent :: nil)) t1 k).
      exact (IH _ _ _ _ _ _ _ _ _ _ _ Hin).
  - (* flow-level decide *)
    destruct (eexpr env 0 c) as
      [| b | | | | | | | | | | | | | | |] eqn:Hc;
      try discriminate.
    destruct b.
    + split_susp Hrun Hin; simpl in Hrun; inversion Hrun; subst.
      apply (ends_with_prefix (LSilent :: nil) t1 k).
      exact (IHt _ _ _ _ _ _ _ _ _ _ _ Hin).
    + split_susp Hrun Hin; simpl in Hrun; inversion Hrun; subst.
      apply (ends_with_prefix (LSilent :: nil) t1 k).
      exact (IHf _ _ _ _ _ _ _ _ _ _ _ Hin).
Qed.

(* ================================================================== *)
(** ** Mediation survives parking and resuming *)
(* ================================================================== *)

Lemma eff_allowed_app :
  forall t1 t2,
    eff_classes t1 = allowed_of (gov_pairs t1) ->
    eff_classes t2 = allowed_of (gov_pairs t2) ->
    eff_classes (t1 ++ t2) = allowed_of (gov_pairs (t1 ++ t2)).
Proof.
  intros t1 t2 H1 H2.
  rewrite eff_classes_app, gov_pairs_app, allowed_of_app.
  rewrite H1, H2. reflexivity.
Qed.

Theorem susp_eff_allowed :
  forall f ps env ledger,
    eff_classes (susp_trace (run_flow_susp ps env ledger f))
    = allowed_of (gov_pairs (susp_trace (run_flow_susp ps env ledger f))).
Proof.
  induction f as [e | s rest IH | c t IHt f' IHf];
    intros ps env ledger; cbn [run_flow_susp].
  - reflexivity.
  - destruct s as [e | k a tgt p | k a tgt g | c0 t0 f0].
    + destruct (run_step2 ps env ledger (MS2Compute e))
        as [[v0 ledger0] tr0] eqn:Hrs.
      simpl in Hrs. inversion Hrs; subst.
      rewrite susp_prefix_trace.
      apply eff_allowed_app; [reflexivity | apply IH].
    + destruct (eval_policy_set ps (action_intent k a tgt p)) eqn:Hd;
        try rewrite susp_prefix_trace.
      * apply eff_allowed_app; [reflexivity | apply IH].
      * apply eff_allowed_app; [reflexivity | apply IH].
      * reflexivity.
    + destruct (eval_policy_set ps (ref_intent env k a tgt g)) eqn:Hd;
        try rewrite susp_prefix_trace.
      * apply eff_allowed_app; [reflexivity | apply IH].
      * apply eff_allowed_app; [reflexivity | apply IH].
      * reflexivity.
    + destruct (run_step2 ps env ledger (MS2Decide c0 t0 f0))
        as [[v0 ledger0] tr0] eqn:Hrs.
      assert (Hea0 : eff_classes tr0 = allowed_of (gov_pairs tr0)).
      { simpl in Hrs.
        destruct (eexpr env 0 c0) as
          [| b | | | | | | | | | | | | | | |] eqn:Hc;
          try (inversion Hrs; subst; reflexivity).
        destruct b; inversion Hrs; subst; reflexivity. }
      rewrite susp_prefix_trace.
      apply eff_allowed_app; [| apply IH].
      apply eff_allowed_app; [exact Hea0 | reflexivity].
  - destruct (eexpr env 0 c) as
      [| b | | | | | | | | | | | | | | |] eqn:Hc; try reflexivity.
    destruct b; rewrite susp_prefix_trace;
      apply eff_allowed_app; try reflexivity;
      [apply IHt | apply IHf].
Qed.

Theorem resume_eff_allowed :
  forall ps' res,
    eff_classes (susp_trace res) = allowed_of (gov_pairs (susp_trace res)) ->
    eff_classes (susp_trace (resume ps' res))
    = allowed_of (gov_pairs (susp_trace (resume ps' res))).
Proof.
  intros ps' res Hin.
  destruct res as [v l t | env ledger tr k a tgt pv rest].
  - exact Hin.
  - cbn [resume].
    destruct (eval_policy_set ps' (mk_intent k a tgt pv)) eqn:Hd;
      simpl in Hin.
    + rewrite susp_prefix_trace.
      apply eff_allowed_app.
      * apply eff_allowed_app; [exact Hin | reflexivity].
      * apply susp_eff_allowed.
    + rewrite susp_prefix_trace.
      apply eff_allowed_app.
      * apply eff_allowed_app; [exact Hin | reflexivity].
      * apply susp_eff_allowed.
    + simpl.
      apply eff_allowed_app; [exact Hin | reflexivity].
Qed.

(* ================================================================== *)
(** ** Witnesses: parked receipted and effect-free; the effect fires
       at resume; approval adds receipts, never effects *)
(* ================================================================== *)

Definition ps_escalate : policy_set := (fun _ => GovEscalate) :: nil.

Definition approval_demo : mt_flow :=
  MFStep (MS2Action CapNetwork "http.get" "https://status" (MLStr ""))
    (MFDone (MERef 0)).

(** Parked: one escalation receipt, NO effect, the suffix un-run. *)
Example park_witness :
  exists r,
    run_flow_susp ps_escalate nil nil approval_demo
    = RSuspended nil (r :: nil)
        (LGov CapNetwork GovEscalate r :: nil)
        CapNetwork "http.get" "https://status" (tstr "")
        (MFDone (MERef 0)).
Proof.
  eexists. reflexivity.
Qed.

(** Resumed under the approver's Allow: the effect fires AT RESUME,
    the run completes, and the composite trace reads
    escalate -> allow -> effect. *)
Example resume_witness :
  let i := mk_intent CapNetwork "http.get" "https://status" (tstr "") in
  exists r r',
    resume (allow_all :: nil) (run_flow_susp ps_escalate nil nil approval_demo)
    = RCompleted (realize i) (r' :: r :: nil)
        (LGov CapNetwork GovEscalate r
           :: LGov CapNetwork GovAllow r'
           :: LEff CapNetwork (realize i)
           :: LSilent
           :: nil).
Proof.
  do 2 eexists. reflexivity.
Qed.

(** The composite ledger of park + resume: ONE effect, TWO
    governance entries. Approval adds receipts, never effects. *)
Example approval_adds_receipts_not_effects :
  forall r r' (v : tm),
    eff_classes
      (LGov CapNetwork GovEscalate r
         :: LGov CapNetwork GovAllow r'
         :: LEff CapNetwork v
         :: LSilent :: nil)
      = CapNetwork :: nil
    /\ gov_classes
         (LGov CapNetwork GovEscalate r
            :: LGov CapNetwork GovAllow r'
            :: LEff CapNetwork v
            :: LSilent :: nil)
       = CapNetwork :: CapNetwork :: nil.
Proof.
  intros r r' v. split; reflexivity.
Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                              | What It Says                                          |
    |-------------------------------------|-------------------------------------------------------|
    | run_flow_susp / RSuspended          | Escalation PARKS: receipted intent + un-run suffix    |
    | resume                              | The approver's ruling is a policy over the parked ask |
    | susp_agrees_no_escalate             | No escalation, no difference (conservativity)         |
    | suspended_ends_with_receipt         | Parked trace ends with EXACTLY the escalation receipt |
    | susp_eff_allowed / resume_eff_allowed | Mediation holds parked, completed, and resumed      |
    | park_witness / resume_witness       | The effect fires AT RESUME, not at park (computed)    |
    | approval_adds_receipts_not_effects  | One effect, two receipts: approval adds receipts only |

    Rung 3 complete. Remaining rungs (program doc §6): general
    recursion (2b, fuel-based), the remaining effect kinds as
    capability classes, expressions as a disclosed pure oracle,
    composition at the call boundary. *)
