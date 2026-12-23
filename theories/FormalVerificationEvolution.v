(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * FormalVerificationEvolution: The Promotion Gate as a Proved Predicate

    Formalizes the FVE claim: the promotion gate that admits machine
    versions into production is total, default-deny, and equivalent to
    a complete evidence chain. No evidence, no promotion.

    The implementation models:
    - PromotionPipeline (promotion_pipeline.ex): 4-stage pipeline
      (compile_and_test -> governance_review -> version_bump -> promote)
    - Evidence (evidence.ex): typed evidence bundles (compile, test,
      governance, eval) with :passed booleans
    - Approval (resolve_approver): proposer != approver, auto-approve
      only for low-risk, self-approval blocked

    Key results:
    1. gate_total: the gate is decidable (for any version and evidence,
       it returns admit or reject)
    2. gate_default_deny: absent evidence implies rejection
    3. gate_sound: admission implies a complete evidence chain
    4. gate_complete: complete evidence chain with approval implies
       admission
    5. gate_no_self_approval: self-approval is blocked for non-low-risk
    6. gate_iff_evidence: the gate IS the evidence chain (biconditional)

    Relation to CoterminousEvolution.v: CEV proves the AUTHORITY bound
    (evolved machine cannot escalate). FVE proves the GATE structure
    (only evidence-backed versions are admitted). Together: authority-
    bounded AND evidence-gated evolution.

    Dependencies: Prelude (common imports), Governance (TrustLevel) *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Governance.

(* ================================================================= *)
(* Evidence Types and Bundles                                          *)
(* ================================================================= *)

Section FormalVerificationEvolution.

  (** Abstract version type (machine version identifier). *)
  Variable Version : Type.

  (** Risk level for authority-impact grading. *)
  Inductive RiskLevel := Low | Medium | High.

  Definition risk_eqb (r1 r2 : RiskLevel) : bool :=
    match r1, r2 with
    | Low, Low => true
    | Medium, Medium => true
    | High, High => true
    | _, _ => false
    end.

  (** Actor identifier (proposer or approver). *)
  Variable Actor : Type.
  Variable actor_eqb : Actor -> Actor -> bool.
  Hypothesis actor_eqb_correct :
    forall a1 a2, actor_eqb a1 a2 = true <-> a1 = a2.

  (** Evidence bundle: each pipeline stage produces a bundle with a
      :passed boolean. Models Evidence.build_*_evidence functions. *)

  Record EvidenceBundle := mk_evidence {
    ev_compile_passed  : bool;   (** Stage 1: compilation succeeded *)
    ev_test_passed     : bool;   (** Stage 1: test suite passed *)
    ev_governance_passed : bool; (** Stage 2: governance review passed *)
    ev_risk_level      : RiskLevel; (** Stage 2: authority-impact risk *)
  }.

  (** Approval context: who proposed, who approved. *)

  Record ApprovalContext := mk_approval {
    ap_proposer  : Actor;
    ap_approver  : option Actor;   (** None = no approver provided *)
    ap_auto_low  : bool;           (** auto-approve low-risk enabled *)
  }.

  (* ================================================================= *)
  (* Evidence Chain Predicate                                            *)
  (* ================================================================= *)

  (** The evidence chain: ALL required evidence is present and passed.
      Models the PromotionPipeline's with-chain: if any stage fails,
      the pipeline stops. *)

  Definition evidence_complete (ev : EvidenceBundle) : bool :=
    andb (ev_compile_passed ev)
         (andb (ev_test_passed ev)
               (ev_governance_passed ev)).

  (** Equivalent propositional form for reasoning. *)

  Definition evidence_complete_prop (ev : EvidenceBundle) : Prop :=
    ev_compile_passed ev = true /\
    ev_test_passed ev = true /\
    ev_governance_passed ev = true.

  Lemma evidence_complete_reflects :
    forall ev, evidence_complete ev = true <-> evidence_complete_prop ev.
  Proof.
    intros ev. unfold evidence_complete, evidence_complete_prop.
    rewrite Bool.andb_true_iff. rewrite Bool.andb_true_iff.
    tauto.
  Qed.

  (* ================================================================= *)
  (* Approval Predicate                                                  *)
  (* ================================================================= *)

  (** Approval resolution, modeling resolve_approver in the pipeline.

      Rules (from promotion_pipeline.ex:286-304):
      1. Explicit approver distinct from proposer: approved
      2. Explicit approver equal to proposer: self-approval blocked
      3. No explicit approver + auto-approve enabled + low risk: auto-approved
      4. Otherwise: blocked (requires human approval) *)

  Definition approval_granted (ctx : ApprovalContext) (risk : RiskLevel) : bool :=
    match ap_approver ctx with
    | Some approver =>
        negb (actor_eqb approver (ap_proposer ctx))
    | None =>
        andb (ap_auto_low ctx) (risk_eqb risk Low)
    end.

  (* ================================================================= *)
  (* The Gate Predicate                                                  *)
  (* ================================================================= *)

  (** The promotion gate: admits a version iff evidence is complete AND
      approval is granted. Models the full PromotionPipeline.run/3. *)

  Definition gate_admits_version
    (ev : EvidenceBundle) (ctx : ApprovalContext) : bool :=
    andb (evidence_complete ev) (approval_granted ctx (ev_risk_level ev)).

  (* ================================================================= *)
  (* Theorem 1: Gate Totality (Decidability)                             *)
  (* ================================================================= *)

  (** The gate is total: for any evidence bundle and approval context,
      it returns either true or false. This is trivially true because
      the gate is a boolean function. The content of the theorem is
      that the gate NEVER diverges, hangs, or returns "maybe."

      In the implementation, this corresponds to PromotionPipeline.run
      always returning {:ok, result} or {:error, stage, reason}. *)

  Theorem gate_total :
    forall ev ctx, {gate_admits_version ev ctx = true} +
                   {gate_admits_version ev ctx = false}.
  Proof.
    intros ev ctx.
    destruct (gate_admits_version ev ctx) eqn:E.
    - left. reflexivity.
    - right. reflexivity.
  Qed.

  (* ================================================================= *)
  (* Theorem 2: Default-Deny                                             *)
  (* ================================================================= *)

  (** The gate denies by default: if any required evidence is missing
      (any stage did not pass), the version is not admitted, regardless
      of approval context.

      This is the FVE headline: "no evidence, no promotion." *)

  Theorem gate_default_deny_compile :
    forall ev ctx,
      ev_compile_passed ev = false ->
      gate_admits_version ev ctx = false.
  Proof.
    intros ev ctx Hc.
    unfold gate_admits_version, evidence_complete.
    rewrite Hc. reflexivity.
  Qed.

  Theorem gate_default_deny_test :
    forall ev ctx,
      ev_test_passed ev = false ->
      gate_admits_version ev ctx = false.
  Proof.
    intros ev ctx Ht.
    unfold gate_admits_version, evidence_complete.
    destruct (ev_compile_passed ev); simpl; [rewrite Ht | ]; reflexivity.
  Qed.

  Theorem gate_default_deny_governance :
    forall ev ctx,
      ev_governance_passed ev = false ->
      gate_admits_version ev ctx = false.
  Proof.
    intros ev ctx Hg.
    unfold gate_admits_version, evidence_complete.
    destruct (ev_compile_passed ev); simpl;
      [ destruct (ev_test_passed ev); simpl; [rewrite Hg | ] | ];
      reflexivity.
  Qed.

  (** Combined: if ANY evidence is missing, the gate denies. *)

  Theorem gate_default_deny :
    forall ev ctx,
      evidence_complete ev = false ->
      gate_admits_version ev ctx = false.
  Proof.
    intros ev ctx Hev.
    unfold gate_admits_version. rewrite Hev. reflexivity.
  Qed.

  (* ================================================================= *)
  (* Theorem 3: Gate Soundness                                           *)
  (* ================================================================= *)

  (** If the gate admits, evidence IS complete. Admission implies
      the entire evidence chain is present and passed. *)

  Theorem gate_sound :
    forall ev ctx,
      gate_admits_version ev ctx = true ->
      evidence_complete ev = true.
  Proof.
    intros ev ctx H.
    unfold gate_admits_version in H.
    apply Bool.andb_true_iff in H. destruct H as [Hev _].
    exact Hev.
  Qed.

  (** Soundness also implies approval was granted. *)

  Theorem gate_sound_approval :
    forall ev ctx,
      gate_admits_version ev ctx = true ->
      approval_granted ctx (ev_risk_level ev) = true.
  Proof.
    intros ev ctx H.
    unfold gate_admits_version in H.
    apply Bool.andb_true_iff in H. destruct H as [_ Ha].
    exact Ha.
  Qed.

  (** The individual evidence fields are all true when admitted. *)

  Corollary gate_sound_compile :
    forall ev ctx,
      gate_admits_version ev ctx = true ->
      ev_compile_passed ev = true.
  Proof.
    intros ev ctx H. apply gate_sound in H.
    apply evidence_complete_reflects in H.
    destruct H as [Hc _]. exact Hc.
  Qed.

  Corollary gate_sound_test :
    forall ev ctx,
      gate_admits_version ev ctx = true ->
      ev_test_passed ev = true.
  Proof.
    intros ev ctx H. apply gate_sound in H.
    apply evidence_complete_reflects in H.
    destruct H as [_ [Ht _]]. exact Ht.
  Qed.

  Corollary gate_sound_governance :
    forall ev ctx,
      gate_admits_version ev ctx = true ->
      ev_governance_passed ev = true.
  Proof.
    intros ev ctx H. apply gate_sound in H.
    apply evidence_complete_reflects in H.
    destruct H as [_ [_ Hg]]. exact Hg.
  Qed.

  (* ================================================================= *)
  (* Theorem 4: Gate Completeness                                        *)
  (* ================================================================= *)

  (** If evidence is complete AND approval is granted, the gate admits.
      The gate does not add extra conditions beyond the evidence chain
      and approval. *)

  Theorem gate_complete :
    forall ev ctx,
      evidence_complete ev = true ->
      approval_granted ctx (ev_risk_level ev) = true ->
      gate_admits_version ev ctx = true.
  Proof.
    intros ev ctx Hev Ha.
    unfold gate_admits_version.
    rewrite Hev, Ha. reflexivity.
  Qed.

  (* ================================================================= *)
  (* Theorem 5: Biconditional (Gate IS the Evidence Chain)               *)
  (* ================================================================= *)

  (** The gate and the evidence chain + approval are logically
      equivalent. The gate is not a filter on top of the evidence;
      the gate IS the evidence chain.

      This is the FVE core: admit(version) <-> evidence_chain(version). *)

  Theorem gate_iff_evidence :
    forall ev ctx,
      gate_admits_version ev ctx = true <->
      (evidence_complete ev = true /\
       approval_granted ctx (ev_risk_level ev) = true).
  Proof.
    intros ev ctx. split.
    - intros H. split.
      + exact (gate_sound ev ctx H).
      + exact (gate_sound_approval ev ctx H).
    - intros [Hev Ha]. exact (gate_complete ev ctx Hev Ha).
  Qed.

  (* ================================================================= *)
  (* Theorem 6: No Self-Approval                                        *)
  (* ================================================================= *)

  (** When an explicit approver is provided who is the same as the
      proposer, the gate denies. Self-approval is structurally blocked.

      Models resolve_approver's "explicit == proposer -> error" path
      (promotion_pipeline.ex:294). *)

  Theorem gate_no_self_approval :
    forall ev proposer,
      gate_admits_version ev
        (mk_approval proposer (Some proposer) true) = false.
  Proof.
    intros ev proposer.
    unfold gate_admits_version, approval_granted.
    simpl. rewrite (proj2 (actor_eqb_correct proposer proposer) eq_refl).
    simpl.
    destruct (evidence_complete ev); reflexivity.
  Qed.

  (** Self-approval is blocked regardless of evidence quality. *)

  Corollary self_approval_blocked_even_with_evidence :
    forall proposer risk,
      let ev := mk_evidence true true true risk in
      gate_admits_version ev
        (mk_approval proposer (Some proposer) true) = false.
  Proof.
    intros proposer risk.
    apply gate_no_self_approval.
  Qed.

  (* ================================================================= *)
  (* Theorem 7: Auto-Approve Only Low Risk                              *)
  (* ================================================================= *)

  (** Without an explicit approver, auto-approval is granted only for
      low-risk changes. Medium and high risk require a human approver.

      Models resolve_approver's "auto and risk == :low" path
      (promotion_pipeline.ex:297-300). *)

  Theorem auto_approve_only_low :
    forall ev proposer,
      ev_risk_level ev <> Low ->
      gate_admits_version ev
        (mk_approval proposer None true) = false.
  Proof.
    intros ev proposer Hrisk.
    unfold gate_admits_version, approval_granted. simpl.
    destruct (ev_risk_level ev) eqn:Er.
    - contradiction.
    - destruct (evidence_complete ev); reflexivity.
    - destruct (evidence_complete ev); reflexivity.
  Qed.

  Theorem auto_approve_low_admitted :
    forall ev proposer,
      evidence_complete ev = true ->
      ev_risk_level ev = Low ->
      gate_admits_version ev
        (mk_approval proposer None true) = true.
  Proof.
    intros ev proposer Hev Hlow.
    unfold gate_admits_version, approval_granted. simpl.
    rewrite Hlow. simpl. rewrite Hev. reflexivity.
  Qed.

  (** Auto-approve disabled: no approver and auto=false -> denied. *)

  Theorem auto_approve_disabled_denies :
    forall ev proposer,
      gate_admits_version ev
        (mk_approval proposer None false) = false.
  Proof.
    intros ev proposer.
    unfold gate_admits_version, approval_granted. simpl.
    destruct (evidence_complete ev); reflexivity.
  Qed.

  (* ================================================================= *)
  (* Theorem 8: Distinct Approver Admits (with evidence)                 *)
  (* ================================================================= *)

  (** An explicit approver distinct from the proposer, combined with
      complete evidence, admits the version. This is the normal
      promotion path. *)

  Theorem distinct_approver_admits :
    forall ev proposer approver,
      actor_eqb approver proposer = false ->
      evidence_complete ev = true ->
      gate_admits_version ev
        (mk_approval proposer (Some approver) true) = true.
  Proof.
    intros ev proposer approver Hne Hev.
    unfold gate_admits_version, approval_granted. simpl.
    rewrite Hne. simpl. rewrite Hev. reflexivity.
  Qed.

  (* ================================================================= *)
  (* Combined: The Promotion Gate Record                                 *)
  (* ================================================================= *)

  (** Package all FVE properties into a single conjunction:
      the gate is total, default-deny, sound, complete, and
      blocks self-approval. *)

  Theorem fve_complete :
    (** 1. Total (decidable: always true or false) *)
    (forall ev ctx, gate_admits_version ev ctx = true \/
                    gate_admits_version ev ctx = false)
    /\
    (** 2. Default-deny *)
    (forall ev ctx, evidence_complete ev = false ->
                    gate_admits_version ev ctx = false)
    /\
    (** 3. Sound *)
    (forall ev ctx, gate_admits_version ev ctx = true ->
                    evidence_complete ev = true)
    /\
    (** 4. Complete *)
    (forall ev ctx, evidence_complete ev = true ->
                    approval_granted ctx (ev_risk_level ev) = true ->
                    gate_admits_version ev ctx = true)
    /\
    (** 5. No self-approval *)
    (forall ev proposer,
      gate_admits_version ev
        (mk_approval proposer (Some proposer) true) = false)
    /\
    (** 6. Biconditional *)
    (forall ev ctx,
      gate_admits_version ev ctx = true <->
      (evidence_complete ev = true /\
       approval_granted ctx (ev_risk_level ev) = true)).
  Proof.
    split; [| split; [| split; [| split; [| split]]]].
    - intros ev ctx. destruct (gate_admits_version ev ctx); [left | right]; reflexivity.
    - apply gate_default_deny.
    - apply gate_sound.
    - apply gate_complete.
    - apply gate_no_self_approval.
    - intros ev ctx. apply gate_iff_evidence.
  Qed.

End FormalVerificationEvolution.
