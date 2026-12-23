(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * PromotionGate: the promotion decision, over strings, in the shipped kernel (GAP-6534 T2.4)

    [FormalVerificationEvolution] proves the promotion gate over an abstract [Actor] with a
    decidable equality: default deny, sound, complete, no self-approval, auto-approval only for
    low risk. Nothing in it was extracted. This file instantiates it at [Actor := string] (the
    actor ids the evolution ledger records) and states the two decisions the runtime makes:

    1. WHO APPROVES, in the promotion pipeline
       ([MashinCore.Evolution.PromotionPipeline.resolve_approver/3]): an explicit approver
       distinct from the proposer approves; an explicit approver equal to the proposer is
       refused; with no explicit approver a low-risk change may be auto-approved by policy; all
       else needs a person. [pg_resolve_is_fve_approval] proves this IS
       [FormalVerificationEvolution.approval_granted], so every theorem of that file about
       approval holds of what the pipeline runs.

    2. WHETHER A VERSION IS ADMITTED, at the structural gate every [promotion_executed] passes
       ([MashinCore.Evolution.Ledger.admit_promotion/4], the [EnforcePromotionEvidence] change on
       the EvolutionEvent resource, and the governed [platform/evolution promote] effect). Given
       what the ledger recorded for the version (the evidence flags, the latest governance risk
       grade, the actors who proposed or requested it, and each approval with whether it
       acknowledges THIS version's high-risk authority delta), the kernel answers PAdmit or the
       reason it refuses. An approval by an actor who proposed or requested the version does not
       count ([pg_admit_no_self_approval]): the pipeline's rule now holds at the gate itself, so a
       caller who writes its own approval into the ledger cannot promote with it.

    What stays outside, on the trusted boundary: reading the chain (a tenant-scoped database
    read), deciding which events count as evidence, and the digest that binds an approval to an
    authority delta ([Ledger.authority_delta_digest/1]); the kernel receives the digest
    COMPARISON as a boolean per approval.

    Where the model and the runtime differ, recorded rather than hidden (GAP-6534): the model's
    [evidence_complete] requires a passing test run; the admission gate does not, and requires a
    recorded version event instead. [pg_admit_refines_fve] states exactly what admission
    guarantees in the model's terms: the approval half of [gate_admits_version] for every
    proposer, plus compile and governance evidence. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Governance.
From MashinGov Require Import FormalVerificationEvolution.
Import ListNotations.

Definition pg_ctx (proposer : string) (explicit : option string) (auto : bool) :=
  mk_approval string proposer explicit auto.

(* ================================================================= *)
(* 1. Who approves (the pipeline)                                      *)
(* ================================================================= *)

Inductive ApproverVerdict :=
  | AVApproved
  | AVAutoApproved
  | AVSelfApproval
  | AVRequiresHuman.

Definition pg_resolve_approver
  (proposer : string) (explicit : option string) (auto : bool) (risk : RiskLevel)
  : ApproverVerdict :=
  match explicit with
  | Some approver => if String.eqb approver proposer then AVSelfApproval else AVApproved
  | None => if andb auto (risk_eqb risk Low) then AVAutoApproved else AVRequiresHuman
  end.

Definition pg_granted (v : ApproverVerdict) : bool :=
  match v with
  | AVApproved | AVAutoApproved => true
  | AVSelfApproval | AVRequiresHuman => false
  end.

(** The pipeline's decision IS the proved model's approval predicate. *)
Theorem pg_resolve_is_fve_approval :
  forall proposer explicit auto risk,
    pg_granted (pg_resolve_approver proposer explicit auto risk) =
    approval_granted string String.eqb (pg_ctx proposer explicit auto) risk.
Proof.
  intros proposer explicit auto risk.
  unfold pg_resolve_approver, pg_ctx, approval_granted. simpl.
  destruct explicit as [approver |].
  - destruct (String.eqb approver proposer); reflexivity.
  - destruct (andb auto (risk_eqb risk Low)); reflexivity.
Qed.

Theorem pg_resolve_no_self_approval :
  forall proposer auto risk,
    pg_resolve_approver proposer (Some proposer) auto risk = AVSelfApproval.
Proof.
  intros proposer auto risk. unfold pg_resolve_approver.
  rewrite String.eqb_refl. reflexivity.
Qed.

(** And so, by the model, a self-approved version is never admitted whatever its evidence. *)
Corollary pg_self_approval_never_admits :
  forall ev proposer auto,
    gate_admits_version string String.eqb ev (pg_ctx proposer (Some proposer) auto) = false.
Proof.
  intros ev proposer auto.
  unfold gate_admits_version, approval_granted, pg_ctx. simpl.
  rewrite String.eqb_refl. simpl. destruct (evidence_complete ev); reflexivity.
Qed.

Theorem pg_resolve_auto_only_low :
  forall proposer auto risk,
    pg_resolve_approver proposer None auto risk = AVAutoApproved -> risk = Low.
Proof.
  intros proposer auto risk H. unfold pg_resolve_approver in H.
  destruct auto; destruct risk; simpl in H; try discriminate; reflexivity.
Qed.

Theorem pg_resolve_distinct_approves :
  forall proposer approver auto risk,
    approver <> proposer -> pg_resolve_approver proposer (Some approver) auto risk = AVApproved.
Proof.
  intros proposer approver auto risk Hne. unfold pg_resolve_approver.
  destruct (String.eqb approver proposer) eqn:E.
  - apply String.eqb_eq in E. contradiction.
  - reflexivity.
Qed.

Theorem pg_resolve_no_approver_no_auto_needs_person :
  forall proposer risk,
    pg_resolve_approver proposer None false risk = AVRequiresHuman.
Proof. intros. reflexivity. Qed.

(* ================================================================= *)
(* 2. Whether a version is admitted (the structural gate)              *)
(* ================================================================= *)

(** What the ledger recorded for the version, as the gate reads it. An approval is its
    approver's id and whether it acknowledges THIS version's high-risk authority delta (the
    acknowledged grade is "high" and its digest equals the digest of the delta in the latest
    passing governance evidence). *)
Record AdmissionFacts := mk_facts {
  af_version    : bool;
  af_compile    : bool;
  af_governance : bool;
  af_risk       : RiskLevel;
  af_proposers  : list string;
  af_approvals  : list (string * bool)
}.

Inductive AdmitVerdict :=
  | PAdmit
  | PEvidenceIncomplete
  | PApprovalMissing
  | PSelfApproval
  | PHighRiskAckMissing.

Definition pg_evidence (f : AdmissionFacts) : bool :=
  andb (af_version f) (andb (af_compile f) (af_governance f)).

(** An approval counts only when its approver neither proposed nor requested the version. *)
Definition pg_independent (proposers : list string) (a : string * bool) : bool :=
  negb (existsb (String.eqb (fst a)) proposers).

(** The approvals that count, in order. A local fixpoint rather than [List.filter], so the
    extraction adds no member to the shared [List] module the WASI kernel library links. *)
Fixpoint pg_counted (proposers : list string) (l : list (string * bool))
  : list (string * bool) :=
  match l with
  | [] => []
  | a :: rest =>
      if pg_independent proposers a then a :: pg_counted proposers rest
      else pg_counted proposers rest
  end.

Lemma pg_counted_In :
  forall proposers l a,
    In a (pg_counted proposers l) <-> In a l /\ pg_independent proposers a = true.
Proof.
  intros proposers l a. induction l as [| b rest IH]; simpl.
  - tauto.
  - destruct (pg_independent proposers b) eqn:Eb; simpl; rewrite IH; split.
    + intros [Hab | [Hin Hind]]; [subst; auto | auto].
    + intros [[Hab | Hin] Hind]; [left; exact Hab | right; auto].
    + intros [Hin Hind]; auto.
    + intros [[Hab | Hin] Hind]; [subst; rewrite Eb in Hind; discriminate | auto].
Qed.

Definition pg_admit (f : AdmissionFacts) : AdmitVerdict :=
  if negb (pg_evidence f) then PEvidenceIncomplete
  else
    match af_approvals f with
    | [] => PApprovalMissing
    | _ =>
        match pg_counted (af_proposers f) (af_approvals f) with
        | [] => PSelfApproval
        | counted =>
            if risk_eqb (af_risk f) High
            then (if existsb snd counted then PAdmit else PHighRiskAckMissing)
            else PAdmit
        end
    end.

Lemma pg_independent_spec :
  forall proposers a,
    pg_independent proposers a = true <-> ~ In (fst a) proposers.
Proof.
  intros proposers a. unfold pg_independent.
  rewrite Bool.negb_true_iff. split.
  - intros H Hin.
    assert (existsb (String.eqb (fst a)) proposers = true) as Hc.
    { apply existsb_exists. exists (fst a). split; [exact Hin | apply String.eqb_refl]. }
    rewrite H in Hc. discriminate.
  - intros Hnin. destruct (existsb (String.eqb (fst a)) proposers) eqn:E; [| reflexivity].
    apply existsb_exists in E. destruct E as [x [Hx Heq]].
    apply String.eqb_eq in Heq. subst x. contradiction.
Qed.

(** Default deny: missing evidence refuses, whatever the approvals. *)
Theorem pg_admit_default_deny :
  forall f, pg_evidence f = false -> pg_admit f = PEvidenceIncomplete.
Proof. intros f H. unfold pg_admit. rewrite H. reflexivity. Qed.

(** Sound on evidence: an admitted version has its version, compile and governance evidence. *)
Theorem pg_admit_sound_evidence :
  forall f, pg_admit f = PAdmit ->
    af_version f = true /\ af_compile f = true /\ af_governance f = true.
Proof.
  intros f H. destruct (pg_evidence f) eqn:E.
  - unfold pg_evidence in E.
    apply Bool.andb_true_iff in E. destruct E as [Hv E].
    apply Bool.andb_true_iff in E. destruct E as [Hc Hg].
    auto.
  - rewrite (pg_admit_default_deny f E) in H. discriminate.
Qed.

(** The counted approvals of an admitted version are not empty. *)
Lemma pg_admit_has_counted :
  forall f, pg_admit f = PAdmit ->
    exists a, In a (af_approvals f) /\ pg_independent (af_proposers f) a = true.
Proof.
  intros f H. unfold pg_admit in H.
  destruct (negb (pg_evidence f)); [discriminate |].
  destruct (af_approvals f) as [| a0 rest] eqn:Ea; [discriminate |].
  rewrite <- Ea in H.
  destruct (pg_counted (af_proposers f) (af_approvals f)) as [| a counted] eqn:Ef;
    [discriminate |].
  exists a.
  assert (In a (pg_counted (af_proposers f) (af_approvals f))) as Hin.
  { rewrite Ef. left. reflexivity. }
  apply pg_counted_In in Hin. rewrite Ea in Hin. exact Hin.
Qed.

(** NO SELF-APPROVAL AT THE GATE: an admitted version carries an approval by an actor who
    neither proposed nor requested it. *)
Theorem pg_admit_no_self_approval :
  forall f, pg_admit f = PAdmit ->
    exists a, In a (af_approvals f) /\ ~ In (fst a) (af_proposers f).
Proof.
  intros f H. destruct (pg_admit_has_counted f H) as [a [Hin Hind]].
  exists a. split; [exact Hin | apply pg_independent_spec; exact Hind].
Qed.

(** And the converse shape: if every approval is by a proposer, the version is refused. *)
Theorem pg_admit_all_by_proposers_refused :
  forall f,
    (forall a, In a (af_approvals f) -> In (fst a) (af_proposers f)) ->
    pg_admit f <> PAdmit.
Proof.
  intros f Hall Hadm.
  destruct (pg_admit_no_self_approval f Hadm) as [a [Hin Hnot]].
  exact (Hnot (Hall a Hin)).
Qed.

(** HIGH RISK NEEDS AN ACKNOWLEDGING, INDEPENDENT APPROVAL (the GAP-1750 authority ceiling). *)
Theorem pg_admit_high_risk_needs_ack :
  forall f, af_risk f = High -> pg_admit f = PAdmit ->
    exists a, In a (af_approvals f) /\ ~ In (fst a) (af_proposers f) /\ snd a = true.
Proof.
  intros f Hr H. unfold pg_admit in H.
  destruct (negb (pg_evidence f)); [discriminate |].
  destruct (af_approvals f) as [| a0 rest] eqn:Ea; [discriminate |].
  rewrite <- Ea in H.
  destruct (pg_counted (af_proposers f) (af_approvals f)) as [| a counted] eqn:Ef;
    [discriminate |].
  rewrite Hr in H. simpl in H.
  destruct (snd a || existsb snd counted)%bool eqn:Eack; [| discriminate].
  apply existsb_exists with (f := snd) (l := a :: counted) in Eack.
  destruct Eack as [x [Hx Hsnd]].
  assert (In x (pg_counted (af_proposers f) (af_approvals f))) as Hin.
  { rewrite Ef. exact Hx. }
  apply pg_counted_In in Hin. destruct Hin as [Hin Hind]. rewrite Ea in Hin.
  exists x. split; [exact Hin |]. split; [apply pg_independent_spec; exact Hind | exact Hsnd].
Qed.

(** No approval at all is its own refusal. *)
Theorem pg_admit_no_approvals :
  forall f, pg_evidence f = true -> af_approvals f = [] -> pg_admit f = PApprovalMissing.
Proof.
  intros f He Ha. unfold pg_admit. rewrite He. simpl. rewrite Ha. reflexivity.
Qed.

(** Complete: evidence, an independent approval, and (for high risk) an independent
    acknowledgment are admitted. *)
Theorem pg_admit_complete :
  forall f,
    pg_evidence f = true ->
    (exists a, In a (af_approvals f) /\ ~ In (fst a) (af_proposers f) /\
               (af_risk f = High -> snd a = true)) ->
    pg_admit f = PAdmit.
Proof.
  intros f He [a [Hin [Hnot Hack]]].
  assert (Hf : In a (pg_counted (af_proposers f) (af_approvals f))).
  { apply pg_counted_In. split; [exact Hin | apply pg_independent_spec; exact Hnot]. }
  unfold pg_admit. rewrite He. simpl.
  remember (af_approvals f) as A eqn:EA.
  destruct A as [| a0 rest].
  { simpl in Hf. contradiction. }
  remember (pg_counted (af_proposers f) (a0 :: rest)) as L eqn:EL.
  destruct L as [| b counted].
  { contradiction. }
  destruct (af_risk f) eqn:Er; try reflexivity.
  assert (existsb snd (b :: counted) = true) as Hex.
  { apply existsb_exists. exists a. split; [exact Hf | apply Hack; reflexivity]. }
  simpl. simpl in Hex. rewrite Hex. reflexivity.
Qed.

(** IN THE MODEL'S TERMS: an admitted version has an approver for whom, against EVERY actor who
    proposed or requested it, [FormalVerificationEvolution.approval_granted] holds, and its
    compile and governance evidence passed. (The model's third evidence conjunct, a passing test
    run, is the recorded difference; see the header.) *)
Theorem pg_admit_refines_fve :
  forall f auto,
    pg_admit f = PAdmit ->
    af_compile f = true /\ af_governance f = true /\
    exists approver,
      In approver (map fst (af_approvals f)) /\
      forall proposer, In proposer (af_proposers f) ->
        approval_granted string String.eqb (pg_ctx proposer (Some approver) auto) (af_risk f)
          = true.
Proof.
  intros f auto H.
  destruct (pg_admit_sound_evidence f H) as [_ [Hc Hg]].
  split; [exact Hc |]. split; [exact Hg |].
  destruct (pg_admit_no_self_approval f H) as [a [Hin Hnot]].
  exists (fst a). split; [apply in_map; exact Hin |].
  intros proposer Hp.
  unfold approval_granted, pg_ctx. simpl.
  destruct (String.eqb (fst a) proposer) eqn:E; [| reflexivity].
  apply String.eqb_eq in E. rewrite E in Hnot. contradiction.
Qed.
