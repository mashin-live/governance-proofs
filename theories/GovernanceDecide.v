(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * GovernanceDecide: the one verdict over every stage's input

    Founder ruling kernel-sole-decider:1 (2026-12-12), step 1 of
    docs/architecture/2026-12-12_ADR_KERNEL_AS_SOLE_DECIDER.md, lane L2690.

    Every governed chain of the runtime (the directive chain, its admission half, the native
    effect chain, the mocked-step chain and the await admission) asks a sequence of stages. Each
    stage answers [NoObjection] or [Object code]; a stage that did not answer is ABSENT. The
    kernel's own family verdicts (consent, agency approval, the budgets) arrive the same way, in
    [di_kernel]. [decide] is the one verdict: the first kernel objection, else the first stage
    objection, else the first REQUIRED stage that is absent, else [Allow].

    The required set is NOT an input. [required_stages chain] is the kernel's own list for each
    chain, so a caller that leaves a stage out (or names a chain the kernel does not know) is
    refused with [Missing], never allowed.

    ** The theorems

    - [decide_allow_iff]: the verdict is [Allow] exactly when no input objects and every required
      stage answered [NoObjection].
    - [decide_refusal_monotone]: adding objections (and required stages) to a refused vector never
      makes it allowed; [decide_objection_refuses]: any objection anywhere refuses.
    - [decide_closed]: a required stage that is absent refuses.
    - [decide_names_refuser], [decide_names_missing]: a refusal names an input that is really in
      the vector (the refusing stage and its code) or a required stage that is really absent, so
      the runtime can report WHICH input refused.

    The slip binds this verdict: [DecisionSlip.issue_decided] issues only when [decide] answers
    [Allow] ([DecisionSlip.slip_only_from_decide]).

    Dependencies: the Coq standard library only. Nothing is admitted and nothing is assumed. *)

From Coq Require Import Bool List String.
Import ListNotations.
Open Scope string_scope.

Definition StageId := string.
Definition ReasonCode := string.

Inductive Objection : Type :=
| NoObjection
| Object (code : ReasonCode).

Record DecisionInputs : Type := mkInputs {
  di_chain : string;                       (* which governed chain asked *)
  di_directive : string;                   (* the hash of the directive decided *)
  di_kernel : list (StageId * Objection);  (* the kernel's own family verdicts, by stage *)
  di_stages : list (StageId * Objection);  (* one entry per stage that answered *)
  di_required : list StageId               (* the stages this chain must hear from *)
}.

Inductive Refusal : Type :=
| ByStage (st : StageId) (code : ReasonCode)
| Missing (st : StageId).

Inductive Verdict : Type :=
| Allow
| Deny (r : Refusal).

(* ================================================================= *)
(* The kernel's required stages, per chain                            *)
(* ================================================================= *)

(** The directive chain's admission half (Interpreter.govern/2, phase 1). *)
Definition directive_admit_stages : list StageId :=
  [ "check_kernel_active"; "check_directive_shape"; "check_air_gap"; "check_cloud_tenant_gate";
    "check_trust_ceiling"; "check_menu"; "check_capability_constraints";
    "check_commitment_grant"; "check_resource_radius"; "check_live_fixture_fence";
    "check_flow"; "check_approval"; "check_denial_history"; "check_consent";
    "check_unprompted"; "check_agency_approval"; "check_governance_evaluators" ].

(** The directive chain's spend half (Interpreter.execute_governed/3, phase 2). *)
Definition directive_spend_stages : list StageId :=
  [ "check_token_budget"; "check_run_cost_budget"; "check_credential_lease";
    "check_spec_hermetic"; "check_economic_stage" ].

(** The native effect chain (Interpreter.govern_native_effect/4). *)
Definition native_stages : list StageId :=
  [ "check_kernel_active"; "check_native_directive_shape"; "check_air_gap";
    "check_cloud_tenant_gate"; "check_trust_ceiling"; "check_platform_access";
    "check_platform_destructive"; "check_host_diagnostics_access"; "check_introspection_access";
    "check_retention_access"; "check_metaprogramming_access"; "check_session_access";
    "check_capability_constraints"; "check_commitment_grant"; "check_resource_radius";
    "check_live_fixture_fence";
    "check_flow"; "check_approval"; "check_consent"; "check_unprompted";
    "check_agency_approval"; "check_governance_evaluators"; "check_run_cost_budget";
    "check_spawn_lineage_depth"; "check_spec_hermetic_native" ].

(** The mocked-step chain (Interpreter.govern_only/4) and the await admission
    (Interpreter.govern_await_admission/3) ask the same eighteen stages. *)
Definition mocked_stages : list StageId :=
  [ "check_kernel_active"; "check_air_gap"; "check_cloud_tenant_gate"; "check_trust_ceiling";
    "check_menu"; "check_capability_constraints"; "check_commitment_grant";
    "check_resource_radius"; "check_live_fixture_fence"; "check_flow"; "check_approval";
    "check_denial_history"; "check_consent"; "check_unprompted"; "check_agency_approval";
    "check_governance_evaluators"; "check_token_budget"; "check_run_cost_budget" ].

(** The stage an unknown chain must hear from: no caller can ever supply it, so an unknown chain
    is refused [Missing], never allowed. *)
Definition unknown_chain_stage : StageId := "unknown_chain".

(** The doors outside the interpreter's chains (lane L2690, the second piece of step 1): each
    decides ONE stage at its own door, and its chain is ["door:" ++ stage]. The list is the
    kernel's, so a door the kernel does not name is an unknown chain (refused [Missing]). *)
Definition door_stages : list StageId :=
  [ "mcp_spawn"; "organization_suspension"; "record_custody";
    "cross_org_ingress"; "observation_grant"; "mandate_admission"; "authority";
    "authority_withdrawal"; "store_schema_migration"; "prompt_derivation";
    "promotion_gate"; "platform_actor"; "session_state"; "sense_late"; "sense_skipped";
    "dimension_radius"; "model_selection";
    "approver_refused"; "stale_answer"; "ask_unanswered"; "await_resume";
    "plan_admission"; "input_admission" ].

Definition door_chain (s : StageId) : string := "door:" ++ s.

Fixpoint door_of (chain : string) (ds : list StageId) : option StageId :=
  match ds with
  | [] => None
  | s :: t => if String.eqb chain (door_chain s) then Some s else door_of chain t
  end.

Definition required_stages (chain : string) : list StageId :=
  if String.eqb chain "directive" then directive_admit_stages ++ directive_spend_stages
  else if String.eqb chain "directive_admit" then directive_admit_stages
  else if String.eqb chain "native" then native_stages
  else if String.eqb chain "mocked" then mocked_stages
  else if String.eqb chain "await" then mocked_stages
  else if String.eqb chain "door_index" then door_stages
  else match door_of chain door_stages with
       | Some s => [s]
       | None => [unknown_chain_stage]
       end.

(** The inputs for a chain: the required set is the kernel's, never the caller's. *)
Definition inputs_for (chain directive : string) (kernel stages : list (StageId * Objection))
    : DecisionInputs :=
  mkInputs chain directive kernel stages (required_stages chain).

(* ================================================================= *)
(* The verdict                                                        *)
(* ================================================================= *)

Fixpoint first_objection (l : list (StageId * Objection)) : option (StageId * ReasonCode) :=
  match l with
  | [] => None
  | (s, Object c) :: _ => Some (s, c)
  | (_, NoObjection) :: t => first_objection t
  end.

Fixpoint lookup (s : StageId) (l : list (StageId * Objection)) : option Objection :=
  match l with
  | [] => None
  | (s', o) :: t => if String.eqb s s' then Some o else lookup s t
  end.

Fixpoint first_missing (req : list StageId) (l : list (StageId * Objection)) : option StageId :=
  match req with
  | [] => None
  | s :: t => match lookup s l with None => Some s | Some _ => first_missing t l end
  end.

Definition answers (i : DecisionInputs) : list (StageId * Objection) :=
  di_kernel i ++ di_stages i.

(** THE VERDICT. Kernel objection first, then the first stage objection in the chain's order,
    then the first required stage that is absent; only then [Allow]. *)
Definition decide (i : DecisionInputs) : Verdict :=
  match first_objection (di_kernel i) with
  | Some (s, c) => Deny (ByStage s c)
  | None =>
    match first_objection (di_stages i) with
    | Some (s, c) => Deny (ByStage s c)
    | None =>
      match first_missing (di_required i) (answers i) with
      | Some s => Deny (Missing s)
      | None => Allow
      end
    end
  end.

(* ================================================================= *)
(* Lemmas                                                             *)
(* ================================================================= *)

(** No input in [l] objects. *)
Definition clear (l : list (StageId * Objection)) : Prop :=
  forall s c, ~ In (s, Object c) l.

Lemma first_objection_none_iff : forall l, first_objection l = None <-> clear l.
Proof.
  induction l as [|[s o] t IH]; simpl.
  - split; [intros _ s c H; exact H | reflexivity].
  - destruct o as [|c].
    + rewrite IH. split.
      * intros H s' c' [E|E]; [discriminate E | exact (H s' c' E)].
      * intros H s' c' E. exact (H s' c' (or_intror E)).
    + split; [discriminate|]. intros H. exfalso. exact (H s c (or_introl eq_refl)).
Qed.

Lemma first_objection_some_in : forall l s c,
  first_objection l = Some (s, c) -> In (s, Object c) l.
Proof.
  induction l as [|[s' o] t IH]; simpl; intros s c H; [discriminate|].
  destruct o as [|c'].
  - right. exact (IH _ _ H).
  - inversion H; subst. left. reflexivity.
Qed.

Lemma lookup_some_in : forall l s o, lookup s l = Some o -> In (s, o) l.
Proof.
  induction l as [|[s' o'] t IH]; simpl; intros s o H; [discriminate|].
  destruct (String.eqb s s') eqn:E.
  - apply String.eqb_eq in E. inversion H; subst. left. reflexivity.
  - right. exact (IH _ _ H).
Qed.

Lemma lookup_none_not_in : forall l s o, lookup s l = None -> ~ In (s, o) l.
Proof.
  induction l as [|[s' o'] t IH]; simpl; intros s o H Hin; [exact Hin|].
  destruct (String.eqb s s') eqn:E; [discriminate|].
  destruct Hin as [Heq|Hin].
  - inversion Heq; subst. rewrite String.eqb_refl in E. discriminate.
  - exact (IH _ _ H Hin).
Qed.

Lemma lookup_in_some : forall l s o, In (s, o) l -> exists o', lookup s l = Some o'.
Proof.
  intros l s o Hin. destruct (lookup s l) as [o'|] eqn:E; [exists o'; reflexivity|].
  exfalso. exact (lookup_none_not_in _ _ _ E Hin).
Qed.

Lemma first_missing_none_iff : forall req l,
  first_missing req l = None <-> forall s, In s req -> lookup s l <> None.
Proof.
  induction req as [|r t IH]; simpl; intros l.
  - split; [intros _ s [] | reflexivity].
  - destruct (lookup r l) eqn:E.
    + rewrite IH. split.
      * intros H s [Hs|Hs]; [subst; rewrite E; discriminate | exact (H s Hs)].
      * intros H s Hs. exact (H s (or_intror Hs)).
    + split; [discriminate|]. intros H. exfalso. exact (H r (or_introl eq_refl) E).
Qed.

Lemma first_missing_some : forall req l s,
  first_missing req l = Some s -> In s req /\ lookup s l = None.
Proof.
  induction req as [|r t IH]; simpl; intros l s H; [discriminate|].
  destruct (lookup r l) eqn:E.
  - destruct (IH _ _ H) as [Hin Hl]. split; [right; exact Hin | exact Hl].
  - inversion H; subst. split; [left; reflexivity | exact E].
Qed.

Lemma clear_app : forall a b, clear (a ++ b) <-> clear a /\ clear b.
Proof.
  intros a b. split.
  - intros H. split; intros s c Hin; apply (H s c); apply in_or_app; [left|right]; exact Hin.
  - intros [Ha Hb] s c Hin. apply in_app_or in Hin. destruct Hin as [Hin|Hin];
      [exact (Ha s c Hin) | exact (Hb s c Hin)].
Qed.

Lemma clear_lookup : forall l s o, clear l -> lookup s l = Some o -> o = NoObjection.
Proof.
  intros l s o Hc Hl. apply lookup_some_in in Hl.
  destruct o as [|c]; [reflexivity|]. exfalso. exact (Hc s c Hl).
Qed.

(* ================================================================= *)
(* The theorems                                                       *)
(* ================================================================= *)

(** THE ONE THEOREM. The verdict is [Allow] exactly when the kernel's own verdicts and every stage
    raise no objection and every required stage answered [NoObjection]. *)
Theorem decide_allow_iff : forall i,
  decide i = Allow <->
  clear (di_kernel i) /\ clear (di_stages i) /\
  forall s, In s (di_required i) -> lookup s (answers i) = Some NoObjection.
Proof.
  intros i. unfold decide. split.
  - destruct (first_objection (di_kernel i)) as [[s c]|] eqn:Hk; [discriminate|].
    destruct (first_objection (di_stages i)) as [[s c]|] eqn:Hs; [discriminate|].
    destruct (first_missing (di_required i) (answers i)) as [s|] eqn:Hm; [discriminate|].
    intros _.
    apply first_objection_none_iff in Hk. apply first_objection_none_iff in Hs.
    split; [exact Hk|]. split; [exact Hs|].
    intros s Hin. apply first_missing_none_iff with (s := s) in Hm; [|exact Hin].
    destruct (lookup s (answers i)) as [o|] eqn:E; [|contradiction].
    f_equal. apply (clear_lookup (answers i) s); [apply clear_app; split; assumption | exact E].
  - intros [Hk [Hs Hr]].
    apply first_objection_none_iff in Hk. apply first_objection_none_iff in Hs.
    rewrite Hk, Hs.
    assert (Hm : first_missing (di_required i) (answers i) = None).
    { apply first_missing_none_iff. intros s Hin. rewrite (Hr s Hin). discriminate. }
    rewrite Hm. reflexivity.
Qed.

(** Any objection, from the kernel or from any stage, refuses. *)
Theorem decide_objection_refuses : forall i s c,
  In (s, Object c) (answers i) -> decide i <> Allow.
Proof.
  intros i s c Hin Ha. apply decide_allow_iff in Ha. destruct Ha as [Hk [Hs _]].
  assert (Hc : clear (answers i)) by (apply clear_app; split; assumption).
  exact (Hc s c Hin).
Qed.

(** [j] refines [i]: [j] hears from at least the stages [i] must hear from, carries every answer
    [i] carries, and every answer it adds is an objection. *)
Definition refines (j i : DecisionInputs) : Prop :=
  (forall s, In s (di_required i) -> In s (di_required j)) /\
  (forall p, In p (answers i) -> In p (answers j)) /\
  (forall s o, In (s, o) (answers j) -> In (s, o) (answers i) \/ exists c, o = Object c).

(** MONOTONE IN REFUSAL. Further objections never turn a refusal into an allow. *)
Theorem decide_refusal_monotone : forall i j,
  refines j i -> decide i <> Allow -> decide j <> Allow.
Proof.
  intros i j [Hreq [Hsub Hadd]] Hi Hj. apply Hi.
  apply decide_allow_iff in Hj. destruct Hj as [Hjk [Hjs Hjr]].
  assert (Hjc : clear (answers j)) by (apply clear_app; split; assumption).
  assert (Hic : clear (answers i)).
  { intros s c Hin. exact (Hjc s c (Hsub _ Hin)). }
  apply clear_app in Hic. destruct Hic as [Hik His].
  apply decide_allow_iff. split; [exact Hik|]. split; [exact His|].
  intros s Hin. pose proof (Hjr s (Hreq s Hin)) as Hl. apply lookup_some_in in Hl.
  destruct (Hadd _ _ Hl) as [Hi'|[c Hc]]; [|discriminate].
  destruct (lookup_in_some _ _ _ Hi') as [o Ho]. rewrite Ho.
  f_equal. apply (clear_lookup (answers i) s); [apply clear_app; split; assumption | exact Ho].
Qed.

(** CLOSED. A required stage that did not answer refuses. *)
Theorem decide_closed : forall i s,
  In s (di_required i) -> lookup s (answers i) = None -> decide i <> Allow.
Proof.
  intros i s Hin Hl Ha. apply decide_allow_iff in Ha. destruct Ha as [_ [_ Hr]].
  rewrite (Hr s Hin) in Hl. discriminate.
Qed.

(** WHICH INPUT REFUSED. A stage refusal names an objection that is in the vector. *)
Theorem decide_names_refuser : forall i st c,
  decide i = Deny (ByStage st c) -> In (st, Object c) (answers i).
Proof.
  intros i st c. unfold decide, answers.
  destruct (first_objection (di_kernel i)) as [[s c']|] eqn:Hk.
  - intros H. inversion H; subst. apply in_or_app. left. exact (first_objection_some_in _ _ _ Hk).
  - destruct (first_objection (di_stages i)) as [[s c']|] eqn:Hs.
    + intros H. inversion H; subst. apply in_or_app. right.
      exact (first_objection_some_in _ _ _ Hs).
    + destruct (first_missing _ _); intros H; discriminate.
Qed.

(** A missing-input refusal names a required stage that really is absent. *)
Theorem decide_names_missing : forall i st,
  decide i = Deny (Missing st) -> In st (di_required i) /\ lookup st (answers i) = None.
Proof.
  intros i st. unfold decide.
  destruct (first_objection (di_kernel i)) as [[s c']|]; [intros H; discriminate|].
  destruct (first_objection (di_stages i)) as [[s c']|]; [intros H; discriminate|].
  destruct (first_missing (di_required i) (answers i)) as [s|] eqn:Hm; [|discriminate].
  intros H. inversion H; subst. exact (first_missing_some _ _ _ Hm).
Qed.

(** The required set is the kernel's: an unknown chain can never be allowed. *)
Theorem decide_unknown_chain_refuses : forall chain directive kernel stages,
  required_stages chain = [unknown_chain_stage] ->
  lookup unknown_chain_stage (kernel ++ stages) = None ->
  decide (inputs_for chain directive kernel stages) <> Allow.
Proof.
  intros chain directive kernel stages Hreq Hl.
  apply (decide_closed _ unknown_chain_stage); simpl; [rewrite Hreq; left; reflexivity | exact Hl].
Qed.

(** A chain's verdict is [Allow] only if every stage the KERNEL requires for it answered. *)
Theorem decide_chain_allow_requires : forall chain directive kernel stages s,
  decide (inputs_for chain directive kernel stages) = Allow ->
  In s (required_stages chain) -> lookup s (kernel ++ stages) = Some NoObjection.
Proof.
  intros chain directive kernel stages s Ha Hin. apply decide_allow_iff in Ha.
  destruct Ha as [_ [_ Hr]]. exact (Hr s Hin).
Qed.

(** Every door's chain requires exactly that door's stage. *)
Theorem door_chains_require_their_stage :
  Forall (fun s => required_stages (door_chain s) = [s]) door_stages.
Proof. vm_compute. repeat constructor. Qed.

(** A door's verdict is [Allow] only if the door's own stage answered [NoObjection]. *)
Theorem door_allow_requires_its_stage : forall s directive kernel stages,
  In s door_stages ->
  decide (inputs_for (door_chain s) directive kernel stages) = Allow ->
  lookup s (kernel ++ stages) = Some NoObjection.
Proof.
  intros s directive kernel stages Hin Ha.
  apply (decide_chain_allow_requires _ _ _ _ s Ha).
  pose proof door_chains_require_their_stage as Hf. rewrite Forall_forall in Hf.
  rewrite (Hf s Hin). left. reflexivity.
Qed.
