(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * GoalVocab: the standing-goal vocabulary and its three decisions (standing-goals:1 to :8)

    Founder rulings standing-goals:1 to :8, 2026-10-27, all (a), and the five platform
    guarantees of docs/architecture/2026-10-25_ADR_STANDING_GOALS_AS_MACHINES.md ("What must be
    platform, not machines"). The registry, the checks, the loop and progress are machines
    (the @mashin/goals machines). What an agent could skip, forge or argue past is decided here:

    - [gr_decide], RUN ADMISSION (guarantee 4, standing-goals:8, "no hidden goals"): a run of a
      machine that is a registered goal's agent is admitted only when it names (by its instance
      key) a registered goal whose agent it is and whose status is open. An agent run that names
      none is refused; so is one naming an unknown goal, another agent's goal, or a goal that is
      met, abandoned, escalated or stopped (guarantee 5: a stopped goal admits no run).
    - [gr_role], WHICH RUNS ARE AGENT INSTANCES (standing-goals:9 (b), 2026-10-28): a registered
      goal's agent; and an unattended run (a schedule, a sense, a webhook, no person present) of
      any machine that declares `has agency` and inherits no goal from its caller, which must name
      an open registered goal or is refused ([RVRefusedUnattendedAgency]). Attended runs, runs of
      machines that declare no agency, and callees serving their caller's goal keep the role the
      registry alone gives.
    - [ga_decide], THE SELF-MODIFICATION WALL (guarantee 3): the acts that change a goal
      (declare, decide, abandon, widen, promote_check) refuse any acting run that serves a goal
      (the goal's own agent, its callees, or another goal's agent), and need a person (the owner,
      except declare, which makes its declarer the owner). Stop needs a person and no agent. The
      bookkeeping acts (close as met, escalate, propose, measure) are the goal's own agent's or a
      person's, never another goal's agent's.
    - [gg_decide], APPROVAL BY EFFECT CLASS (guarantee 2): the goal's trust rule for a capability
      class is an input to admission. A class the policy gates is gated whatever the agent's
      author declared; [always] asks every time.

    - [gw_decide], UNATTENDED PURSUIT (standing-goals:2 (a)): a run no person is present for is
      admitted only under the goal's unattended grant (a pinned check at declaration; withdrawn by
      a stop).

    The budget ceiling (guarantee 1) needs no table: it is BudgetAdmission's [effective_limit]
    with the goal's remaining ceiling as one more contributor.

    The tag lists and the decision TABLES are written as literals
    and pinned equal, BY COMPUTATION, to the tag functions and to the decisions over every input.
    MashinCore.Kore.ExtractedVocab decodes them from the extraction (extracted/GoalVocab.ml, a
    module no NIF or WASI library links) and MashinCore.Governance.StandingGoal decides with the
    tables, so the runtime's verdict is the graph of the proved function.

    HELD from the public proofs repository (public_scope.txt, hold-id
    standing-goals-pending-filing): standing-goals-patent:1 recommends a disclosure hold on these
    mechanisms until P40 is filed.

    Dependencies: none (Coq String, List, Bool). *)

From Coq Require Import String List Bool.
Import ListNotations.
Open Scope string_scope.

(* ================================================================= *)
(* Goal status                                                         *)
(* ================================================================= *)

Inductive GStatus := GOpen | GMet | GAbandoned | GEscalated | GStopped.

Definition status_tag (s : GStatus) : string :=
  match s with
  | GOpen => "open"
  | GMet => "met"
  | GAbandoned => "abandoned"
  | GEscalated => "escalated"
  | GStopped => "stopped"
  end.

Definition all_statuses : list GStatus := [GOpen; GMet; GAbandoned; GEscalated; GStopped].

Definition goal_status_tags : list string := ["open"; "met"; "abandoned"; "escalated"; "stopped"].

Theorem all_statuses_complete : forall s, In s all_statuses.
Proof. destruct s; simpl; auto 6. Qed.

Theorem goal_status_tags_are_the_tags : goal_status_tags = map status_tag all_statuses.
Proof. reflexivity. Qed.

Theorem status_tag_injective : forall a b, status_tag a = status_tag b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

(* ================================================================= *)
(* 1. Run admission (no hidden goals; a stopped goal runs nothing)     *)
(* ================================================================= *)

(** The run's role: a registered goal's agent; an unattended run of a machine that declares
    `has agency` and that no goal names (standing-goals:9 (b), 2026-10-28: such a run must name a
    registered goal or is refused); or neither. [gr_role] below derives it. *)
Inductive RunRole := RAgent | RNotAgent | RUnattendedAgency.

Definition role_tag (r : RunRole) : string :=
  match r with
  | RAgent => "agent"
  | RNotAgent => "not_agent"
  | RUnattendedAgency => "unattended_agency"
  end.

Definition all_roles : list RunRole := [RAgent; RNotAgent; RUnattendedAgency].
Definition goal_role_tags : list string := ["agent"; "not_agent"; "unattended_agency"].

Theorem all_roles_complete : forall r, In r all_roles.
Proof. destruct r; simpl; auto. Qed.

Theorem goal_role_tags_are_the_tags : goal_role_tags = map role_tag all_roles.
Proof. reflexivity. Qed.

(** What the run names, as the record finds it: no goal; a goal id the registry does not hold;
    a registered goal whose agent is another machine; or this machine's goal, in a status. *)
Inductive Named := NNone | NUnknown | NOtherAgent | NStatus (s : GStatus).

Definition named_tag (n : Named) : string :=
  match n with
  | NNone => "none"
  | NUnknown => "unknown"
  | NOtherAgent => "other_agent"
  | NStatus s => status_tag s
  end.

Definition all_named : list Named := NNone :: NUnknown :: NOtherAgent :: map NStatus all_statuses.

Definition goal_named_tags : list string :=
  ["none"; "unknown"; "other_agent"; "open"; "met"; "abandoned"; "escalated"; "stopped"].

Theorem all_named_complete : forall n, In n all_named.
Proof.
  destruct n as [| | | s]; simpl; auto.
  right; right; right. destruct s; simpl; auto 6.
Qed.

Theorem goal_named_tags_are_the_tags : goal_named_tags = map named_tag all_named.
Proof. reflexivity. Qed.

Theorem named_tag_injective : forall a b, named_tag a = named_tag b -> a = b.
Proof.
  destruct a as [| | | x]; destruct b as [| | | y]; simpl; try congruence;
    try (destruct x; simpl; discriminate); try (destruct y; simpl; discriminate).
  destruct x; destruct y; simpl; congruence.
Qed.

Inductive RunVerdict :=
  | RVAdmitted          (* an agent run naming its own open goal *)
  | RVUnbound           (* not an agent, naming no goal: nothing to check *)
  | RVRefusedNoGoal
  | RVRefusedUnknownGoal
  | RVRefusedNotItsAgent
  | RVRefusedNotOpen
  | RVRefusedUnattendedAgency  (* an unattended has-agency run naming no goal (standing-goals:9) *).

Definition run_verdict_tag (v : RunVerdict) : string :=
  match v with
  | RVAdmitted => "admitted"
  | RVUnbound => "unbound"
  | RVRefusedNoGoal => "refused_no_goal"
  | RVRefusedUnknownGoal => "refused_unknown_goal"
  | RVRefusedNotItsAgent => "refused_not_its_agent"
  | RVRefusedNotOpen => "refused_not_open"
  | RVRefusedUnattendedAgency => "refused_unattended_agency"
  end.

Definition all_run_verdicts : list RunVerdict :=
  [RVAdmitted; RVUnbound; RVRefusedNoGoal; RVRefusedUnknownGoal; RVRefusedNotItsAgent;
   RVRefusedNotOpen; RVRefusedUnattendedAgency].

Definition goal_run_verdict_tags : list string :=
  ["admitted"; "unbound"; "refused_no_goal"; "refused_unknown_goal"; "refused_not_its_agent";
   "refused_not_open"; "refused_unattended_agency"].

Theorem all_run_verdicts_complete : forall v, In v all_run_verdicts.
Proof. destruct v; simpl; auto 8. Qed.

Theorem goal_run_verdict_tags_are_the_tags :
  goal_run_verdict_tags = map run_verdict_tag all_run_verdicts.
Proof. reflexivity. Qed.

Theorem run_verdict_tag_injective : forall a b, run_verdict_tag a = run_verdict_tag b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

(** THE RUN DECISION. *)
Definition gr_decide (r : RunRole) (n : Named) : RunVerdict :=
  match n with
  | NNone =>
      match r with
      | RAgent => RVRefusedNoGoal
      | RUnattendedAgency => RVRefusedUnattendedAgency
      | RNotAgent => RVUnbound
      end
  | NUnknown => RVRefusedUnknownGoal
  | NOtherAgent => RVRefusedNotItsAgent
  | NStatus GOpen => RVAdmitted
  | NStatus _ => RVRefusedNotOpen
  end.

Definition run_admits (v : RunVerdict) : bool :=
  match v with RVAdmitted | RVUnbound => true | _ => false end.

(** THE ROLE DERIVATION (standing-goals:9 (b)). What the runtime reads from the record and the
    run: is the machine a registered goal's agent; does its definition declare `has agency`; is a
    person present (the attendance of [gw_decide]: an unattended run is one a schedule, a sense
    or a webhook started with no person taking a turn, and a call from an attended run is
    attended); does the run inherit a goal from the run that called it. A registered agent is an
    agent whatever else holds. An unattended has-agency run that inherits no goal is an agent
    instance too, and must name a goal; every other run is not an agent, exactly as before. *)
Inductive Registered := GRegistered | GUnregistered.
Definition registered_tag (g : Registered) : string :=
  match g with GRegistered => "registered" | GUnregistered => "unregistered" end.
Definition all_registered : list Registered := [GRegistered; GUnregistered].
Definition goal_registered_tags : list string := ["registered"; "unregistered"].

Theorem goal_registered_tags_are_the_tags : goal_registered_tags = map registered_tag all_registered.
Proof. reflexivity. Qed.

Inductive Agency := AHasAgency | ANoAgency.
Definition agency_tag (a : Agency) : string :=
  match a with AHasAgency => "has_agency" | ANoAgency => "no_agency" end.
Definition all_agencies : list Agency := [AHasAgency; ANoAgency].
Definition goal_agency_tags : list string := ["has_agency"; "no_agency"].

Theorem goal_agency_tags_are_the_tags : goal_agency_tags = map agency_tag all_agencies.
Proof. reflexivity. Qed.

Inductive Inherited := IInheritsGoal | IInheritsNone.
Definition inherited_tag (i : Inherited) : string :=
  match i with IInheritsGoal => "inherits_goal" | IInheritsNone => "inherits_none" end.
Definition all_inherited : list Inherited := [IInheritsGoal; IInheritsNone].
Definition goal_inherited_tags : list string := ["inherits_goal"; "inherits_none"].

Theorem goal_inherited_tags_are_the_tags : goal_inherited_tags = map inherited_tag all_inherited.
Proof. reflexivity. Qed.

(* ================================================================= *)
(* 2. The self-modification wall                                       *)
(* ================================================================= *)

Inductive GAct :=
  | ADeclare | ADecide | AAbandon | AWiden | APromoteCheck
  | AStop | ACloseMet | AEscalate | APropose | AMeasure | ARead.

Definition act_tag (a : GAct) : string :=
  match a with
  | ADeclare => "declare"
  | ADecide => "decide"
  | AAbandon => "abandon"
  | AWiden => "widen"
  | APromoteCheck => "promote_check"
  | AStop => "stop"
  | ACloseMet => "close_met"
  | AEscalate => "escalate"
  | APropose => "propose"
  | AMeasure => "measure"
  | ARead => "read"
  end.

Definition all_acts : list GAct :=
  [ADeclare; ADecide; AAbandon; AWiden; APromoteCheck; AStop; ACloseMet; AEscalate; APropose;
   AMeasure; ARead].

Definition goal_act_tags : list string :=
  ["declare"; "decide"; "abandon"; "widen"; "promote_check"; "stop"; "close_met"; "escalate";
   "propose"; "measure"; "read"].

Theorem all_acts_complete : forall a, In a all_acts.
Proof. destruct a; simpl; auto 12. Qed.

Theorem goal_act_tags_are_the_tags : goal_act_tags = map act_tag all_acts.
Proof. reflexivity. Qed.

Theorem act_tag_injective : forall a b, act_tag a = act_tag b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

(** The acts behind the wall: each changes what the goal is, what done means, what it may
    spend, or whether it is pursued. *)
Definition walled (a : GAct) : bool :=
  match a with
  | ADeclare | ADecide | AAbandon | AWiden | APromoteCheck => true
  | _ => false
  end.

(** Who asks, as the door or the run's identity derives it: the goal's owner (a person), another
    person of the organization, or no person at all (a machine, a schedule, the system). *)
Inductive Principal := POwner | PMember | PNoPerson.

Definition principal_tag (p : Principal) : string :=
  match p with POwner => "owner" | PMember => "member" | PNoPerson => "no_person" end.

Definition all_principals : list Principal := [POwner; PMember; PNoPerson].
Definition goal_principal_tags : list string := ["owner"; "member"; "no_person"].

Theorem all_principals_complete : forall p, In p all_principals.
Proof. destruct p; simpl; auto. Qed.

Theorem goal_principal_tags_are_the_tags : goal_principal_tags = map principal_tag all_principals.
Proof. reflexivity. Qed.

(** Which goal the ACTING RUN serves: the goal id carried on it, inherited by every callee. *)
Inductive Served := SNoGoal | SThisGoal | SOtherGoal.

Definition served_tag (s : Served) : string :=
  match s with SNoGoal => "no_goal" | SThisGoal => "this_goal" | SOtherGoal => "other_goal" end.

Definition all_served : list Served := [SNoGoal; SThisGoal; SOtherGoal].
Definition goal_served_tags : list string := ["no_goal"; "this_goal"; "other_goal"].

Theorem all_served_complete : forall s, In s all_served.
Proof. destruct s; simpl; auto. Qed.

Theorem goal_served_tags_are_the_tags : goal_served_tags = map served_tag all_served.
Proof. reflexivity. Qed.

Inductive ActVerdict :=
  | AVAdmitted
  | AVRefusedSelfModification
  | AVRefusedAgentPrincipal
  | AVRefusedNotOwner
  | AVRefusedNotPerson.

Definition act_verdict_tag (v : ActVerdict) : string :=
  match v with
  | AVAdmitted => "admitted"
  | AVRefusedSelfModification => "refused_self_modification"
  | AVRefusedAgentPrincipal => "refused_agent_principal"
  | AVRefusedNotOwner => "refused_not_owner"
  | AVRefusedNotPerson => "refused_not_person"
  end.

Definition all_act_verdicts : list ActVerdict :=
  [AVAdmitted; AVRefusedSelfModification; AVRefusedAgentPrincipal; AVRefusedNotOwner;
   AVRefusedNotPerson].

Definition goal_act_verdict_tags : list string :=
  ["admitted"; "refused_self_modification"; "refused_agent_principal"; "refused_not_owner";
   "refused_not_person"].

Theorem all_act_verdicts_complete : forall v, In v all_act_verdicts.
Proof. destruct v; simpl; auto 6. Qed.

Theorem goal_act_verdict_tags_are_the_tags :
  goal_act_verdict_tags = map act_verdict_tag all_act_verdicts.
Proof. reflexivity. Qed.

Theorem act_verdict_tag_injective : forall a b, act_verdict_tag a = act_verdict_tag b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

Definition is_person (p : Principal) : bool :=
  match p with PNoPerson => false | _ => true end.

(** THE WALL. *)
Definition ga_decide (a : GAct) (p : Principal) (s : Served) : ActVerdict :=
  if walled a then
    match s with
    | SThisGoal => AVRefusedSelfModification
    | SOtherGoal => AVRefusedAgentPrincipal
    | SNoGoal =>
        match a, p with
        | _, PNoPerson => AVRefusedNotPerson
        | ADeclare, _ => AVAdmitted
        | _, POwner => AVAdmitted
        | _, PMember => AVRefusedNotOwner
        end
    end
  else
    match a with
    | ARead => AVAdmitted
    | AStop =>
        match s with
        | SNoGoal => if is_person p then AVAdmitted else AVRefusedNotPerson
        | _ => AVRefusedAgentPrincipal
        end
    | _ =>
        match s with
        | SThisGoal => AVAdmitted
        | SOtherGoal => AVRefusedAgentPrincipal
        | SNoGoal => if is_person p then AVAdmitted else AVRefusedNotPerson
        end
    end.

(* ================================================================= *)
(* 3. Approval by effect class                                         *)
(* ================================================================= *)

(** The goal's trust rule for one capability class: used freely, used with a person's approval,
    or approved afresh every time (the always-ask rung). *)
Inductive TrustRule := TFree | TApproval | TAlways.

Definition rule_tag (r : TrustRule) : string :=
  match r with TFree => "free" | TApproval => "approval" | TAlways => "always" end.

Definition all_rules : list TrustRule := [TFree; TApproval; TAlways].
Definition goal_rule_tags : list string := ["free"; "approval"; "always"].

Theorem all_rules_complete : forall r, In r all_rules.
Proof. destruct r; simpl; auto. Qed.

Theorem goal_rule_tags_are_the_tags : goal_rule_tags = map rule_tag all_rules.
Proof. reflexivity. Qed.

(** Did the agent's own author already gate the class (`requires approval for`)? *)
Inductive Declared := DGated | DUngated.

Definition declared_tag (d : Declared) : string :=
  match d with DGated => "declared_gated" | DUngated => "declared_ungated" end.

Definition all_declared : list Declared := [DGated; DUngated].
Definition goal_declared_tags : list string := ["declared_gated"; "declared_ungated"].

Theorem all_declared_complete : forall d, In d all_declared.
Proof. destruct d; simpl; auto. Qed.

Theorem goal_declared_tags_are_the_tags : goal_declared_tags = map declared_tag all_declared.
Proof. reflexivity. Qed.

Inductive GateVerdict := GVUngated | GVGated | GVGatedAlways.

Definition gate_verdict_tag (v : GateVerdict) : string :=
  match v with GVUngated => "ungated" | GVGated => "gated" | GVGatedAlways => "gated_always" end.

Definition all_gate_verdicts : list GateVerdict := [GVUngated; GVGated; GVGatedAlways].
Definition goal_gate_verdict_tags : list string := ["ungated"; "gated"; "gated_always"].

Theorem all_gate_verdicts_complete : forall v, In v all_gate_verdicts.
Proof. destruct v; simpl; auto. Qed.

Theorem goal_gate_verdict_tags_are_the_tags :
  goal_gate_verdict_tags = map gate_verdict_tag all_gate_verdicts.
Proof. reflexivity. Qed.

(** THE GATE: the policy's rule, joined with the author's declaration; never narrower than
    either. *)
Definition gg_decide (r : TrustRule) (d : Declared) : GateVerdict :=
  match r with
  | TAlways => GVGatedAlways
  | TApproval => GVGated
  | TFree => match d with DGated => GVGated | DUngated => GVUngated end
  end.

(* ================================================================= *)
(* The tables                                                          *)
(* ================================================================= *)

Definition goal_record_tag : string := "goal_standing".

Definition run_inputs : list (RunRole * Named) :=
  flat_map (fun r => map (fun n => (r, n)) all_named) all_roles.

Theorem run_inputs_complete : forall r n, In (r, n) run_inputs.
Proof.
  intros r n. unfold run_inputs. apply in_flat_map. exists r.
  split; [apply all_roles_complete | apply in_map; apply all_named_complete].
Qed.

Definition run_row (i : RunRole * Named) : string :=
  match i with
  | (r, n) => role_tag r ++ "|" ++ named_tag n ++ "=" ++ run_verdict_tag (gr_decide r n)
  end.

Definition goal_run_decision_table : list string :=
  [ "agent|none=refused_no_goal";
    "agent|unknown=refused_unknown_goal";
    "agent|other_agent=refused_not_its_agent";
    "agent|open=admitted";
    "agent|met=refused_not_open";
    "agent|abandoned=refused_not_open";
    "agent|escalated=refused_not_open";
    "agent|stopped=refused_not_open";
    "not_agent|none=unbound";
    "not_agent|unknown=refused_unknown_goal";
    "not_agent|other_agent=refused_not_its_agent";
    "not_agent|open=admitted";
    "not_agent|met=refused_not_open";
    "not_agent|abandoned=refused_not_open";
    "not_agent|escalated=refused_not_open";
    "not_agent|stopped=refused_not_open";
    "unattended_agency|none=refused_unattended_agency";
    "unattended_agency|unknown=refused_unknown_goal";
    "unattended_agency|other_agent=refused_not_its_agent";
    "unattended_agency|open=admitted";
    "unattended_agency|met=refused_not_open";
    "unattended_agency|abandoned=refused_not_open";
    "unattended_agency|escalated=refused_not_open";
    "unattended_agency|stopped=refused_not_open" ].

Theorem goal_run_decision_table_is_the_decision :
  goal_run_decision_table = map run_row run_inputs.
Proof. vm_compute. reflexivity. Qed.

Definition act_inputs : list (GAct * Principal * Served) :=
  flat_map (fun a => flat_map (fun p => map (fun s => (a, p, s)) all_served) all_principals)
    all_acts.

Theorem act_inputs_complete : forall a p s, In (a, p, s) act_inputs.
Proof.
  intros a p s. unfold act_inputs.
  apply in_flat_map. exists a. split; [apply all_acts_complete |].
  apply in_flat_map. exists p. split; [apply all_principals_complete |].
  apply in_map. apply all_served_complete.
Qed.

Definition act_row (i : GAct * Principal * Served) : string :=
  match i with
  | (a, p, s) =>
      act_tag a ++ "|" ++ principal_tag p ++ "|" ++ served_tag s ++ "="
        ++ act_verdict_tag (ga_decide a p s)
  end.

Definition goal_act_decision_table : list string :=
  [ "declare|owner|no_goal=admitted";
    "declare|owner|this_goal=refused_self_modification";
    "declare|owner|other_goal=refused_agent_principal";
    "declare|member|no_goal=admitted";
    "declare|member|this_goal=refused_self_modification";
    "declare|member|other_goal=refused_agent_principal";
    "declare|no_person|no_goal=refused_not_person";
    "declare|no_person|this_goal=refused_self_modification";
    "declare|no_person|other_goal=refused_agent_principal";
    "decide|owner|no_goal=admitted";
    "decide|owner|this_goal=refused_self_modification";
    "decide|owner|other_goal=refused_agent_principal";
    "decide|member|no_goal=refused_not_owner";
    "decide|member|this_goal=refused_self_modification";
    "decide|member|other_goal=refused_agent_principal";
    "decide|no_person|no_goal=refused_not_person";
    "decide|no_person|this_goal=refused_self_modification";
    "decide|no_person|other_goal=refused_agent_principal";
    "abandon|owner|no_goal=admitted";
    "abandon|owner|this_goal=refused_self_modification";
    "abandon|owner|other_goal=refused_agent_principal";
    "abandon|member|no_goal=refused_not_owner";
    "abandon|member|this_goal=refused_self_modification";
    "abandon|member|other_goal=refused_agent_principal";
    "abandon|no_person|no_goal=refused_not_person";
    "abandon|no_person|this_goal=refused_self_modification";
    "abandon|no_person|other_goal=refused_agent_principal";
    "widen|owner|no_goal=admitted";
    "widen|owner|this_goal=refused_self_modification";
    "widen|owner|other_goal=refused_agent_principal";
    "widen|member|no_goal=refused_not_owner";
    "widen|member|this_goal=refused_self_modification";
    "widen|member|other_goal=refused_agent_principal";
    "widen|no_person|no_goal=refused_not_person";
    "widen|no_person|this_goal=refused_self_modification";
    "widen|no_person|other_goal=refused_agent_principal";
    "promote_check|owner|no_goal=admitted";
    "promote_check|owner|this_goal=refused_self_modification";
    "promote_check|owner|other_goal=refused_agent_principal";
    "promote_check|member|no_goal=refused_not_owner";
    "promote_check|member|this_goal=refused_self_modification";
    "promote_check|member|other_goal=refused_agent_principal";
    "promote_check|no_person|no_goal=refused_not_person";
    "promote_check|no_person|this_goal=refused_self_modification";
    "promote_check|no_person|other_goal=refused_agent_principal";
    "stop|owner|no_goal=admitted";
    "stop|owner|this_goal=refused_agent_principal";
    "stop|owner|other_goal=refused_agent_principal";
    "stop|member|no_goal=admitted";
    "stop|member|this_goal=refused_agent_principal";
    "stop|member|other_goal=refused_agent_principal";
    "stop|no_person|no_goal=refused_not_person";
    "stop|no_person|this_goal=refused_agent_principal";
    "stop|no_person|other_goal=refused_agent_principal";
    "close_met|owner|no_goal=admitted";
    "close_met|owner|this_goal=admitted";
    "close_met|owner|other_goal=refused_agent_principal";
    "close_met|member|no_goal=admitted";
    "close_met|member|this_goal=admitted";
    "close_met|member|other_goal=refused_agent_principal";
    "close_met|no_person|no_goal=refused_not_person";
    "close_met|no_person|this_goal=admitted";
    "close_met|no_person|other_goal=refused_agent_principal";
    "escalate|owner|no_goal=admitted";
    "escalate|owner|this_goal=admitted";
    "escalate|owner|other_goal=refused_agent_principal";
    "escalate|member|no_goal=admitted";
    "escalate|member|this_goal=admitted";
    "escalate|member|other_goal=refused_agent_principal";
    "escalate|no_person|no_goal=refused_not_person";
    "escalate|no_person|this_goal=admitted";
    "escalate|no_person|other_goal=refused_agent_principal";
    "propose|owner|no_goal=admitted";
    "propose|owner|this_goal=admitted";
    "propose|owner|other_goal=refused_agent_principal";
    "propose|member|no_goal=admitted";
    "propose|member|this_goal=admitted";
    "propose|member|other_goal=refused_agent_principal";
    "propose|no_person|no_goal=refused_not_person";
    "propose|no_person|this_goal=admitted";
    "propose|no_person|other_goal=refused_agent_principal";
    "measure|owner|no_goal=admitted";
    "measure|owner|this_goal=admitted";
    "measure|owner|other_goal=refused_agent_principal";
    "measure|member|no_goal=admitted";
    "measure|member|this_goal=admitted";
    "measure|member|other_goal=refused_agent_principal";
    "measure|no_person|no_goal=refused_not_person";
    "measure|no_person|this_goal=admitted";
    "measure|no_person|other_goal=refused_agent_principal";
    "read|owner|no_goal=admitted";
    "read|owner|this_goal=admitted";
    "read|owner|other_goal=admitted";
    "read|member|no_goal=admitted";
    "read|member|this_goal=admitted";
    "read|member|other_goal=admitted";
    "read|no_person|no_goal=admitted";
    "read|no_person|this_goal=admitted";
    "read|no_person|other_goal=admitted" ].

Theorem goal_act_decision_table_is_the_decision :
  goal_act_decision_table = map act_row act_inputs.
Proof. vm_compute. reflexivity. Qed.

Definition gate_inputs : list (TrustRule * Declared) :=
  flat_map (fun r => map (fun d => (r, d)) all_declared) all_rules.

Theorem gate_inputs_complete : forall r d, In (r, d) gate_inputs.
Proof.
  intros r d. unfold gate_inputs. apply in_flat_map. exists r.
  split; [apply all_rules_complete | apply in_map; apply all_declared_complete].
Qed.

Definition gate_row (i : TrustRule * Declared) : string :=
  match i with
  | (r, d) => rule_tag r ++ "|" ++ declared_tag d ++ "=" ++ gate_verdict_tag (gg_decide r d)
  end.

Definition goal_gate_decision_table : list string :=
  [ "free|declared_gated=gated";
    "free|declared_ungated=ungated";
    "approval|declared_gated=gated";
    "approval|declared_ungated=gated";
    "always|declared_gated=gated_always";
    "always|declared_ungated=gated_always" ].

Theorem goal_gate_decision_table_is_the_decision :
  goal_gate_decision_table = map gate_row gate_inputs.
Proof. vm_compute. reflexivity. Qed.

(* ================================================================= *)
(* 4. Unattended pursuit needs the goal's unattended grant              *)
(* ================================================================= *)

(** standing-goals:2 (a): an agent may pursue a goal unattended only when the goal holds its
    unattended grant (conferred by its owner at declaration, and only for a goal whose done-check
    is pinned; withdrawn by a stop). A run a person is present for needs no such grant. *)
Inductive Attendance := UAttended | UUnattended.

Definition attendance_tag (a : Attendance) : string :=
  match a with UAttended => "attended" | UUnattended => "unattended" end.

Definition all_attendances : list Attendance := [UAttended; UUnattended].
Definition goal_attendance_tags : list string := ["attended"; "unattended"].

(** THE ROLE DECISION (standing-goals:9 (b)); see [Registered] above. *)
Definition gr_role (g : Registered) (a : Agency) (u : Attendance) (i : Inherited) : RunRole :=
  match g, a, u, i with
  | GRegistered, _, _, _ => RAgent
  | GUnregistered, AHasAgency, UUnattended, IInheritsNone => RUnattendedAgency
  | _, _, _, _ => RNotAgent
  end.

Definition role_inputs : list (Registered * Agency * Attendance * Inherited) :=
  flat_map (fun g =>
    flat_map (fun a =>
      flat_map (fun u => map (fun i => (g, a, u, i)) all_inherited) all_attendances)
      all_agencies)
    all_registered.

Theorem role_inputs_complete : forall g a u i, In (g, a, u, i) role_inputs.
Proof.
  intros g a u i. unfold role_inputs.
  apply in_flat_map. exists g. split; [destruct g; simpl; auto |].
  apply in_flat_map. exists a. split; [destruct a; simpl; auto |].
  apply in_flat_map. exists u. split; [destruct u; simpl; auto |].
  apply in_map. destruct i; simpl; auto.
Qed.

Definition role_row (x : Registered * Agency * Attendance * Inherited) : string :=
  match x with
  | (g, a, u, i) =>
      registered_tag g ++ "|" ++ agency_tag a ++ "|" ++ attendance_tag u ++ "|" ++
        inherited_tag i ++ "=" ++ role_tag (gr_role g a u i)
  end.

Definition goal_role_decision_table : list string :=
  [ "registered|has_agency|attended|inherits_goal=agent";
    "registered|has_agency|attended|inherits_none=agent";
    "registered|has_agency|unattended|inherits_goal=agent";
    "registered|has_agency|unattended|inherits_none=agent";
    "registered|no_agency|attended|inherits_goal=agent";
    "registered|no_agency|attended|inherits_none=agent";
    "registered|no_agency|unattended|inherits_goal=agent";
    "registered|no_agency|unattended|inherits_none=agent";
    "unregistered|has_agency|attended|inherits_goal=not_agent";
    "unregistered|has_agency|attended|inherits_none=not_agent";
    "unregistered|has_agency|unattended|inherits_goal=not_agent";
    "unregistered|has_agency|unattended|inherits_none=unattended_agency";
    "unregistered|no_agency|attended|inherits_goal=not_agent";
    "unregistered|no_agency|attended|inherits_none=not_agent";
    "unregistered|no_agency|unattended|inherits_goal=not_agent";
    "unregistered|no_agency|unattended|inherits_none=not_agent" ].

Theorem goal_role_decision_table_is_the_decision :
  goal_role_decision_table = map role_row role_inputs.
Proof. vm_compute. reflexivity. Qed.

Theorem goal_attendance_tags_are_the_tags : goal_attendance_tags = map attendance_tag all_attendances.
Proof. reflexivity. Qed.

Inductive UGrant := UGranted | UNotGranted.

Definition ugrant_tag (g : UGrant) : string :=
  match g with UGranted => "granted" | UNotGranted => "not_granted" end.

Definition all_ugrants : list UGrant := [UGranted; UNotGranted].
Definition goal_unattended_grant_tags : list string := ["granted"; "not_granted"].

Theorem goal_unattended_grant_tags_are_the_tags :
  goal_unattended_grant_tags = map ugrant_tag all_ugrants.
Proof. reflexivity. Qed.

Inductive WakeVerdict := UVAdmitted | UVRefusedNotUnattended.

Definition wake_verdict_tag (v : WakeVerdict) : string :=
  match v with UVAdmitted => "admitted" | UVRefusedNotUnattended => "refused_not_unattended" end.

Definition goal_wake_verdict_tags : list string := ["admitted"; "refused_not_unattended"].

Theorem goal_wake_verdict_tags_are_the_tags :
  goal_wake_verdict_tags = map wake_verdict_tag [UVAdmitted; UVRefusedNotUnattended].
Proof. reflexivity. Qed.

(** THE WAKE DECISION. *)
Definition gw_decide (a : Attendance) (g : UGrant) : WakeVerdict :=
  match a, g with
  | UUnattended, UNotGranted => UVRefusedNotUnattended
  | _, _ => UVAdmitted
  end.

Definition wake_inputs : list (Attendance * UGrant) :=
  flat_map (fun a => map (fun g => (a, g)) all_ugrants) all_attendances.

Theorem wake_inputs_complete : forall a g, In (a, g) wake_inputs.
Proof. intros a g. destruct a; destruct g; simpl; auto 5. Qed.

Definition wake_row (i : Attendance * UGrant) : string :=
  match i with
  | (a, g) => attendance_tag a ++ "|" ++ ugrant_tag g ++ "=" ++ wake_verdict_tag (gw_decide a g)
  end.

Definition goal_wake_decision_table : list string :=
  [ "attended|granted=admitted";
    "attended|not_granted=admitted";
    "unattended|granted=admitted";
    "unattended|not_granted=refused_not_unattended" ].

Theorem goal_wake_decision_table_is_the_decision :
  goal_wake_decision_table = map wake_row wake_inputs.
Proof. vm_compute. reflexivity. Qed.

(** An unattended run is admitted only under the goal's unattended grant. *)
Theorem unattended_run_needs_grant : forall g,
  gw_decide UUnattended g = UVAdmitted -> g = UGranted.
Proof. destruct g; simpl; congruence. Qed.

(** A run a person is present for is never refused for want of the grant. *)
Theorem attended_run_needs_no_grant : forall g, gw_decide UAttended g = UVAdmitted.
Proof. destruct g; reflexivity. Qed.
