(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * WithdrawalVocab: the authority-withdrawal vocabulary and its decision (GAP-5202)

    Law V covers how authority is CONFERRED (AuthorityNonAmplification, DelegationNonEscalation,
    CapabilityComposition). This file is the vocabulary of the other half, how authority is
    WITHDRAWN, and the decision over it. The theorems over a record of grants, withdrawals,
    appeals and admissions are in AuthorityWithdrawal.v.

    - [WRequestKind]: what a principal asks. [RKRevoke] (the grantor takes back what it
      conferred), [RKRecall] (a third party with standing, the grantor's own grantor or the
      organization, withdraws what a delegate conferred), [RKAppealRestore] and
      [RKAppealConfirm] (a recorded decision on a withdrawal: restore what was withdrawn, at most,
      or confirm the withdrawal).
    - [Standing]: what the asker is to the grant. [SGrantor], [SUpstream] (a grantor of a grant
      this one was delegated from), [SOrganization], [SNone]. Ranked 1, 2, 3, 0.
    - [GrantState]: what the record says of the grant at the decision. [GSUnknown] (no such grant),
      [GSHeld], [GSWithdrawnBy s] (withdrawn, by a principal of standing [s]).
    - [WVerdict]: the decision. Only [WVWithdrawn] and [WVRestored] change authority; every
      verdict is recorded (AuthorityWithdrawal.withdrawal_is_recorded).

    THE DECISION [wd_decide]. A revocation needs the grantor; a recall needs rank 2 or more (the
    grantor's grantor or the organization); neither applies to a grant that is not held. An appeal
    applies only to a withdrawn grant; it restores only for a principal of standing at least the
    withdrawer's (an appeal never undoes a higher authority's recall), and it confirms for any
    principal with standing. A principal with no standing is refused everything.

    The tag lists and the decision TABLE (every input, its verdict) are written out as literals and
    pinned equal, BY COMPUTATION, to the tag functions and to [wd_decide] over every input. The
    table is what the runtime decides with: MashinCore.Kore.ExtractedVocab decodes it from the
    extraction (extracted/WithdrawalVocab.ml), so the runtime's withdrawal decision is the graph of
    the proved function, and the Kore parity exam holds the runtime's vocabulary twin to the tags.

    Dependencies: none (Coq String, List, Bool, Arith). *)

From Coq Require Import String List Bool Arith Lia.
Import ListNotations.
Open Scope string_scope.

(* ================================================================= *)
(* Request kinds                                                       *)
(* ================================================================= *)

Inductive WRequestKind := RKRevoke | RKRecall | RKAppealRestore | RKAppealConfirm.

Definition request_kind_tag (k : WRequestKind) : string :=
  match k with
  | RKRevoke => "revoke"
  | RKRecall => "recall"
  | RKAppealRestore => "appeal_restore"
  | RKAppealConfirm => "appeal_confirm"
  end.

Definition all_request_kinds : list WRequestKind :=
  [RKRevoke; RKRecall; RKAppealRestore; RKAppealConfirm].

Definition withdrawal_request_kind_tags : list string :=
  ["revoke"; "recall"; "appeal_restore"; "appeal_confirm"].

Theorem all_request_kinds_complete : forall k, In k all_request_kinds.
Proof. destruct k; simpl; auto. Qed.

Theorem withdrawal_request_kind_tags_are_the_tags :
  withdrawal_request_kind_tags = map request_kind_tag all_request_kinds.
Proof. reflexivity. Qed.

Theorem request_kind_tag_injective :
  forall a b, request_kind_tag a = request_kind_tag b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

Definition is_appeal (k : WRequestKind) : bool :=
  match k with RKAppealRestore | RKAppealConfirm => true | _ => false end.

(* ================================================================= *)
(* Standing                                                            *)
(* ================================================================= *)

Inductive Standing := SNone | SGrantor | SUpstream | SOrganization.

Definition standing_tag (s : Standing) : string :=
  match s with
  | SNone => "none"
  | SGrantor => "grantor"
  | SUpstream => "upstream_grantor"
  | SOrganization => "organization"
  end.

Definition all_standings : list Standing := [SNone; SGrantor; SUpstream; SOrganization].

Definition withdrawal_standing_tags : list string :=
  ["none"; "grantor"; "upstream_grantor"; "organization"].

Theorem all_standings_complete : forall s, In s all_standings.
Proof. destruct s; simpl; auto. Qed.

Theorem withdrawal_standing_tags_are_the_tags :
  withdrawal_standing_tags = map standing_tag all_standings.
Proof. reflexivity. Qed.

Theorem standing_tag_injective : forall a b, standing_tag a = standing_tag b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

(** The rank: who may undo whose withdrawal. *)
Definition standing_rank (s : Standing) : nat :=
  match s with SNone => 0 | SGrantor => 1 | SUpstream => 2 | SOrganization => 3 end.

Definition standing_eqb (a b : Standing) : bool := Nat.eqb (standing_rank a) (standing_rank b).

Theorem standing_rank_injective :
  forall a b, standing_rank a = standing_rank b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

(* ================================================================= *)
(* Grant state at the decision                                         *)
(* ================================================================= *)

Inductive GrantState := GSUnknown | GSHeld | GSWithdrawnBy (by_ : Standing).

Definition grant_state_tag (g : GrantState) : string :=
  match g with
  | GSUnknown => "unknown"
  | GSHeld => "held"
  | GSWithdrawnBy s => "withdrawn_by_" ++ standing_tag s
  end.

Definition all_grant_states : list GrantState :=
  GSUnknown :: GSHeld :: map GSWithdrawnBy all_standings.

Definition withdrawal_grant_state_tags : list string :=
  ["unknown"; "held"; "withdrawn_by_none"; "withdrawn_by_grantor";
   "withdrawn_by_upstream_grantor"; "withdrawn_by_organization"].

Theorem all_grant_states_complete : forall g, In g all_grant_states.
Proof.
  destruct g as [| | s]; simpl; auto.
  right; right. destruct s; simpl; auto.
Qed.

Theorem withdrawal_grant_state_tags_are_the_tags :
  withdrawal_grant_state_tags = map grant_state_tag all_grant_states.
Proof. reflexivity. Qed.

Theorem grant_state_tag_injective :
  forall a b, grant_state_tag a = grant_state_tag b -> a = b.
Proof.
  destruct a as [| | x]; destruct b as [| | y]; simpl; try congruence;
    try (destruct x; simpl; discriminate); try (destruct y; simpl; discriminate).
  destruct x; destruct y; simpl; congruence.
Qed.

(* ================================================================= *)
(* Verdicts                                                            *)
(* ================================================================= *)

Inductive WVerdict :=
  | WVWithdrawn
  | WVRestored
  | WVConfirmed
  | WVRefusedNoStanding
  | WVRefusedNotHeld
  | WVRefusedNotWithdrawn.

Definition verdict_tag (v : WVerdict) : string :=
  match v with
  | WVWithdrawn => "withdrawn"
  | WVRestored => "restored"
  | WVConfirmed => "confirmed"
  | WVRefusedNoStanding => "refused_no_standing"
  | WVRefusedNotHeld => "refused_not_held"
  | WVRefusedNotWithdrawn => "refused_not_withdrawn"
  end.

Definition all_verdicts : list WVerdict :=
  [WVWithdrawn; WVRestored; WVConfirmed; WVRefusedNoStanding; WVRefusedNotHeld;
   WVRefusedNotWithdrawn].

Definition withdrawal_verdict_tags : list string :=
  ["withdrawn"; "restored"; "confirmed"; "refused_no_standing"; "refused_not_held";
   "refused_not_withdrawn"].

Theorem all_verdicts_complete : forall v, In v all_verdicts.
Proof. destruct v; simpl; auto 7. Qed.

Theorem withdrawal_verdict_tags_are_the_tags :
  withdrawal_verdict_tags = map verdict_tag all_verdicts.
Proof. reflexivity. Qed.

Theorem verdict_tag_injective : forall a b, verdict_tag a = verdict_tag b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

(** The record row's tag: one row kind for every withdrawal decision, keyed on this identity. *)
Definition withdrawal_record_tag : string := "authority_withdrawal".

(* ================================================================= *)
(* The decision                                                        *)
(* ================================================================= *)

Definition wd_decide (k : WRequestKind) (s : Standing) (g : GrantState) : WVerdict :=
  match g with
  | GSUnknown => WVRefusedNotHeld
  | GSHeld =>
      match k with
      | RKRevoke => if standing_eqb s SGrantor then WVWithdrawn else WVRefusedNoStanding
      | RKRecall => if Nat.leb 2 (standing_rank s) then WVWithdrawn else WVRefusedNoStanding
      | RKAppealRestore | RKAppealConfirm => WVRefusedNotWithdrawn
      end
  | GSWithdrawnBy w =>
      match k with
      | RKRevoke | RKRecall => WVRefusedNotHeld
      | RKAppealRestore =>
          if andb (Nat.leb 1 (standing_rank s)) (Nat.leb (standing_rank w) (standing_rank s))
          then WVRestored else WVRefusedNoStanding
      | RKAppealConfirm =>
          if Nat.leb 1 (standing_rank s) then WVConfirmed else WVRefusedNoStanding
      end
  end.

(** No standing, no change: a principal with no standing never withdraws and never restores. *)
Theorem wd_no_standing_changes_nothing :
  forall k g, wd_decide k SNone g <> WVWithdrawn /\ wd_decide k SNone g <> WVRestored.
Proof. intros k g. destruct g; destruct k; simpl; split; discriminate. Qed.

(** A withdrawal applies only to a held grant, by the grantor (revoke) or a rank-2+ third party
    (recall). *)
Theorem wd_withdrawn_iff :
  forall k s g,
    wd_decide k s g = WVWithdrawn <->
    g = GSHeld /\ ((k = RKRevoke /\ s = SGrantor) \/ (k = RKRecall /\ 2 <= standing_rank s)).
Proof.
  intros k s g. split.
  - intro H. destruct g as [| | w]; destruct k; destruct s; try destruct w; simpl in H;
      try discriminate H.
    + split; [reflexivity | left; split; reflexivity].
    + split; [reflexivity | right; split; [reflexivity | simpl; lia]].
    + split; [reflexivity | right; split; [reflexivity | simpl; lia]].
  - intros [Hg [[Hk Hs] | [Hk Hr]]]; subst; [reflexivity |].
    destruct s; simpl in Hr; try lia; reflexivity.
Qed.

(** An appeal restores only a withdrawn grant, and only for a principal of standing at least the
    withdrawer's. *)
Theorem wd_restored_iff :
  forall k s g,
    wd_decide k s g = WVRestored <->
    k = RKAppealRestore /\ 1 <= standing_rank s
    /\ exists w, g = GSWithdrawnBy w /\ standing_rank w <= standing_rank s.
Proof.
  intros k s g. split.
  - intro H. destruct g as [| | w]; destruct k; destruct s; try destruct w; simpl in H;
      try discriminate H;
      (split; [reflexivity | split; [simpl; lia | eexists; split; [reflexivity | simpl; lia]]]).
  - intros [Hk [H1 [w [Hg Hw]]]]. subst.
    destruct s; destruct w; simpl in H1, Hw; try lia; reflexivity.
Qed.

(** Every input has exactly one verdict (the decision is total), and every input is in the
    enumeration the table is built from. *)
Definition all_inputs : list (WRequestKind * Standing * GrantState) :=
  flat_map (fun k => flat_map (fun s => map (fun g => (k, s, g)) all_grant_states) all_standings)
    all_request_kinds.

Theorem all_inputs_complete : forall k s g, In (k, s, g) all_inputs.
Proof.
  intros k s g. unfold all_inputs.
  apply in_flat_map. exists k. split; [apply all_request_kinds_complete |].
  apply in_flat_map. exists s. split; [apply all_standings_complete |].
  apply in_map. apply all_grant_states_complete.
Qed.

(** One table row: "kind|standing|state=verdict". *)
Definition wd_row (i : WRequestKind * Standing * GrantState) : string :=
  match i with
  | (k, s, g) =>
      request_kind_tag k ++ "|" ++ standing_tag s ++ "|" ++ grant_state_tag g ++ "="
        ++ verdict_tag (wd_decide k s g)
  end.

(** THE TABLE, as a literal: the authority the runtime decides with. *)
Definition withdrawal_decision_table : list string :=
  [ "revoke|none|unknown=refused_not_held";
    "revoke|none|held=refused_no_standing";
    "revoke|none|withdrawn_by_none=refused_not_held";
    "revoke|none|withdrawn_by_grantor=refused_not_held";
    "revoke|none|withdrawn_by_upstream_grantor=refused_not_held";
    "revoke|none|withdrawn_by_organization=refused_not_held";
    "revoke|grantor|unknown=refused_not_held";
    "revoke|grantor|held=withdrawn";
    "revoke|grantor|withdrawn_by_none=refused_not_held";
    "revoke|grantor|withdrawn_by_grantor=refused_not_held";
    "revoke|grantor|withdrawn_by_upstream_grantor=refused_not_held";
    "revoke|grantor|withdrawn_by_organization=refused_not_held";
    "revoke|upstream_grantor|unknown=refused_not_held";
    "revoke|upstream_grantor|held=refused_no_standing";
    "revoke|upstream_grantor|withdrawn_by_none=refused_not_held";
    "revoke|upstream_grantor|withdrawn_by_grantor=refused_not_held";
    "revoke|upstream_grantor|withdrawn_by_upstream_grantor=refused_not_held";
    "revoke|upstream_grantor|withdrawn_by_organization=refused_not_held";
    "revoke|organization|unknown=refused_not_held";
    "revoke|organization|held=refused_no_standing";
    "revoke|organization|withdrawn_by_none=refused_not_held";
    "revoke|organization|withdrawn_by_grantor=refused_not_held";
    "revoke|organization|withdrawn_by_upstream_grantor=refused_not_held";
    "revoke|organization|withdrawn_by_organization=refused_not_held";
    "recall|none|unknown=refused_not_held";
    "recall|none|held=refused_no_standing";
    "recall|none|withdrawn_by_none=refused_not_held";
    "recall|none|withdrawn_by_grantor=refused_not_held";
    "recall|none|withdrawn_by_upstream_grantor=refused_not_held";
    "recall|none|withdrawn_by_organization=refused_not_held";
    "recall|grantor|unknown=refused_not_held";
    "recall|grantor|held=refused_no_standing";
    "recall|grantor|withdrawn_by_none=refused_not_held";
    "recall|grantor|withdrawn_by_grantor=refused_not_held";
    "recall|grantor|withdrawn_by_upstream_grantor=refused_not_held";
    "recall|grantor|withdrawn_by_organization=refused_not_held";
    "recall|upstream_grantor|unknown=refused_not_held";
    "recall|upstream_grantor|held=withdrawn";
    "recall|upstream_grantor|withdrawn_by_none=refused_not_held";
    "recall|upstream_grantor|withdrawn_by_grantor=refused_not_held";
    "recall|upstream_grantor|withdrawn_by_upstream_grantor=refused_not_held";
    "recall|upstream_grantor|withdrawn_by_organization=refused_not_held";
    "recall|organization|unknown=refused_not_held";
    "recall|organization|held=withdrawn";
    "recall|organization|withdrawn_by_none=refused_not_held";
    "recall|organization|withdrawn_by_grantor=refused_not_held";
    "recall|organization|withdrawn_by_upstream_grantor=refused_not_held";
    "recall|organization|withdrawn_by_organization=refused_not_held";
    "appeal_restore|none|unknown=refused_not_held";
    "appeal_restore|none|held=refused_not_withdrawn";
    "appeal_restore|none|withdrawn_by_none=refused_no_standing";
    "appeal_restore|none|withdrawn_by_grantor=refused_no_standing";
    "appeal_restore|none|withdrawn_by_upstream_grantor=refused_no_standing";
    "appeal_restore|none|withdrawn_by_organization=refused_no_standing";
    "appeal_restore|grantor|unknown=refused_not_held";
    "appeal_restore|grantor|held=refused_not_withdrawn";
    "appeal_restore|grantor|withdrawn_by_none=restored";
    "appeal_restore|grantor|withdrawn_by_grantor=restored";
    "appeal_restore|grantor|withdrawn_by_upstream_grantor=refused_no_standing";
    "appeal_restore|grantor|withdrawn_by_organization=refused_no_standing";
    "appeal_restore|upstream_grantor|unknown=refused_not_held";
    "appeal_restore|upstream_grantor|held=refused_not_withdrawn";
    "appeal_restore|upstream_grantor|withdrawn_by_none=restored";
    "appeal_restore|upstream_grantor|withdrawn_by_grantor=restored";
    "appeal_restore|upstream_grantor|withdrawn_by_upstream_grantor=restored";
    "appeal_restore|upstream_grantor|withdrawn_by_organization=refused_no_standing";
    "appeal_restore|organization|unknown=refused_not_held";
    "appeal_restore|organization|held=refused_not_withdrawn";
    "appeal_restore|organization|withdrawn_by_none=restored";
    "appeal_restore|organization|withdrawn_by_grantor=restored";
    "appeal_restore|organization|withdrawn_by_upstream_grantor=restored";
    "appeal_restore|organization|withdrawn_by_organization=restored";
    "appeal_confirm|none|unknown=refused_not_held";
    "appeal_confirm|none|held=refused_not_withdrawn";
    "appeal_confirm|none|withdrawn_by_none=refused_no_standing";
    "appeal_confirm|none|withdrawn_by_grantor=refused_no_standing";
    "appeal_confirm|none|withdrawn_by_upstream_grantor=refused_no_standing";
    "appeal_confirm|none|withdrawn_by_organization=refused_no_standing";
    "appeal_confirm|grantor|unknown=refused_not_held";
    "appeal_confirm|grantor|held=refused_not_withdrawn";
    "appeal_confirm|grantor|withdrawn_by_none=confirmed";
    "appeal_confirm|grantor|withdrawn_by_grantor=confirmed";
    "appeal_confirm|grantor|withdrawn_by_upstream_grantor=confirmed";
    "appeal_confirm|grantor|withdrawn_by_organization=confirmed";
    "appeal_confirm|upstream_grantor|unknown=refused_not_held";
    "appeal_confirm|upstream_grantor|held=refused_not_withdrawn";
    "appeal_confirm|upstream_grantor|withdrawn_by_none=confirmed";
    "appeal_confirm|upstream_grantor|withdrawn_by_grantor=confirmed";
    "appeal_confirm|upstream_grantor|withdrawn_by_upstream_grantor=confirmed";
    "appeal_confirm|upstream_grantor|withdrawn_by_organization=confirmed";
    "appeal_confirm|organization|unknown=refused_not_held";
    "appeal_confirm|organization|held=refused_not_withdrawn";
    "appeal_confirm|organization|withdrawn_by_none=confirmed";
    "appeal_confirm|organization|withdrawn_by_grantor=confirmed";
    "appeal_confirm|organization|withdrawn_by_upstream_grantor=confirmed";
    "appeal_confirm|organization|withdrawn_by_organization=confirmed" ].

(** The literal IS the decision: every row, in order, is [wd_row] of the enumerated input. *)
Theorem withdrawal_decision_table_is_the_decision :
  withdrawal_decision_table = map wd_row all_inputs.
Proof. vm_compute. reflexivity. Qed.
