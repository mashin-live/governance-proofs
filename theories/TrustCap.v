(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * TrustCap: the trust a called machine runs at (GAP-6534, tier 2 item T2.2)

    When a machine starts another (a [:call] step, a [spawn], a launch, the evaluator runs, the
    [mashin/execute] sub-run), the child's trust is CAPPED: it is the lower of what it would
    otherwise run at and a ceiling. The runtime applies the cap pairwise
    ([MashinCore.Runtime.MachineTrust.cap/2]):

      - a platform-shipped callee runs at min(the caller's level, Stdlib)
        ([MachineTrust.platform_shipped_level/1], GAP-6528);
      - any child runs at min(the parent's level, its declared level), then capped again by its
        creation-fact ceiling ([MachineTrust.child_opts/3], GAP-5539);
      - the [mashin/execute] sub-run runs at min(the caller's level, Evaluated)
        ([Runtime.min_trust/2]).

    Either side of one cap may be ABSENT (the door has nothing to say), and either side may be a
    level the vocabulary does not know. This file is the DECISION over those inputs, total:

      - no ceiling keeps the level; no level takes the ceiling;
      - an UNKNOWN LEVEL is refused: the cap returns it unchanged so the executor's trust gate
        (GAP-825) refuses the run by name rather than run it at a posture nobody asked for;
      - an UNKNOWN CEILING fails closed to [Untrusted];
      - two known levels give the lower one, and on a tie the LEVEL side stands, which is
        exactly [CapabilityComposition.trust_min] ([trust_cap_agrees_with_trust_min]).

    The verdict names which SIDE stands rather than a level, because the runtime's vocabulary has
    two names for the top of the order (:system and :thinker, both System here): the side keeps
    the caller's own name.

    The guarantee a person reads: a called machine never runs above its caller, and never above
    any ceiling a door put on it, across any number of caps ([trust_cap_never_above_level],
    [trust_cap_never_above_ceiling], [trust_cap_chain_bounded]).

    Dependencies: Governance (TrustLevel), TrustSpec (trust_value), CapabilityComposition
    (trust_le, trust_min). *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Governance.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import CapabilityComposition.

(** One side of a cap: absent, a known level, or a value outside the vocabulary. *)
Inductive TrustArg :=
  | TANone
  | TALevel (t : TrustLevel)
  | TAUnknown.

(** Which side stands. [CVRefuse] keeps the unknown level, which the executor refuses. *)
Inductive CapVerdict :=
  | CVKeepLevel
  | CVTakeCeiling
  | CVFloor
  | CVRefuse.

(** THE DECISION. *)
Definition trust_cap (level ceiling : TrustArg) : CapVerdict :=
  match level, ceiling with
  | TAUnknown, _ => CVRefuse
  | _, TAUnknown => CVFloor
  | _, TANone => CVKeepLevel
  | TANone, TALevel _ => CVTakeCeiling
  | TALevel l, TALevel c =>
      if Nat.leb (trust_value l) (trust_value c) then CVKeepLevel else CVTakeCeiling
  end.

(** The posture the verdict yields. *)
Definition cap_result (level ceiling : TrustArg) : TrustArg :=
  match trust_cap level ceiling with
  | CVKeepLevel => level
  | CVTakeCeiling => ceiling
  | CVFloor => TALevel Untrusted
  | CVRefuse => level
  end.

(* ================================================================= *)
(* The cap is trust_min on known levels                                *)
(* ================================================================= *)

Theorem trust_cap_agrees_with_trust_min :
  forall l c, cap_result (TALevel l) (TALevel c) = TALevel (trust_min l c).
Proof.
  intros l c. unfold cap_result, trust_cap, trust_min.
  destruct (Nat.leb (trust_value l) (trust_value c)); reflexivity.
Qed.

(* ================================================================= *)
(* Never above the level, never above the ceiling                      *)
(* ================================================================= *)

Theorem trust_cap_never_above_level :
  forall l c r, cap_result (TALevel l) c = TALevel r -> trust_le r l.
Proof.
  intros l c r H. unfold cap_result, trust_cap in H.
  destruct c as [| c |]; simpl in H.
  - inversion H; subst. apply trust_le_refl.
  - destruct (Nat.leb (trust_value l) (trust_value c)) eqn:E; inversion H; subst.
    + apply trust_le_refl.
    + unfold trust_le. apply Nat.leb_gt in E. apply Nat.lt_le_incl. exact E.
  - inversion H; subst. apply trust_bottom.
Qed.

Theorem trust_cap_never_above_ceiling :
  forall l c r, cap_result l (TALevel c) = TALevel r -> trust_le r c.
Proof.
  intros l c r H. unfold cap_result, trust_cap in H.
  destruct l as [| l |]; simpl in H.
  - inversion H; subst. apply trust_le_refl.
  - destruct (Nat.leb (trust_value l) (trust_value c)) eqn:E; inversion H; subst.
    + unfold trust_le. apply Nat.leb_le. exact E.
    + apply trust_le_refl.
  - discriminate H.
Qed.

(* ================================================================= *)
(* Unknown and absent inputs                                           *)
(* ================================================================= *)

Theorem trust_cap_unknown_level_refused :
  forall c, trust_cap TAUnknown c = CVRefuse.
Proof. intros c. reflexivity. Qed.

(** A refused cap never yields a known level: the run cannot start at any posture. *)
Corollary trust_cap_unknown_level_yields_no_level :
  forall c r, cap_result TAUnknown c <> TALevel r.
Proof. intros c r. unfold cap_result. simpl. discriminate. Qed.

Theorem trust_cap_unknown_ceiling_is_untrusted :
  forall l, l <> TAUnknown -> cap_result l TAUnknown = TALevel Untrusted.
Proof.
  intros l H. destruct l as [| l |].
  - reflexivity.
  - reflexivity.
  - contradiction H. reflexivity.
Qed.

Theorem trust_cap_no_ceiling_keeps_level :
  forall l, cap_result l TANone = l.
Proof. intros l. destruct l; reflexivity. Qed.

Theorem trust_cap_no_level_takes_ceiling :
  forall c, c <> TAUnknown -> cap_result TANone c = c.
Proof.
  intros c H. destruct c as [| c |].
  - reflexivity.
  - reflexivity.
  - contradiction H. reflexivity.
Qed.

(** A known level under any ceiling yields a known level: the cap never refuses a run the level
    side did not already make unknown. *)
Lemma trust_cap_known_level_stays_known :
  forall l c, exists r, cap_result (TALevel l) c = TALevel r.
Proof.
  intros l c. unfold cap_result, trust_cap.
  destruct c as [| c |].
  - exists l. reflexivity.
  - destruct (Nat.leb (trust_value l) (trust_value c)).
    + exists l. reflexivity.
    + exists c. reflexivity.
  - exists Untrusted. reflexivity.
Qed.

(* ================================================================= *)
(* Across any number of caps                                           *)
(* ================================================================= *)

Lemma trust_le_trans' : forall a b c, trust_le a b -> trust_le b c -> trust_le a c.
Proof. unfold trust_le. intros a b c H1 H2. eapply Nat.le_trans; eassumption. Qed.

(** The child_opts chain: min(parent, declared), then the creation-fact ceiling. Whatever the
    declared level and the ceiling are (absent, known or unknown), the child is never above the
    parent. *)
Theorem trust_cap_chain_bounded :
  forall p d k r,
    cap_result (cap_result (TALevel p) d) k = TALevel r -> trust_le r p.
Proof.
  intros p d k r H.
  destruct (trust_cap_known_level_stays_known p d) as [x Hx].
  rewrite Hx in H.
  apply trust_le_trans' with (b := x).
  - exact (trust_cap_never_above_level x k r H).
  - exact (trust_cap_never_above_level p d x Hx).
Qed.

(** And never above the last ceiling either (the creation fact caps at EVERY door). *)
Corollary trust_cap_chain_bounded_by_ceiling :
  forall p d k r,
    cap_result (cap_result (TALevel p) d) (TALevel k) = TALevel r -> trust_le r k.
Proof.
  intros p d k r H. exact (trust_cap_never_above_ceiling _ k r H).
Qed.

(** The platform-shipped callee (GAP-6528): min(caller, Stdlib) is at or below the caller and at
    or below Stdlib. *)
Corollary trust_cap_platform_shipped_bounded :
  forall p r,
    cap_result (TALevel p) (TALevel Stdlib) = TALevel r -> trust_le r p /\ trust_le r Stdlib.
Proof.
  intros p r H. split.
  - exact (trust_cap_never_above_level p _ r H).
  - exact (trust_cap_never_above_ceiling _ Stdlib r H).
Qed.
