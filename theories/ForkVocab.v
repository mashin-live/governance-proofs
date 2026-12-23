(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * ForkVocab: the computer-fork vocabulary (model first, computer-fork:12 (a))

    Founder ruling [computer-fork:12] (a), 2026-10-25, accepted with the whole
    computer-fork family (:2 to :12): before any runtime code for a computer fork,
    the effect mode and the fork lineage enter the proved kernel's vocabulary, its
    trace semantics and its admission inputs, with theorems beside them. This file
    is the vocabulary half; the admission decision over it is
    [RuntimeVocab.rv_fork_admit].

    The vocabulary, from docs/architecture/2026-10-24_ADR_COMPUTER_FORK.md:

    - [EffectMode] (D4, [computer-fork:5]): [EMSealed] (an empty radius for every
      effect verb: answered from the record, from a declared mock, or withheld),
      [EMSandboxed] (the radius is the sandbox endpoints the person named),
      [EMLive] (the fork's narrowed grants). Fixed at creation.
    - [PerceptionMode] (D5, [computer-fork:6]): [PMFrozen], [PMMirrored], [PMLive].
    - [ForkLineage]: the fork's FIRST record event (D1/D2, [computer-fork:2] and
      [computer-fork:3]): parent computer, fork point (the parent's seal), who
      forked it and under which organization, why, the effect mode, the perception
      mode and the narrowing. Its ledger tag is [fork_lineage_tag].
    - [ForkVerdict]: what the fork's admission answers for one directive
      (served from the record, served from a declared mock, withheld by mode,
      admitted, refused).

    The tag lists are written out as literals and pinned equal to the tag function
    over the constructors BY COMPUTATION, so a constructor cannot be added without
    its tag reaching the list, and the list is what the runtime's parity check
    decodes from the extraction (MashinCore.Kore.ExtractedVocab): a member with no
    runtime twin turns the Kore parity exam red by name.

    This module is HELD from the public proofs repository (public_scope.txt,
    hold-id p39-pending-filing): the computer-fork material is candidate docket P39,
    drafted and unfiled, and nothing in it reaches a public surface before it is
    filed or counsel clears it (ADR "Privacy"). It Requires nothing from MashinGov, so
    the staged modules can carry their fork parts in held-scope regions that name it.

    Dependencies: none (Coq String, List). *)

From Coq Require Import String List.
Import ListNotations.
Open Scope string_scope.

(* ================================================================= *)
(* Effect mode (D4)                                                    *)
(* ================================================================= *)

Inductive EffectMode := EMSealed | EMSandboxed | EMLive.

Definition effect_mode_tag (m : EffectMode) : string :=
  match m with
  | EMSealed => "sealed"
  | EMSandboxed => "sandboxed"
  | EMLive => "live"
  end.

Definition all_effect_modes : list EffectMode := [EMSealed; EMSandboxed; EMLive].

(** The authority the runtime twin is checked against (decoded from the extraction). *)
Definition fork_effect_mode_tags : list string := ["sealed"; "sandboxed"; "live"].

Definition effect_mode_eqb (a b : EffectMode) : bool :=
  match a, b with
  | EMSealed, EMSealed | EMSandboxed, EMSandboxed | EMLive, EMLive => true
  | _, _ => false
  end.

Theorem effect_mode_eqb_eq : forall a b, effect_mode_eqb a b = true <-> a = b.
Proof. destruct a; destruct b; simpl; split; intro H; congruence. Qed.

Theorem all_effect_modes_complete : forall m, In m all_effect_modes.
Proof. destruct m; simpl; auto. Qed.

Theorem fork_effect_mode_tags_are_the_tags :
  fork_effect_mode_tags = map effect_mode_tag all_effect_modes.
Proof. reflexivity. Qed.

Theorem effect_mode_tag_injective :
  forall a b, effect_mode_tag a = effect_mode_tag b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

Theorem fork_effect_mode_tags_nodup : NoDup fork_effect_mode_tags.
Proof.
  unfold fork_effect_mode_tags.
  repeat constructor; simpl; intuition discriminate.
Qed.

(** Only a sealed fork is kept from the world by its mode alone. *)
Definition effect_mode_reaches_world (m : EffectMode) : bool :=
  match m with EMSealed => false | EMSandboxed | EMLive => true end.

(* ================================================================= *)
(* Perception mode (D5)                                                *)
(* ================================================================= *)

Inductive PerceptionMode := PMFrozen | PMMirrored | PMLive.

Definition perception_mode_tag (m : PerceptionMode) : string :=
  match m with
  | PMFrozen => "frozen"
  | PMMirrored => "mirrored"
  | PMLive => "live"
  end.

Definition all_perception_modes : list PerceptionMode := [PMFrozen; PMMirrored; PMLive].

Definition fork_perception_mode_tags : list string := ["frozen"; "mirrored"; "live"].

Theorem all_perception_modes_complete : forall m, In m all_perception_modes.
Proof. destruct m; simpl; auto. Qed.

Theorem fork_perception_mode_tags_are_the_tags :
  fork_perception_mode_tags = map perception_mode_tag all_perception_modes.
Proof. reflexivity. Qed.

Theorem perception_mode_tag_injective :
  forall a b, perception_mode_tag a = perception_mode_tag b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

(** Live senses are open only to sandboxed and live forks (D5): registering a
    sensor or a webhook is itself an effect, so a sealed fork cannot do it. *)
Definition perception_mode_admissible (e : EffectMode) (p : PerceptionMode) : bool :=
  match e, p with
  | EMSealed, PMLive => false
  | _, _ => true
  end.

Theorem sealed_fork_has_no_live_senses :
  forall p, perception_mode_admissible EMSealed p = true -> p <> PMLive.
Proof. intros p H Hp. subst p. discriminate H. Qed.

(* ================================================================= *)
(* The lineage event (D1, D2)                                          *)
(* ================================================================= *)

(** The fork's first record event. [fl_fork_point] is the parent's seal as the
    record names it; the chain binds it as the lineage event's previous hash.
    [fl_narrowing] is the fork's declared
    narrowing: the fork's grants are the parent's effective grants intersected with
    it ([RuntimeVocab.rv_fork_grant]); it is never a grant set of its own. *)
Record ForkLineage := mk_fork_lineage {
  fl_parent_computer : string;
  fl_fork_point      : string;
  fl_forked_by       : string;
  fl_acting_org      : string;
  fl_reason          : string;
  fl_effect_mode     : EffectMode;
  fl_perception_mode : PerceptionMode;
  fl_narrowing       : list string;
}.

(** The lineage event's ledger tag: the identity the row is keyed on. *)
Definition fork_lineage_tag : string := "computer_forked".

(* ================================================================= *)
(* The fork admission's verdicts                                       *)
(* ================================================================= *)

(** What the fork's kernel answers for one directive. Only [FVAdmitted] reaches the
    world; [FVWithheld] is the withheld-by-mode row that carries the full directive
    (the evidence of "what it would have sent"); [FVServedFromMock] is recorded as
    mocked (Rule #1c wording). *)
Inductive ForkVerdict :=
  | FVServedFromRecord
  | FVServedFromMock
  | FVWithheld
  | FVAdmitted
  | FVRefused.

Definition fork_verdict_tag (v : ForkVerdict) : string :=
  match v with
  | FVServedFromRecord => "served_from_record"
  | FVServedFromMock => "served_from_mock"
  | FVWithheld => "withheld_by_mode"
  | FVAdmitted => "admitted"
  | FVRefused => "refused"
  end.

Definition all_fork_verdicts : list ForkVerdict :=
  [FVServedFromRecord; FVServedFromMock; FVWithheld; FVAdmitted; FVRefused].

Definition fork_verdict_tags : list string :=
  ["served_from_record"; "served_from_mock"; "withheld_by_mode"; "admitted"; "refused"].

Theorem all_fork_verdicts_complete : forall v, In v all_fork_verdicts.
Proof. destruct v; simpl; auto 6. Qed.

Theorem fork_verdict_tags_are_the_tags :
  fork_verdict_tags = map fork_verdict_tag all_fork_verdicts.
Proof. reflexivity. Qed.

Theorem fork_verdict_tag_injective :
  forall a b, fork_verdict_tag a = fork_verdict_tag b -> a = b.
Proof. destruct a; destruct b; simpl; congruence. Qed.

(** A verdict reaches the world iff it is [FVAdmitted]. *)
Definition fork_verdict_reaches_world (v : ForkVerdict) : bool :=
  match v with FVAdmitted => true | _ => false end.

(* ================================================================= *)
(* The live classes of a sealed fork (computer-fork:13 (a))            *)
(* ================================================================= *)

(** Founder ruling [computer-fork:13] (a), 2026-10-27: an explicit vocabulary list of the
    directive classes a sealed fork may perform live, with the model call on it. A model answer
    is advice, not an effect on the world; its spend is metered to the fork and bounded by the
    fork's budget. Every other
    capability-bearing directive is withheld (answered from the record or a declared mock
    first), and a directive with no resource argument reads the sandbox radius as the grant
    alone.

    The members are directive tags as the kernel names them ([RuntimeVocab.rv_required_cap]):
    the model call and its streaming form. [RuntimeVocab.rv_fork_sealed_live_tags_are_model_calls]
    pins every member to the model capability, so a member that is a world effect cannot be added
    without that theorem failing. The runtime twin is held to this list by the Kore parity exam
    (family [sealed_live_class]). *)
Definition fork_sealed_live_tags : list string := ["llm_call"; "llm_call_stream"].

Definition fork_sealed_live_tag (tag : string) : bool :=
  existsb (String.eqb tag) fork_sealed_live_tags.

Theorem fork_sealed_live_tags_nodup : NoDup fork_sealed_live_tags.
Proof.
  unfold fork_sealed_live_tags.
  repeat constructor; simpl; intuition discriminate.
Qed.

Theorem fork_sealed_live_tag_iff :
  forall tag, fork_sealed_live_tag tag = true <-> In tag fork_sealed_live_tags.
Proof.
  intros tag. unfold fork_sealed_live_tag. rewrite existsb_exists. split.
  - intros [x [Hin Heq]]. apply String.eqb_eq in Heq. subst x. exact Hin.
  - intros Hin. exists tag. split; [exact Hin | apply String.eqb_refl].
Qed.
