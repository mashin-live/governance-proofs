(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * PredictorV2: the extractable governance-sequence predictor

    The model-conformance oracle (Track 2) predicts a machine's
    governance sequence from its text alone, justified by
    [run_flow_gov_classes2]: the run's governance class sequence IS
    [action_classes2] of the flow. Until now the runtime-side
    predictor was hand-written Elixir mirroring that projection — a
    human-trust seam.

    This module closes the seam: [predict] computes the governed
    steps' POSITIONS and classes (positions are what the runtime
    needs to map back to step names), it is proved equivalent to the
    projection the theorem speaks about, and it is EXTRACTED to OCaml
    (ExtractPredictorV2.v) so the reference predictor in the
    differential gate is generated from this very definition.

    Results:
    - [predict_classes]: [map snd (predict ss) = action_classes2 ss]
      — the extractable function computes the proved projection.
    - [predict_governs]: THE correctness statement — for every flow,
      policy set, environment, and run, the run's governance class
      sequence equals [map snd (predict ss)].
    - [predict_positions_faithful]: every predicted (position, class)
      names a real step of the flow with exactly that class.
    - [predict_complete]: every governed step of the flow appears in
      the prediction, at its position.
    - [predict_positions_increasing]: positions are strictly
      increasing — the prediction lists the governed steps in flow
      order, no reordering, no duplication.

    Axiom base: NONE (text-side only; [predict_governs] inherits
    [run_flow_gov_classes2]'s realize-symbol-only status — the
    realize oracle appears as an opaque symbol, no property axioms). *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool
  Arith.Arith
  Sorting.Sorted
  Lia.

From MashinGov.lambda_intent Require Import
  Syntax Typing Semantics Metatheory MTCore MTCoreCorrespondence.
From MashinGov.lambda_intent_v2 Require Import
  TypingV2 SemanticsV2 MTCoreV2 MTCoreCorrespondenceV2.

Import ListNotations.
Open Scope string_scope.

(* ================================================================== *)
(** ** The predictor *)
(* ================================================================== *)

(** A step's governed class: [Some k] for the two action forms,
    [None] for pure computation and decide. *)
Definition step_class2 (s : mt_step2) : option cap_class :=
  match s with
  | MS2Action k _ _ _ => Some k
  | MS2ActionRef k _ _ _ => Some k
  | _ => None
  end.

(** The prediction, position-carrying: the governed steps of the
    flow, as (0-based position, class) pairs, in flow order. *)
Fixpoint predict_from (i : nat) (ss : list mt_step2)
  : list (nat * cap_class) :=
  match ss with
  | nil => nil
  | s :: rest =>
      match step_class2 s with
      | Some k => (i, k) :: predict_from (S i) rest
      | None => predict_from (S i) rest
      end
  end.

Definition predict (ss : list mt_step2) : list (nat * cap_class) :=
  predict_from 0 ss.

(* ================================================================== *)
(** ** The prediction computes the proved projection *)
(* ================================================================== *)

Lemma predict_from_classes :
  forall ss i, map snd (predict_from i ss) = action_classes2 ss.
Proof.
  induction ss as [| s rest IH]; intros i; simpl.
  - reflexivity.
  - destruct s; simpl; rewrite IH; reflexivity.
Qed.

Theorem predict_classes :
  forall ss, map snd (predict ss) = action_classes2 ss.
Proof. intros ss. apply predict_from_classes. Qed.

(** THE correctness statement: the run's governance class sequence is
    what [predict] says, for every flow, policy, environment, run. *)
Theorem predict_governs :
  forall ss ps env ledger v ledger' tr,
    run_flow2 ps env ledger ss = (v, ledger', tr) ->
    gov_classes tr = map snd (predict ss).
Proof.
  intros ss ps env ledger v ledger' tr Hrun.
  rewrite predict_classes.
  eapply run_flow_gov_classes2; eauto.
Qed.

(* ================================================================== *)
(** ** Positions are faithful, complete, and in order *)
(* ================================================================== *)

Lemma predict_from_shift :
  forall ss i n k,
    In (n, k) (predict_from i ss) ->
    i <= n /\
    exists s, nth_error ss (n - i) = Some s /\ step_class2 s = Some k.
Proof.
  induction ss as [| s rest IH]; intros i n k Hin; simpl in Hin.
  - contradiction.
  - destruct (step_class2 s) as [k0 |] eqn:Hc.
    + destruct Hin as [Heq | Hin].
      * inversion Heq; subst n k0.
        split; [lia |].
        exists s. rewrite Nat.sub_diag. auto.
      * destruct (IH (S i) n k Hin) as [Hle [s' [Hnth Hcs]]].
        split; [lia |].
        exists s'.
        replace (n - i) with (S (n - S i)) by lia.
        simpl. exact (conj Hnth Hcs).
    + destruct (IH (S i) n k Hin) as [Hle [s' [Hnth Hcs]]].
      split; [lia |].
      exists s'.
      replace (n - i) with (S (n - S i)) by lia.
      simpl. exact (conj Hnth Hcs).
Qed.

(** Every predicted (position, class) names a real step of exactly
    that class. *)
Theorem predict_positions_faithful :
  forall ss n k,
    In (n, k) (predict ss) ->
    exists s, nth_error ss n = Some s /\ step_class2 s = Some k.
Proof.
  intros ss n k Hin.
  destruct (predict_from_shift ss 0 n k Hin) as [_ [s [Hnth Hcs]]].
  rewrite Nat.sub_0_r in Hnth. eauto.
Qed.

Lemma predict_from_complete :
  forall ss i j s k,
    nth_error ss j = Some s ->
    step_class2 s = Some k ->
    In (i + j, k) (predict_from i ss).
Proof.
  induction ss as [| s0 rest IH]; intros i j s k Hnth Hcs.
  - destruct j; discriminate.
  - destruct j as [| j']; simpl in Hnth.
    + inversion Hnth; subst s0.
      simpl. rewrite Hcs.
      rewrite Nat.add_0_r. left. reflexivity.
    + simpl.
      assert (Hin : In (S i + j', k) (predict_from (S i) rest))
        by (eapply IH; eassumption).
      replace (i + S j') with (S i + j') by lia.
      destruct (step_class2 s0); [right |]; exact Hin.
Qed.

(** Every governed step of the flow is predicted, at its position. *)
Theorem predict_complete :
  forall ss j s k,
    nth_error ss j = Some s ->
    step_class2 s = Some k ->
    In (j, k) (predict ss).
Proof.
  intros ss j s k Hnth Hcs.
  exact (predict_from_complete ss 0 j s k Hnth Hcs).
Qed.

Lemma predict_from_lower_bound :
  forall ss i n k, In (n, k) (predict_from i ss) -> i <= n.
Proof.
  intros ss i n k Hin.
  exact (proj1 (predict_from_shift ss i n k Hin)).
Qed.

(** Positions strictly increase: the governed steps appear in flow
    order, each exactly once. *)
Theorem predict_positions_increasing :
  forall ss i, StronglySorted lt (map fst (predict_from i ss)).
Proof.
  induction ss as [| s rest IH]; intros i; simpl.
  - constructor.
  - destruct (step_class2 s) as [k |] eqn:Hc.
    + simpl. constructor; [apply IH |].
      apply Forall_forall.
      intros n Hn.
      apply in_map_iff in Hn.
      destruct Hn as [[n' k'] [Hfst Hin]].
      simpl in Hfst; subst n'.
      pose proof (predict_from_lower_bound rest (S i) n k' Hin). lia.
    + apply IH.
Qed.

Corollary predict_increasing :
  forall ss, StronglySorted lt (map fst (predict ss)).
Proof. intros ss. apply predict_positions_increasing. Qed.
