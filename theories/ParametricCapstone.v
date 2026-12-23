(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * ParametricCapstone: Governed Capability Completeness (parametric).

    A single capstone theorem bundling the core governance guarantees over
    the parametric model -- for ANY capability vocabulary and hierarchy:

      (1) hierarchical grant   (declare a parent, grant the subtree)
      (2) deny overrides grant
      (3) extensible blocking   (any ungranted capability is denied)
      (4) reflexive self-grant
      (5) granted-and-not-denied is effective

    Interpreter-level mediation (no effect without its capability granted),
    denial soundness, and hash-chain threading are proved separately in
    InterpreterParam over the same model.

    The point: this holds with NO per-capability proof. New runtime
    capabilities and user-defined @org/cap/* capabilities are covered by
    instantiation. The fixed-vocabulary corpus (TrustSpec + its capstone)
    is a special case via TrustSpecBridge.trustspec_is_parametric_instance,
    so the existing Governed Cognitive Completeness result transfers with
    no loss -- no destructive migration of the corpus required. *)

From MashinGov Require Import Governance.
From MashinGov Require Import TrustSpecParam.
From Coq Require Import List.
Import ListNotations.

Section ParametricCapstone.

  Variable Cap : Type.
  Variable subsumes : Cap -> Cap -> bool.
  (** The order is reflexive (required for self-grant). *)
  Hypothesis subsumes_refl : forall c, subsumes c c = true.
  Variable untrusted_caps : list Cap.
  Variable tested_caps : list Cap.

  Theorem governed_capability_completeness :
    (* (1) Hierarchy: declaring a parent grants the subtree. *)
    (forall parent child declared,
       In parent declared ->
       subsumes parent child = true ->
       cap_granted Cap subsumes child declared = true)
    /\
    (* (2) Deny overrides grant. *)
    (forall cap allowed denied,
       cap_denied Cap subsumes cap denied = true ->
       cap_effective Cap subsumes cap allowed denied = false)
    /\
    (* (3) Extensible blocking: any ungranted capability is denied at
       Untrusted -- for any vocabulary, no per-capability proof. *)
    (forall cap declared,
       cap_granted Cap subsumes cap untrusted_caps = false ->
       capability_allowed_h Cap subsumes untrusted_caps tested_caps
         Untrusted cap declared = false)
    /\
    (* (4) Reflexive self-grant. *)
    (forall cap declared,
       In cap declared -> cap_granted Cap subsumes cap declared = true)
    /\
    (* (5) Granted-and-not-denied is effective. *)
    (forall cap allowed denied,
       cap_granted Cap subsumes cap allowed = true ->
       cap_denied Cap subsumes cap denied = false ->
       cap_effective Cap subsumes cap allowed denied = true).
  Proof.
    repeat split.
    - exact (parent_grants_child Cap subsumes).
    - exact (deny_overrides_grant Cap subsumes).
    - exact (untrusted_blocks_ungranted Cap subsumes untrusted_caps tested_caps).
    - exact (declared_grants_self Cap subsumes subsumes_refl).
    - exact (effective_when_granted_not_denied Cap subsumes).
  Qed.

End ParametricCapstone.
