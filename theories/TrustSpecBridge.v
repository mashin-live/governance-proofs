(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * TrustSpecBridge: TrustSpec is an instance of the parametric core.

    Proves that the original fixed-vocabulary [TrustSpec.capability_allowed]
    is exactly the parametric [TrustSpecParam.capability_allowed] instantiated
    with TrustSpec's [Capability], [cap_eqb], and baseline sets.

    This establishes the migration is SOUND without modifying TrustSpec.v:
    the existing concrete theorems and every downstream module that depends
    on them remain valid, and we now know they are special cases of the
    general, extensible model. *)

From MashinGov Require TrustSpec.
From MashinGov Require TrustSpecParam.
From MashinGov Require Import Governance.

(** The flat membership check and the parametric one coincide. *)
Lemma cap_in_list_eq_member :
  forall c l,
    TrustSpec.cap_in_list c l
      = TrustSpecParam.cap_member TrustSpec.Capability TrustSpec.cap_eqb c l.
Proof.
  intros c l. induction l as [| x rest IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

(** TrustSpec's mediation function is the parametric instance. *)
Theorem trustspec_is_parametric_instance :
  forall tl cap declared,
    TrustSpec.capability_allowed tl cap declared
      = TrustSpecParam.capability_allowed
          TrustSpec.Capability TrustSpec.cap_eqb
          TrustSpec.untrusted_caps TrustSpec.tested_caps
          tl cap declared.
Proof.
  intros tl cap declared.
  unfold TrustSpec.capability_allowed, TrustSpecParam.capability_allowed.
  destruct tl; rewrite ?cap_in_list_eq_member; reflexivity.
Qed.
