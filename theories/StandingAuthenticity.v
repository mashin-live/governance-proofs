(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * StandingAuthenticity: the `by` on a ledger step is authentic

    Formalizes the standing-authenticity property behind Tier 0 item 6
    (MashinCore.Ledger.AnswerToken) and GAP-4705: a ledger step's [by]
    (the standing that answered) is bound to the answerer's registered
    key and cannot be forged. This upgrades standing from "enforced"
    to "proven".

    This is an ABSTRACT specification in the exact style of
    [HashChainSpec.v]: it does not model Ed25519 internals. It
    parameterizes over an abstract signature scheme with a single
    unforgeability assumption (EUF-CMA), and over a registration
    relation with two structural assumptions, then proves the six
    authenticity theorems relative to those named assumptions --
    just as HashChainSpec proves tamper-detection relative to
    [hash_injective].

    The two load-bearing assumptions (the whole trust of the result):
    - [sig_unforgeable]  : a verifying signature could only be
                           produced by the holder of the matching
                           secret key (EUF-CMA, abstracted).
    - [registration_functional] + [operator_key_distinct] : each
                           principal has one registered answer key,
                           and the operator/computer key is nobody's
                           registered answer key.

    Two structural (canonical-encoding) assumptions, in the same
    spirit as HashChainSpec's abstract [compute_hash] domain:
    - [encode_injective] : the canonical (exec, index, by) encoding is
                           injective (place-binding / anti-replay).
    - [embed_injective]  : [by] is carried injectively into the event
                           data the hash chain covers (chain
                           integration of [by]).

    Key theorems:
    - [attribution_sound]            (T1) a verifying token was produced
                                          by the holder of the standing's
                                          registered key.
    - [operator_cannot_forge_owner]  (T2) any valid token was produced by
                                          the secret of a registered key
                                          distinct from the computer key,
                                          so the operator (holding only the
                                          computer key) cannot mint it.
    - [cross_tenant_non_forgeability] (T3) attributing a token to p requires
                                          p's unique registered key: no other
                                          principal can forge p's answer.
    - [no_replay]                    (T4) a token is bound to its place; the
                                          same signature at another (exec,idx)
                                          is over a different message.
    - [mandatory_for_human_grant]    (T5) a human/grant step is well-formed
                                          only if it carries a valid token.
    - [by_is_tamper_evident]         (T6) changing [by] changes the hashed
                                          event data, so the chain detects it. *)

From MashinGov Require Import Prelude.

Section StandingAuthenticity.

  (* ================================================================= *)
  (* The Standing object (the [by])                                      *)
  (* ================================================================= *)

  (** The source of an answer. Mirrors the [by.source] discriminant.
      [Operator] is the always-running runtime/computer identity; it is
      explicitly NOT a registered answer identity (see
      [operator_key_distinct]), which is what makes T2 non-vacuous. *)
  Inductive Source :=
  | Human | Grant | Norm | World | Kore | Operator.

  (** Who answered. Reuses the abstract principal notion (cf.
      [CapabilityComposition.is_principal]). *)
  Variable Principal : Type.

  (** What a standing may answer for -- its authority bound. Abstract
      here (in the runtime, a [CapSet] from [EffectAlgebra]); carried so
      the hook to [AuthorityNonAmplification] is explicit in the record,
      even though the non-forgeability theorems do not depend on it. *)
  Variable CapSet : Type.

  Record Standing := mk_standing {
    st_source   : Source;
    st_identity : Principal;
    st_capacity : CapSet
  }.

  (* ================================================================= *)
  (* The abstract signature scheme                                       *)
  (* ================================================================= *)

  Variable Key SecretKey Sig Payload : Type.

  (** [key_pair sk k] : [sk] is the secret key matching public key [k]. *)
  Variable key_pair : SecretKey -> Key -> Prop.

  (** [produced_with sk m s] : signature [s] over message [m] was
      produced with secret key [sk]. *)
  Variable produced_with : SecretKey -> Payload -> Sig -> Prop.

  (** Signature verification. *)
  Variable verify : Key -> Payload -> Sig -> bool.

  (** ** Unforgeability (EUF-CMA), abstracted.

      A verifying signature could only have been produced by the holder
      of the secret key matching the public key. This is the signature
      analogue of HashChainSpec's [hash_injective]. *)
  Hypothesis sig_unforgeable :
    forall k m s, verify k m s = true ->
      exists sk, key_pair sk k /\ produced_with sk m s.

  (* ================================================================= *)
  (* The registration relation (resolves the item-6 key model)           *)
  (* ================================================================= *)

  (** A principal's public answer key is on record. *)
  Variable registered : Principal -> Key -> Prop.

  (** The operator/computer key, held by the always-running runtime
      process. [Crypto.LedgerSigner] signs every EVENT with it. *)
  Variable computer_key : Key.

  (** Each principal has at most one registered answer key. *)
  Hypothesis registration_functional :
    forall p k1 k2, registered p k1 -> registered p k2 -> k1 = k2.

  (** The load-bearing decision (standing-answer-key-registration:1,
      founder 2026-09-16): the owner's ANSWER key is a device-held key
      distinct from the computer EVENT-signing key. Formally: the
      computer key is nobody's registered answer key. Without this, the
      operator could sign a consent AS the owner and T2 is vacuous. *)
  Hypothesis operator_key_distinct :
    forall p k, registered p k -> k <> computer_key.

  (* ================================================================= *)
  (* The token: place-bound, standing-bound                              *)
  (* ================================================================= *)

  Variable ExecId : Type.

  (** The canonical answer payload binds the place (execution, event
      index) and the standing. Corresponds to signing over
      (execution_id, event_index, by). *)
  Variable encode : ExecId * nat * Standing -> Payload.
  Hypothesis encode_injective :
    forall x y, encode x = encode y -> x = y.

  Definition payload (exec : ExecId) (idx : nat) (b : Standing) : Payload :=
    encode (exec, idx, b).

  Record AnswerToken := mk_token {
    at_standing : Standing;
    at_sig      : Sig
  }.

  (** A token is valid at a place if the standing's registered key
      verifies the place-and-standing-bound signature. *)
  Definition token_valid (exec : ExecId) (idx : nat) (t : AnswerToken) : Prop :=
    exists k, registered (st_identity (at_standing t)) k
           /\ verify k (payload exec idx (at_standing t)) (at_sig t) = true.

  (* ================================================================= *)
  (* T1 -- Attribution soundness                                         *)
  (* ================================================================= *)

  (** A verifying token was produced by the holder of the standing's
      registered key. *)
  Theorem attribution_sound :
    forall exec idx t,
      token_valid exec idx t ->
      exists sk k,
        registered (st_identity (at_standing t)) k
        /\ key_pair sk k
        /\ produced_with sk (payload exec idx (at_standing t)) (at_sig t).
  Proof.
    intros exec idx t Hv. unfold token_valid in Hv.
    destruct Hv as [k [Hreg Hver]].
    apply sig_unforgeable in Hver. destruct Hver as [sk [Hkp Hpw]].
    exists sk, k. repeat split; assumption.
  Qed.

  (* ================================================================= *)
  (* T2 -- The operator cannot forge the owner                           *)
  (* ================================================================= *)

  (** Any valid token was produced by the secret of a registered key
      that is NOT the computer key. The operator holds only the computer
      key, so it cannot mint a step attributed to an owner or user. *)
  Theorem operator_cannot_forge_owner :
    forall exec idx t,
      token_valid exec idx t ->
      exists sk k,
        registered (st_identity (at_standing t)) k
        /\ key_pair sk k
        /\ produced_with sk (payload exec idx (at_standing t)) (at_sig t)
        /\ k <> computer_key.
  Proof.
    intros exec idx t Hv. unfold token_valid in Hv.
    destruct Hv as [k [Hreg Hver]].
    pose proof (operator_key_distinct _ _ Hreg) as Hne.
    apply sig_unforgeable in Hver. destruct Hver as [sk [Hkp Hpw]].
    exists sk, k. repeat split; assumption.
  Qed.

  (* ================================================================= *)
  (* T3 -- Cross-tenant non-forgeability                                 *)
  (* ================================================================= *)

  (** To attribute a valid token to principal [p], the producer must hold
      [p]'s (unique, by [registration_functional]) registered key. So no
      other principal, holding only its own key, can forge [p]'s answer. *)
  Theorem cross_tenant_non_forgeability :
    forall exec idx t k,
      registered (st_identity (at_standing t)) k ->
      token_valid exec idx t ->
      exists sk,
        key_pair sk k
        /\ produced_with sk (payload exec idx (at_standing t)) (at_sig t).
  Proof.
    intros exec idx t k Hk Hv. unfold token_valid in Hv.
    destruct Hv as [k' [Hreg' Hver']].
    pose proof (registration_functional _ _ _ Hk Hreg') as Heq.
    subst k'.
    apply sig_unforgeable in Hver'. destruct Hver' as [sk [Hkp Hpw]].
    exists sk. split; assumption.
  Qed.

  (* ================================================================= *)
  (* T4 -- Place-binding (no replay)                                     *)
  (* ================================================================= *)

  (** A token's signed payload is bound to its (execution, index). The
      same standing at a different place is a different message, so a
      signature cannot be replayed onto another step. *)
  Theorem no_replay :
    forall exec idx exec' idx' t,
      token_valid exec idx t ->
      (exec, idx) <> (exec', idx') ->
      payload exec idx (at_standing t) <> payload exec' idx' (at_standing t).
  Proof.
    intros exec idx exec' idx' t _ Hneq Hpeq.
    unfold payload in Hpeq. apply encode_injective in Hpeq.
    inversion Hpeq. subst.
    apply Hneq. reflexivity.
  Qed.

  (* ================================================================= *)
  (* T5 -- Mandatory for human/grant                                     *)
  (* ================================================================= *)

  (** Human and grant answers require a token; norm/world/kore/operator
      carry none (their authority is the computer signature). *)
  Definition requires_token (s : Source) : bool :=
    match s with
    | Human | Grant => true
    | Norm | World | Kore | Operator => false
    end.

  (** A step's well-formedness: if its standing requires a token, the
      step must actually carry one, for this standing, valid at this
      place. *)
  Definition step_wf (exec : ExecId) (idx : nat)
                      (b : Standing) (ot : option AnswerToken) : Prop :=
    requires_token (st_source b) = true ->
      exists t, ot = Some t /\ at_standing t = b /\ token_valid exec idx t.

  (** A well-formed human/grant step necessarily carries a valid token. *)
  Theorem mandatory_for_human_grant :
    forall exec idx b ot,
      step_wf exec idx b ot ->
      st_source b = Human \/ st_source b = Grant ->
      exists t, ot = Some t /\ token_valid exec idx t.
  Proof.
    intros exec idx b ot Hwf Hsrc. unfold step_wf in Hwf.
    assert (requires_token (st_source b) = true) as Hrt.
    { destruct Hsrc as [H | H]; rewrite H; reflexivity. }
    specialize (Hwf Hrt). destruct Hwf as [t [Hot [Hst Htv]]].
    exists t. split; assumption.
  Qed.

  (* ================================================================= *)
  (* T6 -- Chain integration of [by] (tamper-evidence)                   *)
  (* ================================================================= *)

  (** [by] is carried injectively into the event data the hash chain
      covers. So distinct standings produce distinct event data;
      composed with [HashChainSpec.chain_tamper_detected], tampering
      with [by] breaks the chain. [EventData] is the same abstract event
      data HashChainSpec hashes. *)
  Variable EventData : Type.
  Variable embed : Standing -> EventData.
  Hypothesis embed_injective :
    forall b1 b2, embed b1 = embed b2 -> b1 = b2.

  Theorem by_is_tamper_evident :
    forall b1 b2, b1 <> b2 -> embed b1 <> embed b2.
  Proof.
    intros b1 b2 Hne Hembed.
    apply Hne. apply embed_injective. exact Hembed.
  Qed.

End StandingAuthenticity.
