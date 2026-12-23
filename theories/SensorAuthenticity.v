(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * SensorAuthenticity: a sense is attributable to its sensor, and only to it

    Governed perception, step 5b. The sensor twin of [StandingAuthenticity]:
    where that module proves a ledger step's [by] (the standing that
    answered) is bound to the answerer's registered key and cannot be forged,
    this one proves an admitted sense's provenance (the sensor that observed)
    is bound to the sensor's registered key and cannot be forged -- by the
    operator (who holds only the computer key) or by another sensor (who
    holds only its own key) -- and that registration, rotation and
    revocation are chain events whose ORDER the admission decision respects.

    Same abstract style as StandingAuthenticity.v / HashChainSpec.v: Ed25519
    is not modelled; the signature scheme is parameterized with one
    unforgeability assumption (EUF-CMA, [sig_unforgeable]) and the
    registration relation with two structural assumptions
    ([registration_functional], [computer_key_distinct]). The kernel's
    admission decision [RuntimeVocab.rv_admit_sense] takes the verified bit
    as an INPUT; here that bit is given its meaning: it is the host's
    verification of the envelope's signature against the key the registry
    log makes active for that sensor at that seq.

    The three key families the contract names (section 5b) are kept
    distinct by the assumptions: the operator's cell key signs record
    events; a sensor's key signs senses; no party can manufacture another's
    assertion.

    Key theorems:
    - [attribution_sound]                (T1) a verifying envelope was produced by
                                              the holder of the sensor's registered key.
    - [operator_cannot_forge_sensor]     (T2) any verifying envelope was produced with a
                                              registered key distinct from the computer
                                              key, so the operator cannot mint a sense.
    - [sensor_cannot_forge_another]      (T3) attributing an envelope to sensor s needs
                                              s's unique registered key: no other sensor,
                                              holding only its own key, can forge it.
    - [no_replay]                        (T4) the signed payload is bound to (sensor,
                                              seq, kind, computer, class, source_time):
                                              a different place is a different message.
    - [admitted_attributed_within_scope] (T5) an ADMITTED envelope whose signature
                                              verified is attributable to its registered
                                              sensor's key holder, within that
                                              registration's scope (bound computer,
                                              emittable kind), not revoked, not the
                                              operator.
    - [revocation_refuses_later]         (T6) an envelope after a revocation row is
                                              refused SensorRevoked, whatever it claims.
    - [rotation_old_key_refused_after_handover],
      [rotation_new_key_verifies_from_handover],
      [rotation_keeps_old_key_before_handover]
                                         (T7) after a rotation row, the old key no
                                              longer verifies from the handover seq and
                                              the new key does; below the handover the
                                              old key still verifies (no stranded
                                              in-flight senses).
    - [registry_event_recorded], [registry_tamper_detected]
                                         (T8) registration / rotation / revocation are
                                              chain events: appending one keeps the chain
                                              valid; altering one breaks it. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import RuntimeVocab.
From MashinGov Require Import HashChainSpec.

From Coq Require Import List Bool Arith String.
Import ListNotations.
Open Scope string_scope.

Section SensorAuthenticity.

  (* ================================================================= *)
  (* The abstract signature scheme (as StandingAuthenticity.v)           *)
  (* ================================================================= *)

  Variable Key SecretKey Sig Payload : Type.
  Variable key_pair : SecretKey -> Key -> Prop.
  Variable produced_with : SecretKey -> Payload -> Sig -> Prop.
  Variable verify : Key -> Payload -> Sig -> bool.

  (** EUF-CMA, abstracted: a verifying signature could only have been
      produced by the holder of the matching secret key. *)
  Hypothesis sig_unforgeable :
    forall k m s, verify k m s = true ->
      exists sk, key_pair sk k /\ produced_with sk m s.

  (** Decidable key identity (the host compares key ids). *)
  Variable key_eqb : Key -> Key -> bool.
  Hypothesis key_eqb_eq : forall a b, key_eqb a b = true <-> a = b.

  (* ================================================================= *)
  (* Registration                                                        *)
  (* ================================================================= *)

  (** A sensor's public key is on record. *)
  Variable registered_key : string -> Key -> Prop.

  (** The computer (cell) key: signs every record EVENT; never a sensor key. *)
  Variable computer_key : Key.

  Hypothesis registration_functional :
    forall s k1 k2, registered_key s k1 -> registered_key s k2 -> k1 = k2.

  Hypothesis computer_key_distinct :
    forall s k, registered_key s k -> k <> computer_key.

  (* ================================================================= *)
  (* The signed payload: the canonical envelope (contract section 6)     *)
  (* ================================================================= *)

  (** The wire fields the canonical JSON carries (everything but the
      signature and the host-side verified bit). *)
  Definition wire_fields (env : SenseEnvelope)
    : string * SenseClass * string * string * nat * nat :=
    (env_kind env, env_class env, env_sensor env, env_computer env, env_seq env, env_source_time env).

  Variable encode : SenseEnvelope -> Payload.

  (** The declared vocabulary the host holds for the installed kits (ADR
      2026-10-23): the admission decision reads a kit-declared [app.*] kind's
      class from it. Attribution does not depend on it. *)
  Variable declared : list (string * SenseClass).

  (** Canonical encoding is injective on the wire fields. *)
  Hypothesis encode_injective :
    forall e1 e2, encode e1 = encode e2 -> wire_fields e1 = wire_fields e2.

  (** An envelope's signature is valid when the key registered for the
      sensor it names verifies the canonical envelope. *)
  Definition envelope_valid (env : SenseEnvelope) (sig : Sig) : Prop :=
    exists k, registered_key (env_sensor env) k /\ verify k (encode env) sig = true.

  (* ================================================================= *)
  (* T1 -- Attribution soundness                                          *)
  (* ================================================================= *)

  Theorem attribution_sound :
    forall env sig,
      envelope_valid env sig ->
      exists sk k,
        registered_key (env_sensor env) k
        /\ key_pair sk k
        /\ produced_with sk (encode env) sig.
  Proof.
    intros env sig [k [Hreg Hver]].
    apply sig_unforgeable in Hver. destruct Hver as [sk [Hkp Hpw]].
    exists sk, k. repeat split; assumption.
  Qed.

  (* ================================================================= *)
  (* T2 -- The operator cannot forge a sensor                             *)
  (* ================================================================= *)

  Theorem operator_cannot_forge_sensor :
    forall env sig,
      envelope_valid env sig ->
      exists sk k,
        registered_key (env_sensor env) k
        /\ key_pair sk k
        /\ produced_with sk (encode env) sig
        /\ k <> computer_key.
  Proof.
    intros env sig [k [Hreg Hver]].
    pose proof (computer_key_distinct _ _ Hreg) as Hne.
    apply sig_unforgeable in Hver. destruct Hver as [sk [Hkp Hpw]].
    exists sk, k. repeat split; assumption.
  Qed.

  (* ================================================================= *)
  (* T3 -- A sensor cannot forge another                                  *)
  (* ================================================================= *)

  (** To attribute a valid envelope to sensor [s], the producer must hold
      [s]'s (unique) registered key; another sensor, holding only its own
      key, cannot. *)
  Theorem sensor_cannot_forge_another :
    forall env sig k,
      registered_key (env_sensor env) k ->
      envelope_valid env sig ->
      exists sk, key_pair sk k /\ produced_with sk (encode env) sig.
  Proof.
    intros env sig k Hk [k' [Hreg' Hver']].
    pose proof (registration_functional _ _ _ Hk Hreg') as Heq. subst k'.
    apply sig_unforgeable in Hver'. destruct Hver' as [sk [Hkp Hpw]].
    exists sk. split; assumption.
  Qed.

  (* ================================================================= *)
  (* T4 -- Place binding (no replay onto another place)                   *)
  (* ================================================================= *)

  (** A signature over one envelope is over a different message than any
      envelope with different wire fields: a captured envelope cannot be
      re-signed onto another seq, kind, computer or time. (Replay of the
      SAME envelope is the freshness window's and the duplicate check's job:
      [RuntimeVocab.rv_replay_outside_window_refused] and the Duplicate
      reason.) *)
  Theorem no_replay :
    forall env env',
      wire_fields env <> wire_fields env' ->
      encode env <> encode env'.
  Proof.
    intros env env' Hne Heq. apply Hne. apply encode_injective. exact Heq.
  Qed.

  (* ================================================================= *)
  (* T5 -- Admission composes with attribution                            *)
  (* ================================================================= *)

  (** An admitted envelope whose signature verified is attributable to the
      holder of its registered sensor key, within the registration's scope:
      the sensor is registered and not revoked, the computer is the bound
      one, the kind is one it may emit and is in the vocabulary, and the key
      is not the operator's. The emit-side twin of grant-what-you-name,
      composed with the unforgeability side. *)
  Theorem admitted_attributed_within_scope :
    forall registry ra window seen env sig,
      envelope_valid env sig ->
      RuntimeVocab.rv_admit_sense declared registry ra window seen env = Admit ->
      exists sc sk k,
        RuntimeVocab.rv_find_sensor registry (env_sensor env) = Some sc
        /\ ss_revoked sc = false
        /\ ss_computer sc = env_computer env
        /\ ss_tenant sc = env_tenant env
        /\ In (env_kind env) (ss_kinds sc)
        /\ RuntimeVocab.rv_kind_class declared (env_kind env) = Some (env_class env)
        /\ env_sig_verified env = true
        /\ registered_key (env_sensor env) k
        /\ key_pair sk k
        /\ produced_with sk (encode env) sig
        /\ k <> computer_key.
  Proof.
    intros registry ra window seen env sig Hvalid Had.
    destruct (RuntimeVocab.rv_admit_sense_no_amplification declared registry ra window seen env Had)
      as [sc [Hfind [Hrev [Hver [Hcomp [Hten [Hkind [Hclass _]]]]]]]].
    destruct (operator_cannot_forge_sensor env sig Hvalid) as [sk [k [Hreg [Hkp [Hpw Hne]]]]].
    exists sc, sk, k. repeat split; assumption.
  Qed.

  (** An admitted envelope's verified bit was true: the kernel never admits
      an unverified signature (by name, before anything else). *)
  Theorem admitted_implies_verified :
    forall registry ra window seen env,
      RuntimeVocab.rv_admit_sense declared registry ra window seen env = Admit ->
      env_sig_verified env = true.
  Proof.
    intros registry ra window seen env Had.
    destruct (RuntimeVocab.rv_admit_sense_no_amplification declared registry ra window seen env Had)
      as [sc [_ [_ [Hver _]]]]. exact Hver.
  Qed.

  (* ================================================================= *)
  (* T6 / T7 -- Registration, rotation, revocation as ordered events      *)
  (* ================================================================= *)

  (** The registry LOG: registration (key, bound computer, emittable
      kinds), rotation (old key, new key, the seq at which the new key takes
      over), revocation. Each is a recorded event under the owner's standing
      (contract 5b); the kernel's registry [list SensorScope] and the active
      key per (sensor, seq) are both DERIVED from the log, in order. *)
  Inductive RegistryEvent :=
    | RegRegistered (sensor computer tenant : string) (kinds : list string) (k : Key)
    | RegRotated    (sensor : string) (old new : Key) (handover_seq : nat)
    | RegRevoked    (sensor : string).

  Definition set_revoked (s : string) (sc : SensorScope) : SensorScope :=
    if String.eqb (ss_sensor sc) s
    then mk_sensor_scope (ss_sensor sc) (ss_computer sc) (ss_tenant sc) (ss_kinds sc) true
    else sc.

  (** One event applied to the kernel's registry. A re-registration replaces
      the sensor's scope (fresh key, fresh seq per contract section 2);
      rotation does not change the scope; revocation flags it. *)
  Definition apply_reg (reg : list SensorScope) (e : RegistryEvent) : list SensorScope :=
    match e with
    | RegRegistered s c t ks _ =>
        mk_sensor_scope s c t ks false :: filter (fun sc => negb (String.eqb (ss_sensor sc) s)) reg
    | RegRotated _ _ _ _ => reg
    | RegRevoked s => map (set_revoked s) reg
    end.

  Definition registry_of (log : list RegistryEvent) : list SensorScope :=
    fold_left apply_reg log nil.

  Lemma registry_of_app :
    forall log e, registry_of (log ++ [e]) = apply_reg (registry_of log) e.
  Proof. intros log e. unfold registry_of. rewrite fold_left_app. reflexivity. Qed.

  (** The ACTIVE key for (sensor, seq) after a log: the last registration's
      key, replaced by each later rotation whose handover seq is at or below
      [seq]. *)
  Fixpoint key_for_aux (cur : option Key) (sensor : string) (seq : nat)
    (log : list RegistryEvent) : option Key :=
    match log with
    | nil => cur
    | RegRegistered s _ _ _ k :: rest =>
        key_for_aux (if String.eqb s sensor then Some k else cur) sensor seq rest
    | RegRotated s _ new h :: rest =>
        key_for_aux (if andb (String.eqb s sensor) (Nat.leb h seq) then Some new else cur)
          sensor seq rest
    | RegRevoked _ :: rest => key_for_aux cur sensor seq rest
    end.

  Definition key_for (log : list RegistryEvent) (sensor : string) (seq : nat) : option Key :=
    key_for_aux None sensor seq log.

  Lemma key_for_aux_app :
    forall l1 l2 cur sensor seq,
      key_for_aux cur sensor seq (l1 ++ l2) = key_for_aux (key_for_aux cur sensor seq l1) sensor seq l2.
  Proof.
    induction l1 as [| e rest IH]; intros l2 cur sensor seq.
    - reflexivity.
    - destruct e; cbn; apply IH.
  Qed.

  (** THE MEANING OF THE VERIFIED BIT: the host verifies the envelope's
      signature against the key the log makes active for its sensor at its
      seq. This is the bit [rv_admit_sense] consumes. *)
  Definition verified_against (log : list RegistryEvent) (env : SenseEnvelope) (signed_with : Key) : bool :=
    match key_for log (env_sensor env) (env_seq env) with
    | Some k => key_eqb k signed_with
    | None => false
    end.

  Definition with_sig (env : SenseEnvelope) (b : bool) : SenseEnvelope :=
    mk_sense_envelope (env_kind env) (env_class env) (env_sensor env) (env_computer env)
      (env_tenant env) (env_seq env) (env_source_time env) b.

  (** Admission of an envelope signed with [k], against a log: the kernel
      decision on the envelope with its verified bit set by the host. *)
  Definition admit_signed (log : list RegistryEvent) (ra window : nat)
    (seen : list (string * nat)) (env : SenseEnvelope) (signed_with : Key) : AdmissionDecision :=
    RuntimeVocab.rv_admit_sense declared (registry_of log) ra window seen
      (with_sig env (verified_against log env signed_with)).

  (* --- T6: revocation --- *)

  Lemma set_revoked_hit :
    forall s sc, String.eqb (ss_sensor sc) s = true ->
      set_revoked s sc = mk_sensor_scope (ss_sensor sc) (ss_computer sc) (ss_tenant sc) (ss_kinds sc) true.
  Proof. intros s sc E. unfold set_revoked. rewrite E. reflexivity. Qed.

  Lemma set_revoked_miss :
    forall s sc, String.eqb (ss_sensor sc) s = false -> set_revoked s sc = sc.
  Proof. intros s sc E. unfold set_revoked. rewrite E. reflexivity. Qed.

  Lemma find_after_revoke :
    forall reg s sc,
      RuntimeVocab.rv_find_sensor reg s = Some sc ->
      RuntimeVocab.rv_find_sensor (map (set_revoked s) reg) s
        = Some (mk_sensor_scope (ss_sensor sc) (ss_computer sc) (ss_tenant sc) (ss_kinds sc) true).
  Proof.
    unfold RuntimeVocab.rv_find_sensor.
    induction reg as [| x rest IH]; intros s sc Hfind.
    - discriminate Hfind.
    - cbn [find] in Hfind.
      change (map (set_revoked s) (x :: rest)) with (set_revoked s x :: map (set_revoked s) rest).
      destruct (String.eqb (ss_sensor x) s) eqn:E.
      + injection Hfind as ->.
        rewrite (set_revoked_hit s sc E). cbn [find]. cbn [ss_sensor]. rewrite E. reflexivity.
      + rewrite (set_revoked_miss s x E). cbn [find]. rewrite E. apply IH. exact Hfind.
  Qed.

  (** An envelope arriving after a revocation row for its sensor is refused
      [SensorRevoked], whatever it claims and however it is signed, once the
      sensor is known and the signature bit is set -- and even an envelope
      whose signature VERIFIES against the (still logged) key is refused,
      because revocation is checked before scope, kind and freshness. *)
  Theorem revocation_refuses_later :
    forall log ra window seen env sc b,
      RuntimeVocab.rv_find_sensor (registry_of log) (env_sensor env) = Some sc ->
      RuntimeVocab.rv_admit_sense declared (registry_of (log ++ [RegRevoked (env_sensor env)]))
        ra window seen (with_sig env b)
        = (if b then Refuse SensorRevoked else Refuse BadSignature).
  Proof.
    intros log ra window seen env sc b Hfind.
    rewrite registry_of_app. cbn.
    pose proof (find_after_revoke (registry_of log) (env_sensor env) sc Hfind) as Hfind'.
    unfold RuntimeVocab.rv_admit_sense. unfold with_sig at 1. cbn.
    unfold with_sig in Hfind'. cbn in Hfind'.
    rewrite Hfind'. destruct b; reflexivity.
  Qed.

  (** Rows before the revocation are untouched: the registry is derived from the
      log PREFIX each earlier envelope was decided against, and the log is
      append-only (T8), so an earlier decision cannot be rewritten by a later
      revocation row. *)
  Corollary revocation_refuses_verified :
    forall log ra window seen env sc,
      RuntimeVocab.rv_find_sensor (registry_of log) (env_sensor env) = Some sc ->
      RuntimeVocab.rv_admit_sense declared (registry_of (log ++ [RegRevoked (env_sensor env)]))
        ra window seen (with_sig env true) = Refuse SensorRevoked.
  Proof. intros. apply (revocation_refuses_later log ra window seen env sc true H). Qed.

  (* --- T7: rotation --- *)

  Lemma key_for_app_rotation :
    forall log s old new h seq,
      key_for (log ++ [RegRotated s old new h]) s seq
        = if Nat.leb h seq then Some new else key_for log s seq.
  Proof.
    intros log s old new h seq. unfold key_for. rewrite key_for_aux_app. cbn.
    rewrite String.eqb_refl. cbn. destruct (Nat.leb h seq); reflexivity.
  Qed.

  (** From the handover seq on, the OLD key no longer verifies (old <> new). *)
  Theorem rotation_old_key_refused_after_handover :
    forall log ra window seen env old new h sc,
      old <> new ->
      h <= env_seq env ->
      RuntimeVocab.rv_find_sensor (registry_of log) (env_sensor env) = Some sc ->
      admit_signed (log ++ [RegRotated (env_sensor env) old new h]) ra window seen env old
        = Refuse BadSignature.
  Proof.
    intros log ra window seen env old new h sc Hne Hh Hfind.
    unfold admit_signed, verified_against.
    rewrite key_for_app_rotation.
    assert (Hleb : Nat.leb h (env_seq env) = true) by (apply Nat.leb_le; exact Hh).
    rewrite Hleb.
    assert (Hk : key_eqb new old = false).
    { destruct (key_eqb new old) eqn:E; [| reflexivity].
      apply key_eqb_eq in E. subst. contradiction. }
    rewrite Hk. rewrite registry_of_app. cbn.
    unfold RuntimeVocab.rv_admit_sense. unfold with_sig. cbn. rewrite Hfind. reflexivity.
  Qed.

  (** From the handover seq on, the NEW key verifies; the envelope is then
      admitted exactly when every other check passes. *)
  Theorem rotation_new_key_verifies_from_handover :
    forall log env old new h,
      h <= env_seq env ->
      verified_against (log ++ [RegRotated (env_sensor env) old new h]) env new = true.
  Proof.
    intros log env old new h Hh. unfold verified_against.
    rewrite key_for_app_rotation.
    assert (Hleb : Nat.leb h (env_seq env) = true) by (apply Nat.leb_le; exact Hh).
    rewrite Hleb. apply key_eqb_eq. reflexivity.
  Qed.

  Theorem rotation_new_key_admits_from_handover :
    forall log ra window seen env old new h,
      h <= env_seq env ->
      RuntimeVocab.rv_admit_checks declared (registry_of log) ra window seen (with_sig env true) = true ->
      admit_signed (log ++ [RegRotated (env_sensor env) old new h]) ra window seen env new = Admit.
  Proof.
    intros log ra window seen env old new h Hh Hchecks.
    unfold admit_signed.
    rewrite (rotation_new_key_verifies_from_handover log env old new h Hh).
    rewrite registry_of_app. cbn.
    apply RuntimeVocab.rv_admit_sense_admit_iff. exact Hchecks.
  Qed.

  (** Below the handover seq the rotation changes nothing: an in-flight
      envelope signed with the old key still verifies as it did. *)
  Theorem rotation_keeps_old_key_before_handover :
    forall log env old new h k,
      env_seq env < h ->
      verified_against (log ++ [RegRotated (env_sensor env) old new h]) env k
        = verified_against log env k.
  Proof.
    intros log env old new h k Hlt. unfold verified_against.
    rewrite key_for_app_rotation.
    assert (Hleb : Nat.leb h (env_seq env) = false) by (apply Nat.leb_gt; exact Hlt).
    rewrite Hleb. reflexivity.
  Qed.

  (** Registration makes the sensor known with its scope and not revoked. *)
  Theorem registration_makes_known :
    forall log s c t ks k,
      RuntimeVocab.rv_find_sensor (registry_of (log ++ [RegRegistered s c t ks k])) s
        = Some (mk_sensor_scope s c t ks false)
      /\ key_for (log ++ [RegRegistered s c t ks k]) s 0 = Some k.
  Proof.
    intros log s c t ks k. split.
    - rewrite registry_of_app. cbn. unfold RuntimeVocab.rv_find_sensor. cbn.
      rewrite String.eqb_refl. reflexivity.
    - unfold key_for. rewrite key_for_aux_app. cbn. rewrite String.eqb_refl. reflexivity.
  Qed.

  (** An unregistered sensor is refused whatever it signs with: a push with
      no registration is never a sense (contract section 5). *)
  Theorem unregistered_refused :
    forall log ra window seen env k,
      RuntimeVocab.rv_find_sensor (registry_of log) (env_sensor env) = None ->
      admit_signed log ra window seen env k = Refuse UnregisteredSensor.
  Proof.
    intros log ra window seen env k Hnone. unfold admit_signed.
    apply RuntimeVocab.rv_unregistered_refuses. unfold with_sig. cbn. exact Hnone.
  Qed.

  (* ================================================================= *)
  (* T8 -- Registry events are chain events                               *)
  (* ================================================================= *)

  Variable Hash : Type.
  Variable genesis_hash : Hash.
  Variable EventData : Type.
  Variable compute_hash : EventData -> Hash -> Hash.
  Hypothesis hash_injective :
    forall d1 d2 p1 p2, compute_hash d1 p1 = compute_hash d2 p2 -> d1 = d2 /\ p1 = p2.
  Variable encode_reg : RegistryEvent -> EventData.

  Definition RegistryChain := list (ChainEvent Hash EventData).

  Definition registry_chain_valid (chain : RegistryChain) (head : Hash) : Prop :=
    chain_valid Hash genesis_hash EventData compute_hash chain head.

  (** Registering, rotating or revoking a sensor appends one event to a
      valid chain and keeps it valid (the registration row is a recorded
      decision under the owner's standing). *)
  Theorem registry_event_recorded :
    forall (chain : RegistryChain) (head : Hash) (e : RegistryEvent),
      registry_chain_valid chain head ->
      let data := encode_reg e in
      let new_hash := compute_hash data head in
      registry_chain_valid
        (chain ++ mk_chain_event Hash EventData data head new_hash :: nil)%list new_hash.
  Proof.
    intros chain head e Hvalid. cbn. unfold registry_chain_valid.
    apply chain_valid_append. exact Hvalid.
  Qed.

  (** A recorded registry event cannot be altered after the fact without
      breaking the chain: a revocation cannot be un-revoked, a scope cannot
      be widened, a rotation's handover cannot be moved. *)
  Theorem registry_tamper_detected :
    forall (ce : ChainEvent Hash EventData) (d' : EventData),
      event_well_formed Hash EventData compute_hash ce ->
      d' <> ce_data Hash EventData ce ->
      ce_hash Hash EventData ce <> compute_hash d' (ce_prev_hash Hash EventData ce).
  Proof.
    intros ce d' Hwf Hne.
    apply (chain_tamper_detected Hash EventData compute_hash hash_injective ce d' Hwf Hne).
  Qed.

End SensorAuthenticity.
