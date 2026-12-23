(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * InterpreterParam: the governance interpreter over the parametric model.

    Mirrors [InterpreterSpec.interp_directive] (the spec-level
    [govern_and_execute]) but over the ABSTRACT capability model from
    TrustSpecParam: abstract capability type, abstract directives, the
    hierarchy-aware [capability_allowed_h] gate.

    Proves the interpreter-level governance invariants -- mediation
    (no effect without its capability granted), denial soundness,
    observability pass-through, hash-chain threading -- for ANY
    capability vocabulary and directive set. The runtime's richer and
    user-defined capabilities are covered with no new interpreter proof. *)

From MashinGov Require Import Governance.
From MashinGov Require Import TrustSpecParam.
From Coq Require Import String List.
Import ListNotations.

Section InterpreterParam.

  (** Hash chain parameters (as in InterpreterSpec). *)
  Variable Hash : Type.
  Variable genesis_hash : Hash.
  Variable compute_hash : string -> Hash -> Hash.

  (** Capability vocabulary + hierarchy + baselines (parameters). *)
  Variable Cap : Type.
  Variable subsumes : Cap -> Cap -> bool.
  Variable untrusted_caps : list Cap.
  Variable tested_caps : list Cap.

  (** Directives + the directive->capability map + a tag for hashing. *)
  Variable Dir : Type.
  Variable required_cap : Dir -> option Cap.
  Variable dir_tag : Dir -> string.

  Record PState := mk_pstate {
    ps_trust    : TrustLevel;
    ps_declared : list Cap;
    ps_prev_hash : Hash
  }.

  Inductive PDenial := PCapDenied (cap : Cap) (trust : TrustLevel).
  Inductive PStepResult :=
    | PStepOk (h : Hash) (st' : PState)
    | PStepDenied (r : PDenial).

  (** The governance gate for the current state (hierarchy-aware). *)
  Definition p_allowed (st : PState) (cap : Cap) : bool :=
    capability_allowed_h Cap subsumes untrusted_caps tested_caps
      (ps_trust st) cap (ps_declared st).

  (** Process one directive through the governance pipeline. *)
  Definition p_interp (d : Dir) (st : PState) : PStepResult :=
    match required_cap d with
    | None => PStepOk (ps_prev_hash st) st
    | Some cap =>
        if p_allowed st cap
        then let h := compute_hash (dir_tag d) (ps_prev_hash st) in
             PStepOk h (mk_pstate (ps_trust st) (ps_declared st) h)
        else PStepDenied (PCapDenied cap (ps_trust st))
    end.

  (** MEDIATION (the one invariant, interpreter level): if a directive
      runs (StepOk) and requires a capability, that capability was
      allowed. No effect without its capability granted. *)
  Theorem p_interp_mediates :
    forall d st h st' cap,
      required_cap d = Some cap ->
      p_interp d st = PStepOk h st' ->
      p_allowed st cap = true.
  Proof.
    intros d st h st' cap Hreq Hok. unfold p_interp in Hok.
    rewrite Hreq in Hok.
    destruct (p_allowed st cap) eqn:Ha; [ reflexivity | discriminate Hok ].
  Qed.

  (** DENIAL SOUNDNESS: a denial names a required, ungranted capability. *)
  Theorem p_interp_denial_sound :
    forall d st cap trust,
      p_interp d st = PStepDenied (PCapDenied cap trust) ->
      required_cap d = Some cap /\ p_allowed st cap = false.
  Proof.
    intros d st cap trust H. unfold p_interp in H.
    destruct (required_cap d) as [c|] eqn:Hreq.
    - destruct (p_allowed st c) eqn:Ha.
      + discriminate H.
      + inversion H; subst. split; [ reflexivity | exact Ha ].
    - discriminate H.
  Qed.

  (** OBSERVABILITY: a directive needing no capability always runs,
      leaving the state (and hash) unchanged. *)
  Theorem p_interp_observability :
    forall d st,
      required_cap d = None ->
      p_interp d st = PStepOk (ps_prev_hash st) st.
  Proof.
    intros d st H. unfold p_interp. rewrite H. reflexivity.
  Qed.

  (** HASH THREADING: when an effectful directive runs, the new hash is
      the chain extension and is recorded in the resulting state. *)
  Theorem p_interp_hash_threaded :
    forall d st cap h st',
      required_cap d = Some cap ->
      p_interp d st = PStepOk h st' ->
      h = compute_hash (dir_tag d) (ps_prev_hash st) /\ ps_prev_hash st' = h.
  Proof.
    intros d st cap h st' Hreq Hok. unfold p_interp in Hok.
    rewrite Hreq in Hok.
    destruct (p_allowed st cap) eqn:Ha.
    - inversion Hok; subst. split; reflexivity.
    - discriminate Hok.
  Qed.

  (** A denied directive does not advance the hash chain (no record of a
      non-event): denial carries no new hash. *)
  Theorem p_interp_denied_no_progress :
    forall d st r,
      p_interp d st = PStepDenied r ->
      exists cap, required_cap d = Some cap /\ p_allowed st cap = false.
  Proof.
    intros d st r H. unfold p_interp in H.
    destruct (required_cap d) as [c|] eqn:Hreq.
    - destruct (p_allowed st c) eqn:Ha.
      + discriminate H.
      + exists c. split; [ reflexivity | exact Ha ].
    - discriminate H.
  Qed.

End InterpreterParam.
