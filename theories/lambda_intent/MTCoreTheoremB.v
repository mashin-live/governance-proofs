(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTCoreTheoremB: Theorem B, As One Statement

    The Intent-Machine Correspondence for MT_core, bundled: one
    theorem quantified over every well-formed machine and every
    policy set, collecting

    - B1  (static):  the machine's declared capability header IS
          the elaborated term's effect type, and a capability
          absent from the header occurs NOWHERE in the term;
    - B2  (dynamic): the machine's text and the policy COMPUTE the
          entire run — final value, ledger, trace — the calculus
          realizes exactly that run, the trace's governance labels
          are exactly the machine's action steps in order with the
          policy's decisions, and the effects are exactly the
          allowed actions;
    - B3  (all runs): in EVERY run, every governance decision is at
          a declared class and every effect carries an Allow record.

    In one sentence: **the machine you read is the authority it
    has, the run it performs, and the record it leaves.**

    Axiom note: inherits the calculus's disclosed realize-oracle
    trust base through B2/B3 (the exact-sequence trace equalities
    themselves are axiom-free; see MTCoreCorrespondence.v).

    Reference: extension program (theorem B) in
    docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool.

From MashinGov.lambda_intent Require Import
  Syntax Typing Semantics Metatheory
  MTCore MTCoreTransfer MTCoreCorrespondence.

Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Theorem mtcore_theorem_B :
  forall (m : mt_machine) (tys : list ty) (T : ty) (ps : policy_set),
    steps_ty nil (mm_steps m) = Some tys ->
    last_error tys = Some T ->
    steps_caps_ok (mm_caps m) (mm_steps m) = true ->
    mm_steps m <> nil ->

    (* B1: the header is the machine's authority — statically *)
    has_type nil (elab m) T (mm_caps m)
    /\ (forall k,
          cap_mem k (mm_caps m) = false ->
          contains_ask_k (elab m) k = false)

    (* B2: the text and the policy compute the run — exactly *)
    /\ (exists v ledger tr,
          run_flow ps nil nil (mm_steps m) = (v, ledger, tr)
          /\ multi_step (mk_config (elab m) ps nil nil)
                        (mk_config v ps ledger tr)
          /\ value v
          /\ gov_pairs tr = action_pairs ps (mm_steps m)
          /\ eff_classes tr = allowed_classes ps (mm_steps m))

    (* B3: every run is confined and mediated *)
    /\ (forall c',
          multi_step (mk_config (elab m) ps nil nil) c' ->
          (forall k d r,
             In (LGov k d r) (cfg_trace c') ->
             cap_mem k (mm_caps m) = true)
          /\ (forall k v0,
                In (LEff k v0) (cfg_trace c') ->
                exists r, In (LGov k GovAllow r) (cfg_trace c'))).
Proof.
  intros m tys T ps Hty Hlast Hcaps Hne.
  repeat split.
  - (* B1: typing at the declared header *)
    apply (elaboration_preserves_declared_authority m tys T);
      assumption.
  - (* B1: header honesty *)
    intros k Hk.
    apply (machine_header_honest m tys T k); assumption.
  - (* B2: the computed run is the actual run *)
    destruct (run_flow ps nil nil (mm_steps m))
      as [[v ledger] tr] eqn:Hrun.
    exists v, ledger, tr.
    destruct (machine_runs m tys ps v ledger tr Hty Hne Hrun)
      as [Hms Hval].
    repeat split; auto.
    + eapply run_flow_gov_exact; eauto.
    + eapply run_flow_eff_allowed; eauto.
  - (* B3: confinement (repeat split introduced c' and the run) *)
    intros k d r Hin.
    eapply (machine_run_confined m tys T Hty Hlast Hcaps Hne);
      eauto.
  - (* B3: mediation *)
    intros k v0 Hin.
    eapply (machine_effects_authorized m); eauto.
Qed.

(** The theorem instantiates on the demo machine, concretely. *)
Example theorem_B_demo :
  exists T,
    has_type nil (elab demo_machine) T (mm_caps demo_machine).
Proof.
  exists (TResponse CapNetwork).
  exact demo_machine_typed.
Qed.
