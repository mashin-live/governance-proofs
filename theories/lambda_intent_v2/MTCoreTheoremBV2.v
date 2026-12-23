(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTCoreTheoremBV2: Theorem B for Data-Flowing Pipelines, As One Statement

    The Intent-Machine Correspondence for MT_core v2 — machines
    whose actions may consume earlier steps' outputs — bundled: one
    theorem quantified over every well-formed v2 machine and every
    policy set, collecting

    - B1  (static):  the machine's declared capability header IS
          the elaborated term's v2 effect type, and a capability
          absent from the header occurs NOWHERE in the term —
          action parameters included;
    - B2  (dynamic): the machine's text and the policy COMPUTE the
          entire run — final value, ledger, trace — the v2 calculus
          realizes exactly that run; the trace's governance CLASS
          sequence is the machine's action steps in order (a pure
          function of the text); and the effects are exactly the
          Allow-decided entries, in order;
    - B3  (all runs): in EVERY run, every governance decision is at
          a declared class and every effect carries an Allow record.

    In one sentence: **the machine you read is the authority it
    has, the run it performs, and the record it leaves — even when
    its actions consume what earlier steps produced.**

    Axiom note: inherits the calculus's disclosed realize-oracle
    trust base through B2/B3, exactly as v1's bundle does.

    Reference: intent-calculus-extension:5 (RULED: version v2);
    program doc docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool.

From MashinGov.lambda_intent Require Import
  Syntax Typing Semantics Metatheory MTCore MTCoreCorrespondence.
From MashinGov.lambda_intent_v2 Require Import
  TypingV2 SemanticsV2 MediationV2 MetatheoryV2 PreservationV2
  ConfinementV2 MTCoreV2 MTCoreCorrespondenceV2.

Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

Theorem mtcore_theorem_B2 :
  forall (m : mt_machine2) (tys : list ty) (T : ty) (ps : policy_set),
    steps_ty2 nil (mm2_steps m) = Some tys ->
    last_error tys = Some T ->
    steps_caps_ok2 (mm2_caps m) (mm2_steps m) = true ->
    mm2_steps m <> nil ->

    (* B1: the header is the machine's authority — statically *)
    has_type2 nil (elab2 m) T (mm2_caps m)
    /\ (forall k,
          cap_mem k (mm2_caps m) = false ->
          contains_ask_k2 (elab2 m) k = false)

    (* B2: the text and the policy compute the run — exactly *)
    /\ (exists v ledger tr,
          run_flow2 ps nil nil (mm2_steps m) = (v, ledger, tr)
          /\ multi_step2 (mk_config (elab2 m) ps nil nil)
                         (mk_config v ps ledger tr)
          /\ value v
          /\ gov_classes tr = action_classes2 (mm2_steps m)
          /\ eff_classes tr = allowed_of (gov_pairs tr))

    (* B3: every run is confined and mediated *)
    /\ (forall c',
          multi_step2 (mk_config (elab2 m) ps nil nil) c' ->
          (forall k d r,
             In (LGov k d r) (cfg_trace c') ->
             cap_mem k (mm2_caps m) = true)
          /\ (forall k v0,
                In (LEff k v0) (cfg_trace c') ->
                exists r, In (LGov k GovAllow r) (cfg_trace c'))).
Proof.
  intros m tys T ps Hty Hlast Hcaps Hne.
  repeat split.
  - (* B1: typing at the declared header *)
    apply (elaboration_preserves_declared_authority2 m tys T);
      assumption.
  - (* B1: header honesty, parameters included *)
    intros k Hk.
    apply (machine_header_honest2 m tys T k); assumption.
  - (* B2: the computed run is the actual run *)
    destruct (run_flow2 ps nil nil (mm2_steps m))
      as [[v ledger] tr] eqn:Hrun.
    exists v, ledger, tr.
    destruct (machine_runs2 m tys ps v ledger tr Hty Hne Hrun)
      as [Hms Hval].
    repeat split; auto.
    + eapply run_flow_gov_classes2; eauto.
    + eapply run_flow_eff_allowed2; eauto.
  - (* B3: confinement *)
    intros k d r Hin.
    eapply (machine_run_confined2 m tys T Hty Hlast Hcaps Hne);
      eauto.
  - (* B3: mediation *)
    intros k v0 Hin.
    eapply (machine_effects_authorized2 m); eauto.
Qed.

(** The theorem instantiates on the data-flowing pipeline,
    concretely: fetch a URL, then email the response. *)
Example theorem_B2_pipeline :
  exists T,
    has_type2 nil (elab2 pipeline_machine) T (mm2_caps pipeline_machine).
Proof.
  exists (TResponse CapEmail).
  exact pipeline_machine_typed.
Qed.
