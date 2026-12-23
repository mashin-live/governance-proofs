(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTCoreTransfer: The Calculus's Guarantees Descend to Machines (B3)

    Transfer corollaries: every run-time guarantee the calculus's
    metatheory proves for well-typed terms holds for every
    well-formed MT_core machine, through the elaboration theorem B1
    (elaboration_preserves_declared_authority, MTCore.v).

    For ANY well-formed machine m, ANY policy set, and ANY run of
    its elaboration from an empty trace:

    1. [machine_run_confined]   every governance decision in the run
       is at a capability class DECLARED in the machine's header —
       the run-time half of "the header is the machine's entire
       authority" (B1 + machine_header_honest are the static half).
    2. [machine_effects_authorized]   every effect in the run has an
       Allow decision record in the trace — mediation, at machine
       level.
    3. [machine_effects_within_header]   every effect's class is
       declared in the header (composition of 1 and 2).
    4. [machine_type_safety]   a machine never gets stuck: any
       reachable configuration is a value or can step (progress +
       preservation, transferred).

    These quantify over ALL policy sets and ALL runs. Nothing here
    is specific to the demo machine; MTCoreSemantics.v's witnesses
    are instances.

    Axiom note: these theorems depend on the calculus's disclosed
    oracle axiom [realize_well_typed] (Print Assumptions confirms it
    is the only one). The dependency is inherent, not incidental:
    confinement and type safety across an Allow step require the
    external oracle's response to be well-typed — this is precisely
    the modeling boundary to the outside world that the calculus
    discloses as its trust base (PROOF_COVERAGE "Trust Base").

    Reference: extension program, theorem B, in
    docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool.

From MashinGov.lambda_intent Require Import
  Syntax Typing Semantics Metatheory MTCore.

Import ListNotations.
Open Scope list_scope.

Section MachineRuns.

  (** A well-formed machine, its checker outputs, and any run. *)
  Variable m : mt_machine.
  Variable tys : list ty.
  Variable T : ty.

  Hypothesis Hty    : steps_ty nil (mm_steps m) = Some tys.
  Hypothesis Hlast  : last_error tys = Some T.
  Hypothesis Hcaps  : steps_caps_ok (mm_caps m) (mm_steps m) = true.
  Hypothesis Hne    : mm_steps m <> nil.

  (** B1, packaged. *)
  Lemma machine_typed : has_type nil (elab m) T (mm_caps m).
  Proof.
    apply (elaboration_preserves_declared_authority m tys T);
      assumption.
  Qed.

  (* ================================================================ *)
  (** ** 1. Every governance decision is at a DECLARED class *)
  (* ================================================================ *)

  Theorem machine_run_confined :
    forall ps c',
      multi_step (mk_config (elab m) ps nil nil) c' ->
      forall k d r,
        In (LGov k d r) (cfg_trace c') ->
        cap_mem k (mm_caps m) = true.
  Proof.
    intros ps c' Hrun k d r Hin.
    eapply capability_confinement.
    - apply machine_typed.
    - exact Hrun.
    - exact Hin.
    - simpl. intro Habs. exact Habs.
  Qed.

  (* ================================================================ *)
  (** ** 2. Every effect has an Allow record in the trace *)
  (* ================================================================ *)

  Theorem machine_effects_authorized :
    forall ps c',
      multi_step (mk_config (elab m) ps nil nil) c' ->
      forall k v,
        In (LEff k v) (cfg_trace c') ->
        exists r, In (LGov k GovAllow r) (cfg_trace c').
  Proof.
    intros ps c' Hrun k v Hin.
    eapply governance_soundness.
    - exact Hrun.
    - exact Hin.
    - simpl. intro Habs. exact Habs.
  Qed.

  (* ================================================================ *)
  (** ** 3. Every effect's class is declared in the header *)
  (* ================================================================ *)

  Theorem machine_effects_within_header :
    forall ps c',
      multi_step (mk_config (elab m) ps nil nil) c' ->
      forall k v,
        In (LEff k v) (cfg_trace c') ->
        cap_mem k (mm_caps m) = true.
  Proof.
    intros ps c' Hrun k v Hin.
    destruct (machine_effects_authorized ps c' Hrun k v Hin)
      as [r Hgov].
    eapply machine_run_confined; eauto.
  Qed.

  (* ================================================================ *)
  (** ** 4. Type safety: a machine never gets stuck *)
  (* ================================================================ *)

  (** Any typed configuration is a value or can step. *)
  Lemma typed_config_progress :
    forall e T' kap ps ledger tr,
      has_type nil e T' kap ->
      value e \/ exists c'', step (mk_config e ps ledger tr) c''.
  Proof.
    intros e T' kap ps ledger tr Htype.
    destruct (progress e T' kap Htype) as [Hval | Hstep].
    - left. exact Hval.
    - right. apply Hstep.
  Qed.

  (** Typing survives multi-step reduction (at the same result type,
      with a possibly narrowed capability set). *)
  Lemma machine_typing_preserved :
    forall ps c',
      multi_step (mk_config (elab m) ps nil nil) c' ->
      exists kap', has_type nil (cfg_term c') T kap'.
  Proof.
    intros ps c' Hrun.
    remember (mk_config (elab m) ps nil nil) as c0.
    assert (Hinit : exists kap', has_type nil (cfg_term c0) T kap').
    { subst c0. simpl. exists (mm_caps m). apply machine_typed. }
    clear Heqc0.
    induction Hrun.
    - exact Hinit.
    - apply IHHrun.
      destruct Hinit as [kap0 Htype0].
      destruct c1 as [e1 ps1 l1 t1]. simpl in Htype0.
      destruct (preservation _ _ _ _ _ _ _ Htype0 H) as [kap' Htype'].
      exists kap'. exact Htype'.
  Qed.

  Theorem machine_type_safety :
    forall ps c',
      multi_step (mk_config (elab m) ps nil nil) c' ->
      value (cfg_term c')
      \/ exists c'', step c' c''.
  Proof.
    intros ps c' Hrun.
    destruct (machine_typing_preserved ps c' Hrun) as [kap' Htype'].
    destruct c' as [e' ps' l' t']. simpl in *.
    destruct (typed_config_progress e' T kap' ps' l' t' Htype')
      as [Hval | Hstep].
    - left. exact Hval.
    - right. exact Hstep.
  Qed.

End MachineRuns.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                         | What It Says                                          |
    |--------------------------------|-------------------------------------------------------|
    | machine_typed                  | B1 packaged: header = effect type                     |
    | machine_run_confined           | Every governance decision at a DECLARED class         |
    | machine_effects_authorized     | Every effect has an Allow record in the trace         |
    | machine_effects_within_header  | Every effect's class is declared in the header        |
    | machine_type_safety            | Machines never get stuck (progress + preservation)    |

    All quantify over every well-formed machine, every policy set,
    and every run. Together with B1 (static header honesty) and the
    MTCoreSemantics witnesses (the machine RUNS, both governed
    outcomes), the remaining B2 gap is the exact-sequence theorem:
    the run's LGov labels are the machine's action steps IN ORDER
    (currently: their classes are declared and their effects are
    authorized — set-level, not sequence-level). *)
