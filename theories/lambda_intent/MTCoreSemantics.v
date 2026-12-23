(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTCoreSemantics: The Machine Runs (theorem B slice 2, first result)

    Execution witnesses for MT_core machines under the calculus's
    governed small-step semantics: the demo machine of MTCore.v is
    not merely well-typed at its declared header — it RUNS, and its
    run exhibits exactly the governed behavior the machine's text
    declares.

    Two paired witnesses over the SAME machine:

    - [demo_machine_runs_allowed]: under an allow-all policy set
      (the empty set denies: the calculus is fail-closed, GAP-6438),
      the machine multi-steps to the realized response
      value, appending exactly one decision record to the ledger and
      emitting the trace [LGov Allow; LEff; LSilent] — the allow
      decision, the effect, and the pure let-reduction, in order.

    - [demo_machine_runs_denied]: under a deny-all policy set, the
      SAME machine multi-steps to [tdenied], appending exactly one
      DENY record, and its trace contains NO effect label — the
      governed action was refused and nothing crossed the boundary.

    - [demo_machine_runs_escalated]: under an escalate-all policy
      set, the SAME machine suspends ([tsuspended]) — receipted,
      effect-free: the approval surface, in the calculus.

    Together: the machine's observable behavior is decided by
    governance, not by the machine's text alone, and both outcomes
    are receipted. This is the execution half that MTCore.v's static
    results (B1) promise.

    Axiom note: unlike MTCore.v (axiom-free), this module uses the
    calculus's disclosed external-oracle axioms ([realize],
    [realize_is_value]) — the modeling boundary to the outside
    world. The DENIED witness does not touch [realize]'s value and
    the effect-free property of its trace is absolute.

    Reference: extension program, theorem B, in
    docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool.

From MashinGov.lambda_intent Require Import Syntax Typing Semantics MTCore.

Import ListNotations.
Open Scope list_scope.
Open Scope string_scope.

(* ================================================================== *)
(** ** The demo machine's intent *)
(* ================================================================== *)

Definition demo_intent : intent_val :=
  mk_intent CapNetwork "http.get" "https://mashin.live" (tstr "").

(** The single decision record of the allowed run. *)
Definition demo_allow_record : decision_record :=
  mk_record demo_intent GovAllow "policy" "genesis".

(* ================================================================== *)
(** ** Witness 1: the machine runs and is allowed *)
(* ================================================================== *)

Theorem demo_machine_runs_allowed :
  multi_step
    (mk_config (elab demo_machine) (allow_all :: nil) nil nil)
    (mk_config (realize demo_intent)
               (allow_all :: nil)
               (demo_allow_record :: nil)
               (LGov CapNetwork GovAllow demo_allow_record
                  :: LEff CapNetwork (realize demo_intent)
                  :: LSilent :: nil))
  /\ value (realize demo_intent).
Proof.
  split.
  - (* Step 1: the governed action, inside the let context *)
    eapply MS_Step.
    { change (elab demo_machine)
        with (plug (EC_LetBind EC_Hole (tvar 0))
                   (task CapNetwork "http.get" "https://mashin.live"
                         (tstr ""))).
      change (mk_config
                (plug (EC_LetBind EC_Hole (tvar 0))
                      (task CapNetwork "http.get" "https://mashin.live"
                            (tstr "")))
                (allow_all :: nil) nil nil)
        with (mk_config
                (plug (EC_LetBind EC_Hole (tvar 0))
                      (task CapNetwork "http.get" "https://mashin.live"
                            (tstr "")))
                (allow_all :: nil) nil nil).
      apply E_Ctx.
      - discriminate.
      - apply E_Allow.
        + reflexivity.
        + reflexivity.
        + constructor. }
    (* Step 2: the pure let-reduction to the realized value *)
    cbn.
    eapply MS_Step.
    { apply E_Let. apply realize_is_value. }
    (* subst_top (realize i) (tvar 0) computes to realize i *)
    cbn.
    apply MS_Refl.
  - apply realize_is_value.
Qed.

(* ================================================================== *)
(** ** Witness 2: the SAME machine under a denying policy *)
(* ================================================================== *)

Definition deny_all : policy := fun _ => GovDeny.

Definition demo_deny_record : decision_record :=
  mk_record demo_intent GovDeny "policy" "genesis".

Theorem demo_machine_runs_denied :
  multi_step
    (mk_config (elab demo_machine) (deny_all :: nil) nil nil)
    (mk_config tdenied
               (deny_all :: nil)
               (demo_deny_record :: nil)
               (LGov CapNetwork GovDeny demo_deny_record
                  :: LSilent :: nil)).
Proof.
  (* Step 1: the governed action is DENIED inside the let context *)
  eapply MS_Step.
  { change (elab demo_machine)
      with (plug (EC_LetBind EC_Hole (tvar 0))
                 (task CapNetwork "http.get" "https://mashin.live"
                       (tstr ""))).
    apply E_Ctx.
    - discriminate.
    - apply E_Deny.
      + reflexivity.
      + constructor. }
  (* Step 2: the let consumes the denial value *)
  cbn.
  eapply MS_Step.
  { apply E_Let. constructor. }
  cbn.
  apply MS_Refl.
Qed.

(** The denied run emits NO effect label: nothing crossed the
    boundary. Stated over the denied run's full trace. *)

Definition is_eff_label (l : label) : bool :=
  match l with LEff _ _ => true | _ => false end.

Theorem denied_run_effect_free :
  forallb (fun l => negb (is_eff_label l))
    (LGov CapNetwork GovDeny demo_deny_record :: LSilent :: nil)
  = true.
Proof. reflexivity. Qed.

(* ================================================================== *)
(** ** Witness 3: the SAME machine under an escalating policy *)
(* ================================================================== *)

(** Escalation: the policy declines to decide and defers to human
    judgment. The machine suspends — receipted, effect-free — the
    approval-surface behavior, in the calculus. *)

Definition escalate_all : policy := fun _ => GovEscalate.

Definition demo_escalate_record : decision_record :=
  mk_record demo_intent GovEscalate "policy" "genesis".

Theorem demo_machine_runs_escalated :
  multi_step
    (mk_config (elab demo_machine) (escalate_all :: nil) nil nil)
    (mk_config tsuspended
               (escalate_all :: nil)
               (demo_escalate_record :: nil)
               (LGov CapNetwork GovEscalate demo_escalate_record
                  :: LSilent :: nil)).
Proof.
  eapply MS_Step.
  { change (elab demo_machine)
      with (plug (EC_LetBind EC_Hole (tvar 0))
                 (task CapNetwork "http.get" "https://mashin.live"
                       (tstr ""))).
    apply E_Ctx.
    - discriminate.
    - apply E_Escalate.
      + reflexivity.
      + constructor. }
  cbn.
  eapply MS_Step.
  { apply E_Let. constructor. }
  cbn.
  apply MS_Refl.
Qed.

(** The escalated run also emits NO effect label. *)
Theorem escalated_run_effect_free :
  forallb (fun l => negb (is_eff_label l))
    (LGov CapNetwork GovEscalate demo_escalate_record :: LSilent :: nil)
  = true.
Proof. reflexivity. Qed.

(** The SAME machine text, all three governed outcomes — the full
    decision space of the calculus (and of the runtime's
    Allow/Deny/Escalate). Governance, not the machine, chooses. *)

Theorem same_machine_three_outcomes :
  rec_decision demo_allow_record = GovAllow
  /\ rec_decision demo_deny_record = GovDeny
  /\ rec_decision demo_escalate_record = GovEscalate
  /\ rec_intent demo_allow_record = rec_intent demo_deny_record
  /\ rec_intent demo_deny_record = rec_intent demo_escalate_record.
Proof. repeat split. Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                     | What It Says                                        |
    |----------------------------|-----------------------------------------------------|
    | demo_machine_runs_allowed  | The machine RUNS: allow decision, effect, receipt   |
    | demo_machine_runs_denied   | Same machine, denying policy: refused, receipted    |
    | denied_run_effect_free     | The denied run emits no effect label                |
    | demo_machine_runs_escalated| Same machine, escalating policy: suspends, receipted|
    | same_machine_three_outcomes| The full decision space on one machine text         |

    Slice 2 continuation: generalize from the demo machine to all
    straight-line MT_core machines (B2 proper — the machine's action
    steps appear as the run's LGov/LEff labels, in order), then
    ref-valued action parameters (requires extending the public
    calculus's T_Ask — a deliberate artifact change, tracked in the
    assessment). *)
