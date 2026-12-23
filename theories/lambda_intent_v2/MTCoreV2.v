(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTCoreV2: Data-Flowing Pipelines — MT_core's MSActionRef Targets v2

    The extension MT_core was waiting for. In MT_core (MTCore.v),
    action parameters are LITERALS, because v1's T_Ask types only
    value parameters — an action could not consume an earlier
    step's output, which is the essence of a real machine pipeline
    (fetch, then send WHAT YOU FETCHED). That constraint was
    discovered during slice 2 and scheduled as a deliberate
    artifact change (intent-calculus-extension:5, RULED: version
    v2). This file is the payoff: MT_core v2 adds ONE constructor —

        MS2ActionRef k action target i

    — an action step whose parameter is the OUTPUT OF STEP i. It
    elaborates to [task k a tgt (tvar ...)], which v2's T2_Ask
    types (the parameter is a typed term) and v1's T_Ask provably
    cannot (a variable is not a value).

    Results:

    - [elaboration_preserves_declared_authority2] (B1 for v2): a
      well-formed v2 machine elaborates to a term whose has_type2
      effect annotation IS the declared capability header — now
      covering ref-parameter actions.
    - [machine_header_honest2]: composed with the calculus's
      static_capability_confinement2 — an undeclared class occurs
      in NO ask position anywhere in the elaborated term,
      parameters included.
    - [undeclared_ref_action_rejected2]: non-vacuity — the header
      cannot lie by omission about a ref-parameter action either.
    - [ref_param_action_untypeable_in_v1]: the paired witness at
      the LANGUAGE level — the elaboration of a ref-parameter
      action is UNTYPEABLE in v1. The machine construct needed v2;
      v2 was built; here it lands.
    - [pipeline_machine]: the demo — fetch a URL, then email THE
      RESPONSE. Well-formed, typed at exactly {CapNetwork,
      CapEmail}, inexpressible in MT_core v1.
    - Transfer (Section MachineRuns2): for EVERY well-formed v2
      machine, every policy set, every run from an empty trace —
      [machine_run_confined2] (every governance decision at a
      DECLARED class, via capability_confinement2),
      [machine_effects_authorized2] (every effect has an Allow
      record), [machine_effects_within_header2], and
      [machine_type_safety2] (machines never get stuck; progress2 +
      preservation2 transferred). Theorem B's B1 and B3 now hold
      for data-flowing pipelines.

    Axiom base: the disclosed realize-oracle axioms only, through
    realize_typed_v2 (preservation) — same trust base as v1's
    transfer results.

    Reference: intent-calculus-extension:5 (RULED: version v2);
    program doc docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool
  Arith.Arith
  Lia.

From MashinGov.lambda_intent Require Import Syntax Typing Semantics Metatheory MTCore.
From MashinGov.lambda_intent_v2 Require Import
  TypingV2 SemanticsV2 MediationV2 MetatheoryV2 PreservationV2 ConfinementV2.

Import ListNotations.
Open Scope list_scope.

(* ================================================================== *)
(** ** MT_core v2 surface syntax *)
(* ================================================================== *)

(** Steps: as MT_core, plus THE addition — an action whose
    parameter is the output of an earlier step. Literals, step
    references, and decides are unchanged (mt_lit / mt_expr are
    reused from MTCore.v). *)
Inductive mt_step2 : Type :=
  | MS2Compute   : mt_expr -> mt_step2
  | MS2Action    : cap_class -> string -> string -> mt_lit -> mt_step2
  | MS2ActionRef : cap_class -> string -> string -> nat -> mt_step2
  | MS2Decide    : mt_expr -> mt_expr -> mt_expr -> mt_step2.

Record mt_machine2 : Type := mk_mt_machine2 {
  mm2_caps  : cap_set;
  mm2_steps : list mt_step2;
}.

(* ================================================================== *)
(** ** Surface typing (the v2 machine checker) *)
(* ================================================================== *)

Definition step_ty2 (outs : list ty) (s : mt_step2) : option ty :=
  match s with
  | MS2Compute e => expr_ty outs e
  | MS2Action k _ _ _ => Some (TResponse k)
  | MS2ActionRef k _ _ i =>
      match nth_error outs i with
      | Some _ => Some (TResponse k)
      | None => None
      end
  | MS2Decide c t f =>
      match expr_ty outs c, expr_ty outs t, expr_ty outs f with
      | Some TBool, Some T1, Some T2 =>
          if ty_eq_dec T1 T2 then Some T1 else None
      | _, _, _ => None
      end
  end.

Fixpoint steps_ty2 (outs : list ty) (ss : list mt_step2)
  : option (list ty) :=
  match ss with
  | nil => Some outs
  | s :: rest =>
      match step_ty2 outs s with
      | Some T => steps_ty2 (outs ++ (T :: nil)) rest
      | None => None
      end
  end.

(** Every action step's class — ref-parameter actions included —
    must be in the declared header. *)
Definition step_caps_ok2 (caps : cap_set) (s : mt_step2) : bool :=
  match s with
  | MS2Action k _ _ _ => cap_mem k caps
  | MS2ActionRef k _ _ _ => cap_mem k caps
  | _ => true
  end.

Fixpoint steps_caps_ok2 (caps : cap_set) (ss : list mt_step2) : bool :=
  match ss with
  | nil => true
  | s :: rest => andb (step_caps_ok2 caps s) (steps_caps_ok2 caps rest)
  end.

(* ================================================================== *)
(** ** Elaboration into lambda^intent v2 *)
(* ================================================================== *)

Definition elab_step2 (depth : nat) (s : mt_step2) : tm :=
  match s with
  | MS2Compute e => elab_expr depth e
  | MS2Action k a tgt p => task k a tgt (elab_lit p)
  | MS2ActionRef k a tgt i => task k a tgt (elab_expr depth (MERef i))
  | MS2Decide c t f =>
      tif (elab_expr depth c) (elab_expr depth t) (elab_expr depth f)
  end.

Fixpoint elab_steps2 (depth : nat) (ss : list mt_step2) : tm :=
  match ss with
  | nil => tint 0
  | s :: nil => elab_step2 depth s
  | s :: rest => tlet (elab_step2 depth s) (elab_steps2 (S depth) rest)
  end.

Definition elab2 (m : mt_machine2) : tm :=
  elab_steps2 0 (mm2_steps m).

(* ================================================================== *)
(** ** Elaborated pieces are v2-typed *)
(* ================================================================== *)

Lemma elab_lit_typed2 :
  forall Gamma l, has_type2 Gamma (elab_lit l) (lit_ty l) cap_empty.
Proof. destruct l; constructor. Qed.

Lemma elab_expr_typed2 :
  forall outs e T,
    expr_ty outs e = Some T ->
    has_type2 (rev outs) (elab_expr (List.length outs) e) T cap_empty.
Proof.
  intros outs e T He.
  destruct e as [l | i]; simpl in *.
  - inversion He; subst. apply elab_lit_typed2.
  - apply T2_Var. unfold ctx_lookup.
    assert (Hi : i < List.length outs)
      by (apply nth_error_Some; congruence).
    rewrite rev_nth_error by exact Hi. exact He.
Qed.

Lemma elab_step_typed2 :
  forall outs s T caps,
    step_ty2 outs s = Some T ->
    step_caps_ok2 caps s = true ->
    has_type2 (rev outs) (elab_step2 (List.length outs) s) T caps.
Proof.
  intros outs s T caps Hs Hcap.
  destruct s as [e | k a tgt p | k a tgt i | c t f]; simpl in *.
  - (* compute: pure, subsume empty into caps *)
    eapply T2_Sub.
    + apply elab_expr_typed2. exact Hs.
    + apply cap_subset_empty.
  - (* literal-parameter action: T2_Ask, subsume {k} into caps *)
    inversion Hs; subst.
    eapply T2_Sub.
    + eapply T2_Ask. apply elab_lit_typed2.
    + apply cap_subset_union_both.
      * apply cap_subset_empty.
      * apply cap_singleton_subset. exact Hcap.
  - (* ref-parameter action: THE v2 CASE. The parameter is the
       earlier step's output — a typed VARIABLE, which T2_Ask
       accepts and T_Ask could not. *)
    destruct (nth_error outs i) as [Tp |] eqn:Hn; try discriminate.
    inversion Hs; subst.
    eapply T2_Sub.
    + eapply T2_Ask.
      apply (elab_expr_typed2 outs (MERef i)). simpl. exact Hn.
    + apply cap_subset_union_both.
      * apply cap_subset_empty.
      * apply cap_singleton_subset. exact Hcap.
  - (* decide: three pure parts *)
    destruct (expr_ty outs c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (expr_ty outs t) as [T1 |] eqn:Ht; try discriminate.
    destruct (expr_ty outs f) as [T2 |] eqn:Hf; try discriminate.
    destruct (ty_eq_dec T1 T2) as [Heq | ]; try discriminate.
    inversion Hs; subst.
    eapply T2_Sub.
    + apply T2_If.
      * apply elab_expr_typed2. exact Hc.
      * apply elab_expr_typed2. exact Ht.
      * apply elab_expr_typed2. exact Hf.
    + apply cap_subset_empty.
Qed.

(* ================================================================== *)
(** ** Flow typing *)
(* ================================================================== *)

Lemma elab_steps_typed2 :
  forall ss outs tys caps,
    steps_ty2 outs ss = Some tys ->
    steps_caps_ok2 caps ss = true ->
    ss <> nil ->
    exists T,
      last_error tys = Some T /\
      has_type2 (rev outs) (elab_steps2 (List.length outs) ss) T caps.
Proof.
  induction ss as [| s rest IH]; intros outs tys caps Hty Hcaps Hne.
  - exfalso. apply Hne. reflexivity.
  - simpl in Hty.
    destruct (step_ty2 outs s) as [T |] eqn:Hstep; try discriminate.
    simpl in Hcaps. apply andb_prop in Hcaps.
    destruct Hcaps as [Hthis Hrest_caps].
    destruct rest as [| s2 rest'].
    + (* last step: its output is the machine's result *)
      simpl in Hty. inversion Hty; subst tys.
      exists T. split.
      * apply last_error_app.
      * simpl. apply elab_step_typed2; assumption.
    + (* interior step: let-bind and continue *)
      destruct (IH (outs ++ (T :: nil)) tys caps Hty Hrest_caps
                  ltac:(discriminate))
        as [T' [Hlast Hbody]].
      exists T'. split; [exact Hlast |].
      change (elab_steps2 (List.length outs) (s :: s2 :: rest'))
        with (tlet (elab_step2 (List.length outs) s)
                   (elab_steps2 (S (List.length outs)) (s2 :: rest'))).
      eapply T2_Sub.
      * apply T2_Let with (T1 := T).
        -- apply elab_step_typed2; eassumption.
        -- replace (S (List.length outs))
             with (List.length (outs ++ (T :: nil)))
             by (rewrite app_length; simpl; lia).
           replace (T :: rev outs) with (rev (outs ++ (T :: nil)))
             by (rewrite rev_app_distr; reflexivity).
           exact Hbody.
      * apply cap_subset_union_self.
Qed.

(* ================================================================== *)
(** ** B1 for v2: the declared header IS the term's authority *)
(* ================================================================== *)

Theorem elaboration_preserves_declared_authority2 :
  forall (m : mt_machine2) (tys : list ty) (T : ty),
    steps_ty2 nil (mm2_steps m) = Some tys ->
    last_error tys = Some T ->
    steps_caps_ok2 (mm2_caps m) (mm2_steps m) = true ->
    mm2_steps m <> nil ->
    has_type2 nil (elab2 m) T (mm2_caps m).
Proof.
  intros m tys T Hty Hlast Hcaps Hne.
  destruct (elab_steps_typed2 (mm2_steps m) nil tys (mm2_caps m)
              Hty Hcaps Hne) as [T' [Hlast' Htyped]].
  rewrite Hlast in Hlast'. inversion Hlast'; subst T'.
  exact Htyped.
Qed.

(** Composing with v2's static confinement: an undeclared class
    occurs in NO ask position anywhere in the elaborated term —
    action parameters INCLUDED (contains_ask_k2 looks inside
    them). *)
Corollary machine_header_honest2 :
  forall (m : mt_machine2) (tys : list ty) (T : ty) (k : cap_class),
    steps_ty2 nil (mm2_steps m) = Some tys ->
    last_error tys = Some T ->
    steps_caps_ok2 (mm2_caps m) (mm2_steps m) = true ->
    mm2_steps m <> nil ->
    cap_mem k (mm2_caps m) = false ->
    contains_ask_k2 (elab2 m) k = false.
Proof.
  intros m tys T k Hty Hlast Hcaps Hne Hk.
  eapply static_capability_confinement2.
  - apply (elaboration_preserves_declared_authority2 m tys T); assumption.
  - exact Hk.
Qed.

(* ================================================================== *)
(** ** Non-vacuity, both directions *)
(* ================================================================== *)

(** The header cannot lie by omission about a ref-parameter action. *)
Example undeclared_ref_action_rejected2 :
  steps_caps_ok2 (cap_singleton CapNetwork)
    (MS2Action CapNetwork "http.get" "https://status" (MLStr "")
       :: MS2ActionRef CapEmail "send" "ops@example.com" 0 :: nil)
  = false.
Proof. reflexivity. Qed.

(** The paired witness at the LANGUAGE level: what MS2ActionRef
    elaborates to — an action whose parameter is a variable — is
    UNTYPEABLE in v1 (T_Ask demands a value parameter; a variable
    is not a value). The construct required the artifact change. *)
Theorem ref_param_action_untypeable_in_v1 :
  forall k a tgt n T kap,
    ~ has_type nil (task k a tgt (tvar n)) T kap.
Proof.
  intros k a tgt n T kap H.
  remember (@nil ty) as G. remember (task k a tgt (tvar n)) as e.
  induction H; subst; try discriminate.
  - (* T_Ask: would need value (tvar n) *)
    injection Heqe as; subst. inversion H.
  - (* T_Sub *)
    apply IHhas_type; reflexivity.
Qed.

(* ================================================================== *)
(** ** The demo: a data-flowing pipeline *)
(* ================================================================== *)

(** Fetch a URL, then email THE RESPONSE — the second action's
    parameter is the first action's output. Inexpressible in
    MT_core v1 (action parameters are literals by construction);
    well-formed here, typed at exactly its declared header. *)
Definition pipeline_machine : mt_machine2 :=
  mk_mt_machine2
    (CapNetwork :: CapEmail :: nil)
    (MS2Action CapNetwork "http.get" "https://status" (MLStr "")
       :: MS2ActionRef CapEmail "send" "ops@example.com" 0 :: nil).

(** The elaboration shape: the ref becomes a bound variable INSIDE
    the second action's parameter position. *)
Example pipeline_elab_shape :
  elab2 pipeline_machine
  = tlet (task CapNetwork "http.get" "https://status" (tstr ""))
         (task CapEmail "send" "ops@example.com" (tvar 0)).
Proof. reflexivity. Qed.

Example pipeline_machine_typed :
  has_type2 nil (elab2 pipeline_machine)
    (TResponse CapEmail) (CapNetwork :: CapEmail :: nil).
Proof.
  apply (elaboration_preserves_declared_authority2
           pipeline_machine
           (TResponse CapNetwork :: TResponse CapEmail :: nil)
           (TResponse CapEmail)).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - discriminate.
Qed.

Example pipeline_machine_no_file_access :
  contains_ask_k2 (elab2 pipeline_machine) CapFile = false.
Proof. reflexivity. Qed.

(* ================================================================== *)
(** ** Transfer: the calculus's guarantees descend to v2 machines *)
(* ================================================================== *)

Section MachineRuns2.

  Variable m : mt_machine2.
  Variable tys : list ty.
  Variable T : ty.

  Hypothesis Hty    : steps_ty2 nil (mm2_steps m) = Some tys.
  Hypothesis Hlast  : last_error tys = Some T.
  Hypothesis Hcaps  : steps_caps_ok2 (mm2_caps m) (mm2_steps m) = true.
  Hypothesis Hne    : mm2_steps m <> nil.

  (** B1 for v2, packaged. *)
  Lemma machine_typed2 : has_type2 nil (elab2 m) T (mm2_caps m).
  Proof.
    apply (elaboration_preserves_declared_authority2 m tys T);
      assumption.
  Qed.

  (** 1. Every governance decision in any run — including one fired
      inside an action's parameter — is at a DECLARED class. *)
  Theorem machine_run_confined2 :
    forall ps c',
      multi_step2 (mk_config (elab2 m) ps nil nil) c' ->
      forall k d r,
        In (LGov k d r) (cfg_trace c') ->
        cap_mem k (mm2_caps m) = true.
  Proof.
    intros ps c' Hrun k d r Hin.
    eapply capability_confinement2.
    - apply machine_typed2.
    - exact Hrun.
    - exact Hin.
    - simpl. intro Habs. exact Habs.
  Qed.

  (** 2. Every effect in any run has an Allow record in the trace. *)
  Theorem machine_effects_authorized2 :
    forall ps c',
      multi_step2 (mk_config (elab2 m) ps nil nil) c' ->
      forall k v,
        In (LEff k v) (cfg_trace c') ->
        exists r, In (LGov k GovAllow r) (cfg_trace c').
  Proof.
    intros ps c' Hrun k v Hin.
    eapply governance_soundness2.
    - exact Hrun.
    - exact Hin.
    - simpl. intro Habs. exact Habs.
  Qed.

  (** 3. Every effect's class is declared in the header. *)
  Theorem machine_effects_within_header2 :
    forall ps c',
      multi_step2 (mk_config (elab2 m) ps nil nil) c' ->
      forall k v,
        In (LEff k v) (cfg_trace c') ->
        cap_mem k (mm2_caps m) = true.
  Proof.
    intros ps c' Hrun k v Hin.
    destruct (machine_effects_authorized2 ps c' Hrun k v Hin)
      as [r Hgov].
    eapply machine_run_confined2; eauto.
  Qed.

  (** 4. Type safety: a v2 machine never gets stuck. *)
  Lemma typed_config_progress2 :
    forall e T' kap ps ledger tr,
      has_type2 nil e T' kap ->
      value e \/ exists c'', step2 (mk_config e ps ledger tr) c''.
  Proof.
    intros e T' kap ps ledger tr Htype.
    destruct (progress2 e T' kap Htype) as [Hval | Hstep].
    - left. exact Hval.
    - right. apply Hstep.
  Qed.

  Lemma machine_typing_preserved2 :
    forall ps c',
      multi_step2 (mk_config (elab2 m) ps nil nil) c' ->
      exists kap', has_type2 nil (cfg_term c') T kap'.
  Proof.
    intros ps c' Hrun.
    remember (mk_config (elab2 m) ps nil nil) as c0.
    assert (Hinit : exists kap', has_type2 nil (cfg_term c0) T kap').
    { subst c0. simpl. exists (mm2_caps m). apply machine_typed2. }
    clear Heqc0.
    induction Hrun.
    - exact Hinit.
    - apply IHHrun.
      destruct Hinit as [kap0 Htype0].
      destruct c1 as [e1 ps1 l1 t1]. simpl in Htype0.
      destruct (preservation2 _ _ _ _ _ _ _ Htype0 H) as [kap' Htype'].
      exists kap'. exact Htype'.
  Qed.

  Theorem machine_type_safety2 :
    forall ps c',
      multi_step2 (mk_config (elab2 m) ps nil nil) c' ->
      value (cfg_term c')
      \/ exists c'', step2 c' c''.
  Proof.
    intros ps c' Hrun.
    destruct (machine_typing_preserved2 ps c' Hrun) as [kap' Htype'].
    destruct c' as [e' ps' l' t']. simpl in *.
    destruct (typed_config_progress2 e' T kap' ps' l' t' Htype')
      as [Hval | Hstep].
    - left. exact Hval.
    - right. exact Hstep.
  Qed.

End MachineRuns2.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                                     | What It Says                                        |
    |--------------------------------------------|-----------------------------------------------------|
    | mt_step2 / MS2ActionRef / elab2            | Machine surface with ref-parameter actions          |
    | elaboration_preserves_declared_authority2  | B1 for v2: header = has_type2 effect annotation     |
    | machine_header_honest2                     | Undeclared class => no ask anywhere, params incl.   |
    | undeclared_ref_action_rejected2            | The header cannot lie about a ref action            |
    | ref_param_action_untypeable_in_v1          | The elaborated construct NEEDED v2 (paired witness) |
    | pipeline_machine_*                         | Fetch-then-email-the-response: typed at its header  |
    | machine_run_confined2                      | Every governance decision at a DECLARED class       |
    | machine_effects_authorized2 / within2      | Every effect Allow-receipted and header-bounded     |
    | machine_type_safety2                       | v2 machines never get stuck                         |

    B1 + B3 now hold for data-flowing pipelines. Remaining for the
    full v2 theorem B: the B2 exact-sequence correspondence
    (run_flow-style computed runs) over ref-parameter machines. *)
