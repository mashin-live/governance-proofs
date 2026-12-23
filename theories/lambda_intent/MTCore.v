(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTCore: mashinTalk Core and Its Elaboration into lambda^intent

    Slice 1 of the Intent-Machine Correspondence (theorem B of the
    intent-calculus extension program): the proof story extended from
    the calculus to the LANGUAGE.

    MT_core is a deliberately tiny machine-surface language in the
    shape of a mashinTalk machine: a declared capability header plus
    an ordered flow of steps — pure computation over literals and
    earlier step outputs, governed action steps, and two-way decides.
    It is a separate AST, not a reuse of the calculus terms; the
    elaboration below is the formal counterpart of "the machine you
    read is the term that runs."

    Results in this slice:

    - [elaboration_preserves_declared_authority] (B1): a well-formed
      machine's elaboration is well-typed in lambda^intent with the
      machine's DECLARED capability set as its effect annotation.
      The capability header of the machine is not documentation; it
      is the type of the elaborated term.

    - [machine_header_honest]: composing B1 with the calculus's
      static_capability_confinement — if a capability class is not
      in the machine's declared header, the elaborated term contains
      NO ask of that class anywhere. Reading the header tells you
      the machine's entire authority.

    - [undeclared_action_rejected]: non-vacuity — a machine whose
      flow uses an undeclared capability is rejected by the
      well-formedness check (the header cannot lie by omission).

    Scope notes (slice 2 targets): action parameters are literals
    because the calculus's T_Ask types only value parameters;
    ref-valued action parameters await a let-expanded T_Ask
    admissibility lemma. Trace-level semantic preservation (B2) and
    the transfer corollaries (B3) build on this slice.

    Reference: OSI paper; extension program in
    docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool
  Arith.Arith
  Lia.

From MashinGov.lambda_intent Require Import Syntax Typing.

Import ListNotations.
Open Scope list_scope.

(* ================================================================== *)
(** ** Auxiliary: last_error *)
(* ================================================================== *)

Fixpoint last_error {A : Type} (l : list A) : option A :=
  match l with
  | nil => None
  | x :: nil => Some x
  | _ :: rest => last_error rest
  end.

Lemma last_error_app :
  forall (A : Type) (l : list A) (x : A),
    last_error (l ++ (x :: nil)) = Some x.
Proof.
  intros A l x. induction l as [| a l IH].
  - reflexivity.
  - simpl. destruct (l ++ (x :: nil)) eqn:E.
    + exfalso. apply app_eq_nil in E. destruct E as [_ E]. discriminate.
    + congruence.
Qed.

(* ================================================================== *)
(** ** Auxiliary capability lemmas (local, axiom-free) *)
(* ================================================================== *)

Lemma cap_mem_app :
  forall k ks1 ks2,
    cap_mem k (ks1 ++ ks2) = orb (cap_mem k ks1) (cap_mem k ks2).
Proof.
  intros k ks1 ks2. unfold cap_mem. apply existsb_app.
Qed.

Lemma cap_subset_empty_l :
  forall ks, cap_subset cap_empty ks.
Proof.
  intros ks k H. simpl in H. discriminate.
Qed.

Lemma cap_mem_singleton_inv :
  forall k k', cap_mem k (cap_singleton k') = true -> k = k'.
Proof.
  intros k k' H. unfold cap_mem, cap_singleton in H. simpl in H.
  destruct (cap_class_eq_dec k k') as [Heq | Hneq].
  - exact Heq.
  - simpl in H. discriminate.
Qed.

Lemma cap_subset_singleton :
  forall k ks, cap_mem k ks = true -> cap_subset (cap_singleton k) ks.
Proof.
  intros k ks Hmem k' Hk'.
  apply cap_mem_singleton_inv in Hk'. subst. exact Hmem.
Qed.

Lemma cap_subset_union_self :
  forall ks, cap_subset (cap_union ks ks) ks.
Proof.
  intros ks k H. unfold cap_union in H. rewrite cap_mem_app in H.
  apply orb_prop in H. destruct H; assumption.
Qed.

(* ================================================================== *)
(** ** MT_core surface syntax *)
(* ================================================================== *)

(** Literals: the machine surface's ground values. *)
Inductive mt_lit : Type :=
  | MLInt  : nat -> mt_lit
  | MLBool : bool -> mt_lit
  | MLStr  : string -> mt_lit.

Definition lit_ty (l : mt_lit) : ty :=
  match l with
  | MLInt _  => TInt
  | MLBool _ => TBool
  | MLStr _  => TString
  end.

Definition elab_lit (l : mt_lit) : tm :=
  match l with
  | MLInt n  => tint n
  | MLBool b => tbool b
  | MLStr s  => tstr s
  end.

Lemma elab_lit_value : forall l, value (elab_lit l).
Proof. destruct l; constructor. Qed.

Lemma elab_lit_typed :
  forall Gamma l, has_type Gamma (elab_lit l) (lit_ty l) cap_empty.
Proof. destruct l; constructor. Qed.

(** Expressions: a literal, or a reference to the output of an
    EARLIER step (0-based position in the flow). *)
Inductive mt_expr : Type :=
  | MELit : mt_lit -> mt_expr
  | MERef : nat -> mt_expr.

(** Steps: pure computation, a governed action (uses k; do
    action/target with literal params), or a two-way decide. *)
Inductive mt_step : Type :=
  | MSCompute : mt_expr -> mt_step
  | MSAction  : cap_class -> string -> string -> mt_lit -> mt_step
  | MSDecide  : mt_expr -> mt_expr -> mt_expr -> mt_step.

(** A machine: the declared capability header and the flow. The
    machine's result is the last step's output. *)
Record mt_machine : Type := mk_mt_machine {
  mm_caps  : cap_set;
  mm_steps : list mt_step;
}.

(* ================================================================== *)
(** ** Surface typing (the machine checker) *)
(* ================================================================== *)

(** [outs] lists the output types of the steps checked so far, in
    flow order: step i's output type at position i. *)

Definition expr_ty (outs : list ty) (e : mt_expr) : option ty :=
  match e with
  | MELit l => Some (lit_ty l)
  | MERef i => nth_error outs i
  end.

Definition step_ty (outs : list ty) (s : mt_step) : option ty :=
  match s with
  | MSCompute e => expr_ty outs e
  | MSAction k _ _ _ => Some (TResponse k)
  | MSDecide c t f =>
      match expr_ty outs c, expr_ty outs t, expr_ty outs f with
      | Some TBool, Some T1, Some T2 =>
          if ty_eq_dec T1 T2 then Some T1 else None
      | _, _, _ => None
      end
  end.

Fixpoint steps_ty (outs : list ty) (ss : list mt_step)
  : option (list ty) :=
  match ss with
  | nil => Some outs
  | s :: rest =>
      match step_ty outs s with
      | Some T => steps_ty (outs ++ (T :: nil)) rest
      | None => None
      end
  end.

(** Every action step's class must be in the declared header. *)
Fixpoint steps_caps_ok (caps : cap_set) (ss : list mt_step) : bool :=
  match ss with
  | nil => true
  | MSAction k _ _ _ :: rest =>
      andb (cap_mem k caps) (steps_caps_ok caps rest)
  | _ :: rest => steps_caps_ok caps rest
  end.

(* ================================================================== *)
(** ** Elaboration into lambda^intent *)
(* ================================================================== *)

(** [depth] = number of step outputs in scope. Step i's output, seen
    from depth j > i, is de Bruijn index (j - 1 - i). *)

Definition elab_expr (depth : nat) (e : mt_expr) : tm :=
  match e with
  | MELit l => elab_lit l
  | MERef i => tvar (depth - S i)
  end.

Definition elab_step (depth : nat) (s : mt_step) : tm :=
  match s with
  | MSCompute e => elab_expr depth e
  | MSAction k a tgt p => task k a tgt (elab_lit p)
  | MSDecide c t f =>
      tif (elab_expr depth c) (elab_expr depth t) (elab_expr depth f)
  end.

Fixpoint elab_steps (depth : nat) (ss : list mt_step) : tm :=
  match ss with
  | nil => tint 0
  | s :: nil => elab_step depth s
  | s :: rest => tlet (elab_step depth s) (elab_steps (S depth) rest)
  end.

(** The machine IS the term: elaborate the flow at depth 0. *)
Definition elab (m : mt_machine) : tm :=
  elab_steps 0 (mm_steps m).

(* ================================================================== *)
(** ** Context correspondence *)
(* ================================================================== *)

(** The lambda^intent context at depth (List.length outs) is the REVERSE
    of the accumulated output types: the most recent step is de
    Bruijn index 0. *)

Lemma rev_nth_error :
  forall (outs : list ty) (i : nat),
    i < List.length outs ->
    nth_error (rev outs) (List.length outs - S i) = nth_error outs i.
Proof.
  induction outs as [| o rest IH]; intros i Hi.
  - simpl in Hi. lia.
  - destruct i as [| i'].
    + (* first element of outs = last of rev *)
      simpl. rewrite Nat.sub_0_r.
      rewrite nth_error_app2 by (rewrite rev_length; lia).
      rewrite rev_length. rewrite Nat.sub_diag. reflexivity.
    + (* later element: inside rev rest *)
      simpl. simpl in Hi.
      rewrite nth_error_app1 by (rewrite rev_length; lia).
      apply IH. lia.
Qed.

Lemma elab_expr_typed :
  forall outs e T,
    expr_ty outs e = Some T ->
    has_type (rev outs) (elab_expr (List.length outs) e) T cap_empty.
Proof.
  intros outs e T He.
  destruct e as [l | i]; simpl in *.
  - inversion He; subst. apply elab_lit_typed.
  - apply T_Var. unfold ctx_lookup.
    assert (Hi : i < List.length outs)
      by (apply nth_error_Some; congruence).
    rewrite rev_nth_error by exact Hi. exact He.
Qed.

(* ================================================================== *)
(** ** Step typing *)
(* ================================================================== *)

Lemma elab_step_typed :
  forall outs s T caps,
    step_ty outs s = Some T ->
    (forall k a tgt p, s = MSAction k a tgt p -> cap_mem k caps = true) ->
    has_type (rev outs) (elab_step (List.length outs) s) T caps.
Proof.
  intros outs s T caps Hs Hcap.
  destruct s as [e | k a tgt p | c t f]; simpl in *.
  - (* compute: pure, subsume empty into caps *)
    eapply T_Sub.
    + apply elab_expr_typed. exact Hs.
    + apply cap_subset_empty_l.
  - (* action: T_Ask at {k}, subsume into caps *)
    inversion Hs; subst.
    eapply T_Sub.
    + apply T_Ask. apply elab_lit_value.
    + apply cap_subset_singleton. eapply Hcap. reflexivity.
  - (* decide: three pure parts; unions of empties reduce to empty *)
    destruct (expr_ty outs c) as [Tc |] eqn:Hc; try discriminate.
    destruct Tc; try discriminate.
    destruct (expr_ty outs t) as [T1 |] eqn:Ht; try discriminate.
    destruct (expr_ty outs f) as [T2 |] eqn:Hf; try discriminate.
    destruct (ty_eq_dec T1 T2) as [Heq | ]; try discriminate.
    inversion Hs; subst.
    eapply T_Sub.
    + apply T_If.
      * apply elab_expr_typed. exact Hc.
      * apply elab_expr_typed. exact Ht.
      * apply elab_expr_typed. exact Hf.
    + apply cap_subset_empty_l.
Qed.

(* ================================================================== *)
(** ** Flow typing *)
(* ================================================================== *)

Lemma elab_steps_typed :
  forall ss outs tys caps,
    steps_ty outs ss = Some tys ->
    steps_caps_ok caps ss = true ->
    ss <> nil ->
    exists T,
      last_error tys = Some T /\
      has_type (rev outs) (elab_steps (List.length outs) ss) T caps.
Proof.
  induction ss as [| s rest IH]; intros outs tys caps Hty Hcaps Hne.
  - exfalso. apply Hne. reflexivity.
  - simpl in Hty.
    destruct (step_ty outs s) as [T |] eqn:Hstep; try discriminate.
    (* the caps precondition for this step *)
    assert (Hthis : forall k a tgt p,
               s = MSAction k a tgt p -> cap_mem k caps = true).
    { intros k a tgt p Heq. subst s. simpl in Hcaps.
      apply andb_prop in Hcaps. destruct Hcaps as [Hk _]. exact Hk. }
    assert (Hrest_caps : steps_caps_ok caps rest = true).
    { destruct s; simpl in Hcaps; auto.
      apply andb_prop in Hcaps. destruct Hcaps as [_ Hr]. exact Hr. }
    destruct rest as [| s2 rest'].
    + (* last step: its output is the machine's result *)
      simpl in Hty. inversion Hty; subst tys.
      exists T. split.
      * apply last_error_app.
      * simpl. apply elab_step_typed; assumption.
    + (* interior step: let-bind and continue *)
      destruct (IH (outs ++ (T :: nil)) tys caps Hty Hrest_caps ltac:(discriminate))
        as [T' [Hlast Hbody]].
      exists T'. split; [exact Hlast |].
      change (elab_steps (List.length outs) (s :: s2 :: rest'))
        with (tlet (elab_step (List.length outs) s)
                   (elab_steps (S (List.length outs)) (s2 :: rest'))).
      eapply T_Sub.
      * apply T_Let with (T1 := T).
        -- apply elab_step_typed; eassumption.
        -- replace (S (List.length outs)) with (List.length (outs ++ (T :: nil)))
             by (rewrite app_length; simpl; lia).
           replace (T :: rev outs) with (rev (outs ++ (T :: nil)))
             by (rewrite rev_app_distr; reflexivity).
           exact Hbody.
      * apply cap_subset_union_self.
Qed.

(* ================================================================== *)
(** ** B1: The machine's declared header IS the term's authority *)
(* ================================================================== *)

(** A well-formed machine elaborates to a well-typed lambda^intent
    term whose effect annotation is exactly the declared capability
    set of the machine's header. *)

Theorem elaboration_preserves_declared_authority :
  forall (m : mt_machine) (tys : list ty) (T : ty),
    steps_ty nil (mm_steps m) = Some tys ->
    last_error tys = Some T ->
    steps_caps_ok (mm_caps m) (mm_steps m) = true ->
    mm_steps m <> nil ->
    has_type nil (elab m) T (mm_caps m).
Proof.
  intros m tys T Hty Hlast Hcaps Hne.
  destruct (elab_steps_typed (mm_steps m) nil tys (mm_caps m)
              Hty Hcaps Hne) as [T' [Hlast' Htyped]].
  rewrite Hlast in Hlast'. inversion Hlast'; subst T'.
  exact Htyped.
Qed.

(* ================================================================== *)
(** ** Reading the header tells you the machine's entire authority *)
(* ================================================================== *)

(** Composing B1 with the calculus's static capability confinement:
    a capability class absent from the machine's declared header
    does not occur as an ask ANYWHERE in the elaborated term. The
    header is the complete authority surface of the machine. *)

Corollary machine_header_honest :
  forall (m : mt_machine) (tys : list ty) (T : ty) (k : cap_class),
    steps_ty nil (mm_steps m) = Some tys ->
    last_error tys = Some T ->
    steps_caps_ok (mm_caps m) (mm_steps m) = true ->
    mm_steps m <> nil ->
    cap_mem k (mm_caps m) = false ->
    contains_ask_k (elab m) k = false.
Proof.
  intros m tys T k Hty Hlast Hcaps Hne Hk.
  eapply static_capability_confinement.
  - apply (elaboration_preserves_declared_authority m tys T); assumption.
  - exact Hk.
Qed.

(* ================================================================== *)
(** ** Non-vacuity *)
(* ================================================================== *)

(** The header cannot lie by omission: a flow that uses an
    undeclared capability is rejected by the well-formedness check. *)

Example undeclared_action_rejected :
  steps_caps_ok cap_empty
    (MSAction CapNetwork "http.get" "https://example.org" (MLStr "") :: nil)
  = false.
Proof. reflexivity. Qed.

(** A concrete two-step machine — a governed fetch followed by a
    computation over its response — is well-formed and typed at
    exactly its declared header. *)

Definition demo_machine : mt_machine :=
  mk_mt_machine
    (CapNetwork :: nil)
    (MSAction CapNetwork "http.get" "https://mashin.live" (MLStr "")
       :: MSCompute (MERef 0) :: nil).

Example demo_machine_typed :
  has_type nil (elab demo_machine) (TResponse CapNetwork) (CapNetwork :: nil).
Proof.
  apply (elaboration_preserves_declared_authority
           demo_machine
           (TResponse CapNetwork :: TResponse CapNetwork :: nil)
           (TResponse CapNetwork)).
  - reflexivity.
  - reflexivity.
  - reflexivity.
  - discriminate.
Qed.

Example demo_machine_no_file_access :
  contains_ask_k (elab demo_machine) CapFile = false.
Proof. reflexivity. Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                                    | What It Says                                     |
    |-------------------------------------------|--------------------------------------------------|
    | mt_machine / elab                         | Machine surface + elaboration into the calculus  |
    | elab_expr_typed / elab_step_typed         | Expressions and steps elaborate well-typed       |
    | elaboration_preserves_declared_authority  | B1: declared header = the term's effect type     |
    | machine_header_honest                     | Undeclared capability => no such ask ANYWHERE    |
    | undeclared_action_rejected                | The header cannot lie by omission                |
    | demo_machine_*                            | Concrete machine, typed at its header            |

    Slice 2 (next): ref-valued action parameters (let-expanded
    T_Ask admissibility), decide over step suffixes, and B2 —
    trace-level semantic preservation (the machine's actions appear
    as the run's LGov/LEff labels, in order, under the calculus's
    governed reduction). *)
