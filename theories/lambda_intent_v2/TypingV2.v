(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * TypingV2: lambda^intent v2 — Evaluated Action Parameters (typing)

    Version 2 of the intent calculus. Ruled 2026-08-15
    (intent-calculus-extension:5, option 1): lambda_intent v1 stays
    FROZEN as the published artifact; v2 is a separate development.

    The single change from v1's type system: [T2_Ask] replaces
    [T_Ask]. In v1, an action's parameter must be a syntactic value
    and is not typed. In v2, the parameter is an arbitrary TYPED
    term, and the action's capability set is the union of the
    parameter's capabilities and the action's own class:

        Gamma |- p : Tp ! kap
        --------------------------------------------------- (T2_Ask)
        Gamma |- ask_k(a, tgt, p) : Response k ! kap U {k}

    This is what lets a machine's action CONSUME an earlier step's
    output — the essence of a data-flowing pipeline — inside the
    proof model.

    Because parameters can now compute, the syntactic occurrence
    function must look inside them: [contains_ask_k2] recurses into
    action parameters (v1's deliberately did not, because v1 params
    were inert values). Static capability confinement is re-proved
    for the new rule: a class absent from a term's capability set
    occurs in NO ask position, including inside parameters.

    Terms, values, capability sets, policies, labels, and
    configurations are UNCHANGED — v2 reuses v1's Syntax wholesale.

    Reference: intent-calculus-extension:5 in specs/decisions.yaml;
    program doc docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool
  Arith.Arith.

From MashinGov.lambda_intent Require Import Syntax Typing.

Import ListNotations.
Open Scope list_scope.

(* ================================================================== *)
(** ** The v2 typing judgment *)
(* ================================================================== *)

Inductive has_type2 : context -> tm -> ty -> cap_set -> Prop :=

  (* --- Values (all pure) --- *)

  | T2_Int : forall Gamma n,
      has_type2 Gamma (tint n) TInt cap_empty

  | T2_Bool : forall Gamma b,
      has_type2 Gamma (tbool b) TBool cap_empty

  | T2_Str : forall Gamma s,
      has_type2 Gamma (tstr s) TString cap_empty

  | T2_Var : forall Gamma x T,
      ctx_lookup Gamma x = Some T ->
      has_type2 Gamma (tvar x) T cap_empty

  | T2_Denied : forall Gamma k,
      has_type2 Gamma tdenied (TResponse k) cap_empty

  | T2_Suspended : forall Gamma k,
      has_type2 Gamma tsuspended (TResponse k) cap_empty

  | T2_Nil : forall Gamma T,
      has_type2 Gamma tnil (TList T) cap_empty

  | T2_Abs : forall Gamma T1 T2 body kap,
      has_type2 (T1 :: Gamma) body T2 kap ->
      has_type2 Gamma (tabs T1 body) (TArrow T1 T2) kap

  | T2_App : forall Gamma e1 e2 T1 T2 kap1 kap2,
      has_type2 Gamma e1 (TArrow T1 T2) kap1 ->
      has_type2 Gamma e2 T1 kap2 ->
      has_type2 Gamma (tapp e1 e2) T2 (cap_union kap1 kap2)

  | T2_Let : forall Gamma e1 e2 T1 T2 kap1 kap2,
      has_type2 Gamma e1 T1 kap1 ->
      has_type2 (T1 :: Gamma) e2 T2 kap2 ->
      has_type2 Gamma (tlet e1 e2) T2 (cap_union kap1 kap2)

  | T2_If : forall Gamma e1 e2 e3 T kap1 kap2 kap3,
      has_type2 Gamma e1 TBool kap1 ->
      has_type2 Gamma e2 T kap2 ->
      has_type2 Gamma e3 T kap3 ->
      has_type2 Gamma (tif e1 e2 e3) T (cap_union kap1 (cap_union kap2 kap3))

  | T2_Pair : forall Gamma e1 e2 T1 T2 kap1 kap2,
      has_type2 Gamma e1 T1 kap1 ->
      has_type2 Gamma e2 T2 kap2 ->
      has_type2 Gamma (tpair e1 e2) (TProd T1 T2) (cap_union kap1 kap2)

  | T2_Fst : forall Gamma e T1 T2 kap,
      has_type2 Gamma e (TProd T1 T2) kap ->
      has_type2 Gamma (tfst e) T1 kap

  | T2_Snd : forall Gamma e T1 T2 kap,
      has_type2 Gamma e (TProd T1 T2) kap ->
      has_type2 Gamma (tsnd e) T2 kap

  | T2_Cons : forall Gamma e1 e2 T kap1 kap2,
      has_type2 Gamma e1 T kap1 ->
      has_type2 Gamma e2 (TList T) kap2 ->
      has_type2 Gamma (tcons e1 e2) (TList T) (cap_union kap1 kap2)

  | T2_Fix : forall Gamma body T kap,
      has_type2 (T :: Gamma) body T kap ->
      has_type2 Gamma (tfix T body) T kap

  (* --- THE v2 RULE: the parameter is typed; capabilities union --- *)

  | T2_Ask : forall Gamma k a tgt p Tp kap,
      has_type2 Gamma p Tp kap ->
      has_type2 Gamma (task k a tgt p)
        (TResponse k)
        (cap_union kap (cap_singleton k))

  | T2_Sub : forall Gamma e T kap kap',
      has_type2 Gamma e T kap ->
      cap_subset kap kap' ->
      has_type2 Gamma e T kap'.

(* ================================================================== *)
(** ** Occurrence, parameters included *)
(* ================================================================== *)

(** Unlike v1's [contains_ask_k], the v2 occurrence function looks
    INSIDE action parameters, because parameters now compute.
    Lambda and fix bodies remain latent, as in v1. *)

Fixpoint contains_ask_k2 (e : tm) (k : cap_class) : bool :=
  match e with
  | task k' _ _ p =>
    match cap_class_eq_dec k k' with
    | left _ => true
    | right _ => contains_ask_k2 p k
    end
  | tabs _ _ => false
  | tfix _ _ => false
  | tapp e1 e2 => contains_ask_k2 e1 k || contains_ask_k2 e2 k
  | tlet e1 e2 => contains_ask_k2 e1 k || contains_ask_k2 e2 k
  | tif e1 e2 e3 =>
    contains_ask_k2 e1 k || contains_ask_k2 e2 k || contains_ask_k2 e3 k
  | tfst e => contains_ask_k2 e k
  | tsnd e => contains_ask_k2 e k
  | tpair e1 e2 => contains_ask_k2 e1 k || contains_ask_k2 e2 k
  | tcons e1 e2 => contains_ask_k2 e1 k || contains_ask_k2 e2 k
  | _ => false
  end.

(* ================================================================== *)
(** ** Static capability confinement, v2 *)
(* ================================================================== *)

(** If a term is typed with capability set kappa and k is not in
    kappa, the term contains no ask_k anywhere — INCLUDING inside
    action parameters. Strictly stronger occurrence coverage than
    v1's confinement, under the stronger typing rule. *)

Theorem static_capability_confinement2 :
  forall Gamma e T kap k,
    has_type2 Gamma e T kap ->
    cap_mem k kap = false ->
    contains_ask_k2 e k = false.
Proof.
  intros Gamma e T kap k Htype.
  induction Htype; intros Hnotin; simpl; try reflexivity.
  - (* T2_App *)
    apply Bool.orb_false_iff. split.
    + apply IHHtype1. destruct (cap_mem_union_false _ _ _ Hnotin). exact H.
    + apply IHHtype2. destruct (cap_mem_union_false _ _ _ Hnotin). exact H0.
  - (* T2_Let *)
    apply Bool.orb_false_iff. split.
    + apply IHHtype1. destruct (cap_mem_union_false _ _ _ Hnotin). exact H.
    + apply IHHtype2. destruct (cap_mem_union_false _ _ _ Hnotin). exact H0.
  - (* T2_If *)
    repeat rewrite Bool.orb_false_iff. repeat split.
    + apply IHHtype1.
      destruct (cap_mem_union_false _ _ _ Hnotin) as [Hk1 _]. exact Hk1.
    + apply IHHtype2.
      destruct (cap_mem_union_false _ _ _ Hnotin) as [_ Hk23].
      destruct (cap_mem_union_false _ _ _ Hk23) as [Hk2 _]. exact Hk2.
    + apply IHHtype3.
      destruct (cap_mem_union_false _ _ _ Hnotin) as [_ Hk23].
      destruct (cap_mem_union_false _ _ _ Hk23) as [_ Hk3]. exact Hk3.
  - (* T2_Pair *)
    apply Bool.orb_false_iff. split.
    + apply IHHtype1. destruct (cap_mem_union_false _ _ _ Hnotin). exact H.
    + apply IHHtype2. destruct (cap_mem_union_false _ _ _ Hnotin). exact H0.
  - (* T2_Fst *) apply IHHtype. exact Hnotin.
  - (* T2_Snd *) apply IHHtype. exact Hnotin.
  - (* T2_Cons *)
    apply Bool.orb_false_iff. split.
    + apply IHHtype1. destruct (cap_mem_union_false _ _ _ Hnotin). exact H.
    + apply IHHtype2. destruct (cap_mem_union_false _ _ _ Hnotin). exact H0.
  - (* T2_Ask: k not in kap U {k0} *)
    destruct (cap_mem_union_false _ _ _ Hnotin) as [Hkap Hk0].
    destruct (cap_class_eq_dec k k0) as [Heq | Hneq].
    + subst. rewrite cap_mem_singleton in Hk0. discriminate.
    + apply IHHtype. exact Hkap.
  - (* T2_Sub *)
    apply IHHtype.
    destruct (cap_mem k kap) eqn:E; auto.
    apply H in E. congruence.
Qed.

(** Pure v2 terms contain no ask at all, parameters included. *)
Corollary purity_no_ask2 :
  forall Gamma e T k,
    has_type2 Gamma e T cap_empty ->
    contains_ask_k2 e k = false.
Proof.
  intros Gamma e T k H.
  apply (static_capability_confinement2 Gamma e T cap_empty k H).
  apply cap_mem_empty.
Qed.

(* ================================================================== *)
(** ** v1 relationship at the value/pure boundary *)
(* ================================================================== *)

(** Where v1 and v2 overlap — an action whose parameter is a PURE
    value — the two rules assign the same type and the same
    capability set (cap_union cap_empty {k} is definitionally {k}).
    v2 restricts v1's rule by demanding the parameter be typed, and
    extends it by admitting computing parameters. *)

Lemma T2_Ask_value :
  forall Gamma k a tgt p Tp,
    has_type2 Gamma p Tp cap_empty ->
    has_type2 Gamma (task k a tgt p) (TResponse k) (cap_singleton k).
Proof.
  intros Gamma k a tgt p Tp Hp.
  change (cap_singleton k)
    with (cap_union cap_empty (cap_singleton k)).
  eapply T2_Ask; eauto.
Qed.
