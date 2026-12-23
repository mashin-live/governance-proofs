(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * ConfinementV2: Run-Time Capability Confinement for lambda^intent v2

    The last metatheory pillar of v2: what a term's capability set
    PROMISES statically is what any run of it DOES dynamically.
    Every governance label a v2 run adds to its trace is at a
    capability class contained in the term's typing capability set —
    including governance that fires INSIDE an action's parameter
    (nested actions), the position v1 did not have.

    v1's proof (Metatheory.v, capability_confinement) rests on a
    cap-subset-tracking variant of preservation. This file ports
    that chain to has_type2/step2:

    - strengthened typing inversions ([typing_*_inv_sub2]) — each
      subterm's capability set is a SUBSET of the whole term's;
      [typing_ask_inv_sub2] is the v2-specific one: the parameter's
      capability set is bounded by the action's, and the action's
      own class is a member;
    - [substitution_at_pos_gen_sub2] / [subst_gen_top_sub2] —
      substitution with a subset bound; the T2_Ask case is a plain
      congruence case (v1 needed a value-preservation argument);
    - [plug_pres_sub2] — subset-tracking context preservation, with
      the EC2_AskParam case: a step inside a parameter keeps the
      action's capability set bounded (the parameter narrows, the
      action's own class is already accounted);
    - [preservation_subset2] — stepping never GROWS the capability
      set: the resulting term's capabilities are a subset of the
      original's;
    - [step_gov_cap2] / [capability_confinement2] — THE theorem:
      any new LGov k label in any v2 run has k in the initial
      term's typing capability set;
    - [undeclared_class_never_governed2] — the contrapositive
      reading: a class absent from the type never reaches
      governance in the first place;
    - [nested_action_confined] — the showcase instantiation on the
      ask-in-ask term (MediationV2's nested_action_typed): every
      governance decision in any of its runs is at CapNetwork or
      CapEmail. Confinement covers parameter-position governance,
      which is exactly what v2 added.

    Axiom base: the two disclosed realize-oracle axioms only
    (realize_is_value / realize_well_typed, through
    realize_typed_v2) — the same trust base as v1's confinement.

    Reference: intent-calculus-extension:5 (RULED: version v2);
    program doc docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool
  Arith.Arith
  Lia.

From MashinGov.lambda_intent Require Import Syntax Typing Semantics Metatheory.
From MashinGov.lambda_intent_v2 Require Import TypingV2 SemanticsV2 PreservationV2.

Import ListNotations.
Open Scope list_scope.

(* ================================================================== *)
(** ** Auxiliary: a member's singleton is a subset *)
(* ================================================================== *)

Lemma cap_mem_singleton_inv2 :
  forall k k', cap_mem k (cap_singleton k') = true -> k = k'.
Proof.
  intros k k' H. unfold cap_mem, cap_singleton in H. simpl in H.
  destruct (cap_class_eq_dec k k') as [Heq | Hneq].
  - exact Heq.
  - simpl in H. discriminate.
Qed.

Lemma cap_singleton_subset :
  forall k ks, cap_mem k ks = true -> cap_subset (cap_singleton k) ks.
Proof.
  intros k ks Hmem k' Hk'.
  apply cap_mem_singleton_inv2 in Hk'. subst. exact Hmem.
Qed.

(* ================================================================== *)
(** ** Strengthened typing inversions for has_type2 *)
(* ================================================================== *)

Lemma typing_abs_type_sub2 : forall T1 body T kap,
  has_type2 nil (tabs T1 body) T kap ->
  exists kf T2, T = TArrow T1 T2 /\ has_type2 (T1 :: nil) body T2 kf /\
    cap_subset kf kap.
Proof. intros. remember (@nil ty) as G. remember (tabs T1 body) as e.
  induction H; subst; try discriminate.
  - injection Heqe as Ha Hb. subst. exists kap, T2. repeat split; auto.
    apply cap_subset_refl.
  - destruct (IHhas_type2 eq_refl eq_refl) as [kf2 [T2' [Heq [Hb Hsub]]]].
    exists kf2, T2'. repeat split; auto. eapply cap_subset_trans; eauto.
Qed.

Lemma typing_app_inv_sub2 : forall e1 e2 T kap,
  has_type2 nil (tapp e1 e2) T kap ->
  exists T1 k1 k2, has_type2 nil e1 (TArrow T1 T) k1 /\
    has_type2 nil e2 T1 k2 /\ cap_subset k1 kap /\ cap_subset k2 kap.
Proof. intros. remember (@nil ty) as G. remember (tapp e1 e2) as e.
  induction H; subst; try discriminate.
  - injection Heqe as; subst.
    exists T1, kap1, kap2. repeat split; auto;
      [apply cap_subset_union_l | apply cap_subset_union_r].
  - destruct (IHhas_type2 eq_refl eq_refl) as [T1 [k1 [k2 [H1 [H2 [Hs1 Hs2]]]]]].
    exists T1, k1, k2. repeat split; auto; eapply cap_subset_trans; eauto.
Qed.

Lemma typing_let_inv_sub2 : forall e1 e2 T kap,
  has_type2 nil (tlet e1 e2) T kap ->
  exists T1 k1 k2, has_type2 nil e1 T1 k1 /\ has_type2 (T1 :: nil) e2 T k2 /\
    cap_subset k1 kap /\ cap_subset k2 kap.
Proof. intros. remember (@nil ty) as G. remember (tlet e1 e2) as e.
  induction H; subst; try discriminate.
  - injection Heqe as; subst.
    exists T1, kap1, kap2. repeat split; auto;
      [apply cap_subset_union_l | apply cap_subset_union_r].
  - destruct (IHhas_type2 eq_refl eq_refl) as [T1 [k1 [k2 [H1 [H2 [Hs1 Hs2]]]]]].
    exists T1, k1, k2. repeat split; auto; eapply cap_subset_trans; eauto.
Qed.

Lemma typing_if_inv_sub2 : forall e1 e2 e3 T kap,
  has_type2 nil (tif e1 e2 e3) T kap ->
  exists k1 k2 k3, has_type2 nil e1 TBool k1 /\ has_type2 nil e2 T k2 /\
    has_type2 nil e3 T k3 /\
    cap_subset k1 kap /\ cap_subset k2 kap /\ cap_subset k3 kap.
Proof. intros. remember (@nil ty) as G. remember (tif e1 e2 e3) as e.
  induction H; subst; try discriminate.
  - injection Heqe as; subst.
    exists kap1, kap2, kap3. repeat split; auto.
    + eapply cap_subset_trans. apply cap_subset_union_l. apply cap_subset_refl.
    + eapply cap_subset_trans. apply cap_subset_union_l.
      eapply cap_subset_trans. 2: apply cap_subset_union_r. apply cap_subset_refl.
    + eapply cap_subset_trans. apply cap_subset_union_r.
      eapply cap_subset_trans. 2: apply cap_subset_union_r. apply cap_subset_refl.
  - destruct (IHhas_type2 eq_refl eq_refl) as [k1 [k2 [k3 [? [? [? [? [? ?]]]]]]]].
    exists k1, k2, k3. repeat split; auto; eapply cap_subset_trans; eauto.
Qed.

Lemma typing_pair_inv_sub2 : forall v1 v2 T kap,
  has_type2 nil (tpair v1 v2) T kap ->
  exists T1 T2 k1 k2, T = TProd T1 T2 /\ has_type2 nil v1 T1 k1 /\
    has_type2 nil v2 T2 k2 /\ cap_subset k1 kap /\ cap_subset k2 kap.
Proof. intros. remember (@nil ty) as G. remember (tpair v1 v2) as e.
  induction H; subst; try discriminate.
  - injection Heqe as Ha Hb. subst.
    exists T1, T2, kap1, kap2. repeat split; auto;
      [apply cap_subset_union_l | apply cap_subset_union_r].
  - destruct (IHhas_type2 eq_refl eq_refl) as [T1 [T2 [k1 [k2 [? [? [? [? ?]]]]]]]].
    exists T1, T2, k1, k2. repeat split; auto; eapply cap_subset_trans; eauto.
Qed.

Lemma typing_cons_inv_sub2 : forall v1 v2 T kap,
  has_type2 nil (tcons v1 v2) T kap ->
  exists T1 k1 k2, T = TList T1 /\ has_type2 nil v1 T1 k1 /\
    has_type2 nil v2 (TList T1) k2 /\ cap_subset k1 kap /\ cap_subset k2 kap.
Proof. intros. remember (@nil ty) as G. remember (tcons v1 v2) as e.
  induction H; subst; try discriminate.
  - injection Heqe as Ha Hb. subst.
    exists T, kap1, kap2. repeat split; auto;
      [apply cap_subset_union_l | apply cap_subset_union_r].
  - destruct (IHhas_type2 eq_refl eq_refl) as [T1 [k1 [k2 [? [? [? [? ?]]]]]]].
    exists T1, k1, k2. repeat split; auto; eapply cap_subset_trans; eauto.
Qed.

Lemma typing_fst_inv_sub2 : forall e0 T kap,
  has_type2 nil (tfst e0) T kap ->
  exists T2 k0, has_type2 nil e0 (TProd T T2) k0 /\ cap_subset k0 kap.
Proof. intros. remember (@nil ty) as G. remember (tfst e0) as e.
  induction H; subst; try discriminate.
  - injection Heqe as. subst. eauto using cap_subset_refl.
  - destruct (IHhas_type2 eq_refl eq_refl) as [T2 [k0 [? ?]]].
    exists T2, k0. split; auto. eapply cap_subset_trans; eauto.
Qed.

Lemma typing_snd_inv_sub2 : forall e0 T kap,
  has_type2 nil (tsnd e0) T kap ->
  exists T1 k0, has_type2 nil e0 (TProd T1 T) k0 /\ cap_subset k0 kap.
Proof. intros. remember (@nil ty) as G. remember (tsnd e0) as e.
  induction H; subst; try discriminate.
  - injection Heqe as. subst. eauto using cap_subset_refl.
  - destruct (IHhas_type2 eq_refl eq_refl) as [T1 [k0 [? ?]]].
    exists T1, k0. split; auto. eapply cap_subset_trans; eauto.
Qed.

Lemma typing_fix_inv_sub2 : forall T0 body T kap,
  has_type2 nil (tfix T0 body) T kap ->
  T = T0 /\ exists k0, has_type2 (T0 :: nil) body T0 k0 /\ cap_subset k0 kap.
Proof. intros. remember (@nil ty) as G. remember (tfix T0 body) as e.
  induction H; subst; try discriminate.
  - injection Heqe as. subst. split; auto. eauto using cap_subset_refl.
  - destruct (IHhas_type2 eq_refl eq_refl) as [? [k0 [? ?]]].
    split; auto. exists k0. split; auto. eapply cap_subset_trans; eauto.
Qed.

(** The v2-specific inversion: the parameter's capability set is
    BOUNDED by the action's, and the action's own class is a
    member. This is the two-sided reading of T2_Ask's union. *)
Lemma typing_ask_inv_sub2 : forall k a tgt p T kap,
  has_type2 nil (task k a tgt p) T kap ->
  T = TResponse k /\ cap_mem k kap = true /\
  exists Tp kp, has_type2 nil p Tp kp /\ cap_subset kp kap.
Proof. intros. remember (@nil ty) as G. remember (task k a tgt p) as e.
  induction H; subst; try discriminate.
  - injection Heqe as; subst. split; [reflexivity |]. split.
    + apply cap_mem_union_true_r. apply cap_mem_singleton.
    + exists Tp, kap. split; [assumption | apply cap_subset_union_l].
  - destruct (IHhas_type2 eq_refl eq_refl)
      as [HT [Hmem [Tp0 [kp0 [Hp0 Hs0]]]]].
    split; [exact HT |]. split.
    + apply H0. exact Hmem.
    + exists Tp0, kp0. split; auto. eapply cap_subset_trans; eauto.
Qed.

(** A task term's capability class is always in its typing cap set. *)
Lemma typing_ask_cap2 : forall k a tgt p T kap,
  has_type2 nil (task k a tgt p) T kap -> cap_mem k kap = true.
Proof.
  intros k a tgt p T kap H.
  destruct (typing_ask_inv_sub2 _ _ _ _ _ _ H) as [_ [Hmem _]].
  exact Hmem.
Qed.

(* ================================================================== *)
(** ** Substitution with a subset bound *)
(* ================================================================== *)

Lemma substitution_at_pos_gen_sub2 :
  forall Gamma e T kap,
    has_type2 Gamma e T kap ->
    forall (Gpre Gpost : list ty) T_s s kap_s,
      Gamma = Gpre ++ (T_s :: Gpost) ->
      has_type2 (Gpre ++ Gpost) s T_s kap_s ->
      exists kap_out,
        has_type2 (Gpre ++ Gpost) (subst (List.length Gpre) s e) T kap_out /\
        cap_subset kap_out (cap_union kap kap_s).
Proof.
  intros Gamma e T kap Htype.
  induction Htype; intros Gpre Gpost T_s0 s0 kap_s HG Hs; subst; simpl.
  - eexists; split; [apply T2_Int | apply cap_subset_empty].
  - eexists; split; [apply T2_Bool | apply cap_subset_empty].
  - eexists; split; [apply T2_Str | apply cap_subset_empty].
  - (* T2_Var *)
    unfold ctx_lookup in H.
    destruct (Nat.eqb x (List.length Gpre)) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst.
      rewrite nth_error_app2 in H by lia.
      replace (List.length Gpre - List.length Gpre) with 0 in H by lia.
      simpl in H. injection H as. subst.
      eexists; split; [exact Hs | simpl; apply cap_subset_refl].
    + destruct (Nat.ltb (List.length Gpre) x) eqn:Hlt.
      * apply Nat.ltb_lt in Hlt. eexists; split.
        -- apply T2_Var. unfold ctx_lookup.
           rewrite nth_error_app2 in H by lia.
           replace (x - List.length Gpre) with (S (x - List.length Gpre - 1)) in H by lia.
           simpl in H. rewrite nth_error_app2 by lia.
           replace (pred x - List.length Gpre) with (x - List.length Gpre - 1) by lia.
           exact H.
        -- apply cap_subset_empty.
      * apply Nat.ltb_nlt in Hlt. apply Nat.eqb_neq in Heq.
        assert (x < List.length Gpre) by lia. eexists; split.
        -- apply T2_Var. unfold ctx_lookup.
           rewrite nth_error_app1 in H by lia.
           rewrite nth_error_app1 by lia. exact H.
        -- apply cap_subset_empty.
  - eexists; split; [apply T2_Denied | apply cap_subset_empty].
  - eexists; split; [apply T2_Suspended | apply cap_subset_empty].
  - eexists; split; [apply T2_Nil | apply cap_subset_empty].
  - (* T2_Abs *)
    destruct (IHHtype (T1 :: Gpre) Gpost T_s0 (shift 1 0 s0) kap_s eq_refl
      (shift_preserves_typing2 _ _ _ _ _ Hs)) as [ko [Hko Hsub]].
    eexists; split; [eapply T2_Abs; exact Hko | exact Hsub].
  - (* T2_App *)
    destruct (IHHtype1 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko1 [Hko1 Hs1]].
    destruct (IHHtype2 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko2 [Hko2 Hs2]].
    eexists; split; [eapply T2_App; eassumption |].
    apply cap_subset_union_both.
    + eapply cap_subset_trans. exact Hs1. apply cap_subset_union_both.
      * eapply cap_subset_trans. apply cap_subset_union_l. apply cap_subset_union_l.
      * apply cap_subset_union_r.
    + eapply cap_subset_trans. exact Hs2. apply cap_subset_union_both.
      * eapply cap_subset_trans. apply cap_subset_union_r. apply cap_subset_union_l.
      * apply cap_subset_union_r.
  - (* T2_Let *)
    destruct (IHHtype1 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko1 [Hko1 Hs1]].
    destruct (IHHtype2 (T1 :: Gpre) Gpost T_s0 (shift 1 0 s0) kap_s eq_refl
      (shift_preserves_typing2 _ _ _ _ _ Hs)) as [ko2 [Hko2 Hs2]].
    eexists; split; [eapply T2_Let; eassumption |].
    apply cap_subset_union_both.
    + eapply cap_subset_trans. exact Hs1. apply cap_subset_union_both.
      * eapply cap_subset_trans. apply cap_subset_union_l. apply cap_subset_union_l.
      * apply cap_subset_union_r.
    + eapply cap_subset_trans. exact Hs2. apply cap_subset_union_both.
      * eapply cap_subset_trans. apply cap_subset_union_r. apply cap_subset_union_l.
      * apply cap_subset_union_r.
  - (* T2_If *)
    destruct (IHHtype1 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko1 [Hko1 Hs1]].
    destruct (IHHtype2 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko2 [Hko2 Hs2]].
    destruct (IHHtype3 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko3 [Hko3 Hs3]].
    eexists; split; [eapply T2_If; eassumption |].
    apply cap_subset_union_both.
    + eapply cap_subset_trans. exact Hs1. apply cap_subset_union_both.
      * eapply cap_subset_trans. apply cap_subset_union_l. apply cap_subset_union_l.
      * apply cap_subset_union_r.
    + apply cap_subset_union_both.
      * eapply cap_subset_trans. exact Hs2. apply cap_subset_union_both.
        -- eapply cap_subset_trans. apply cap_subset_union_l.
           eapply cap_subset_trans. apply cap_subset_union_r.
           apply cap_subset_union_l.
        -- apply cap_subset_union_r.
      * eapply cap_subset_trans. exact Hs3. apply cap_subset_union_both.
        -- eapply cap_subset_trans. apply cap_subset_union_r.
           eapply cap_subset_trans. apply cap_subset_union_r.
           apply cap_subset_union_l.
        -- apply cap_subset_union_r.
  - (* T2_Pair *)
    destruct (IHHtype1 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko1 [Hko1 Hs1]].
    destruct (IHHtype2 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko2 [Hko2 Hs2]].
    eexists; split; [eapply T2_Pair; eassumption |].
    apply cap_subset_union_both.
    + eapply cap_subset_trans. exact Hs1. apply cap_subset_union_both.
      * eapply cap_subset_trans. apply cap_subset_union_l. apply cap_subset_union_l.
      * apply cap_subset_union_r.
    + eapply cap_subset_trans. exact Hs2. apply cap_subset_union_both.
      * eapply cap_subset_trans. apply cap_subset_union_r. apply cap_subset_union_l.
      * apply cap_subset_union_r.
  - (* T2_Fst *)
    destruct (IHHtype Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko [Hko Hsub]].
    eexists; split; [eapply T2_Fst; eassumption | exact Hsub].
  - (* T2_Snd *)
    destruct (IHHtype Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko [Hko Hsub]].
    eexists; split; [eapply T2_Snd; eassumption | exact Hsub].
  - (* T2_Cons *)
    destruct (IHHtype1 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko1 [Hko1 Hs1]].
    destruct (IHHtype2 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko2 [Hko2 Hs2]].
    eexists; split; [eapply T2_Cons; eassumption |].
    apply cap_subset_union_both.
    + eapply cap_subset_trans. exact Hs1. apply cap_subset_union_both.
      * eapply cap_subset_trans. apply cap_subset_union_l. apply cap_subset_union_l.
      * apply cap_subset_union_r.
    + eapply cap_subset_trans. exact Hs2. apply cap_subset_union_both.
      * eapply cap_subset_trans. apply cap_subset_union_r. apply cap_subset_union_l.
      * apply cap_subset_union_r.
  - (* T2_Fix *)
    destruct (IHHtype (T :: Gpre) Gpost T_s0 (shift 1 0 s0) kap_s eq_refl
      (shift_preserves_typing2 _ _ _ _ _ Hs)) as [ko [Hko Hsub]].
    eexists; split; [eapply T2_Fix; exact Hko | exact Hsub].
  - (* T2_Ask: congruence, then re-account the action's own class *)
    destruct (IHHtype Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko [Hko Hsub]].
    eexists; split; [eapply T2_Ask; exact Hko |].
    apply cap_subset_union_both.
    + eapply cap_subset_trans. exact Hsub. apply cap_subset_union_both.
      * eapply cap_subset_trans. apply cap_subset_union_l. apply cap_subset_union_l.
      * apply cap_subset_union_r.
    + eapply cap_subset_trans. apply cap_subset_union_r. apply cap_subset_union_l.
  - (* T2_Sub *)
    destruct (IHHtype Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko [Hko Hsub]].
    eexists; split; [exact Hko |].
    eapply cap_subset_trans. exact Hsub.
    apply cap_subset_union_compat; [| apply cap_subset_refl]. exact H.
Qed.

Lemma subst_gen_top_sub2 :
  forall e T kap s T_s kap_s,
    has_type2 (T_s :: nil) e T kap ->
    has_type2 nil s T_s kap_s ->
    exists kap', has_type2 nil (subst_top s e) T kap' /\
      cap_subset kap' (cap_union kap kap_s).
Proof.
  intros. unfold subst_top.
  eapply (substitution_at_pos_gen_sub2 (T_s :: nil) e T kap H
    (@nil ty) nil T_s s kap_s eq_refl).
  simpl. exact H0.
Qed.

(* ================================================================== *)
(** ** Context preservation with a subset bound *)
(* ================================================================== *)

Lemma plug_pres_sub2 :
  forall E e e',
    (forall T kap, has_type2 nil e T kap ->
      exists kap', has_type2 nil e' T kap' /\ cap_subset kap' kap) ->
    forall T kap, has_type2 nil (plug2 E e) T kap ->
    exists kap', has_type2 nil (plug2 E e') T kap' /\ cap_subset kap' kap.
Proof.
  induction E; intros e0 e0' IH T0 kap0 Htype; simpl in *.
  - apply IH. exact Htype.
  - destruct (typing_app_inv_sub2 _ _ _ _ Htype) as [T1 [k1 [k2 [H1 [H2 [Hs1 Hs2]]]]]].
    destruct (IHE _ _ IH _ _ H1) as [k1' [H1' Hk1]].
    eexists. split. eapply T2_App; eassumption.
    apply cap_subset_union_both.
    + eapply cap_subset_trans; eauto.
    + auto.
  - destruct (typing_app_inv_sub2 _ _ _ _ Htype) as [T1 [k1 [k2 [H1 [H2 [Hs1 Hs2]]]]]].
    destruct (IHE _ _ IH _ _ H2) as [k2' [H2' Hk2]].
    eexists. split. eapply T2_App; eassumption.
    apply cap_subset_union_both.
    + auto.
    + eapply cap_subset_trans; eauto.
  - destruct (typing_let_inv_sub2 _ _ _ _ Htype) as [T1 [k1 [k2 [H1 [H2 [Hs1 Hs2]]]]]].
    destruct (IHE _ _ IH _ _ H1) as [k1' [H1' Hk1]].
    eexists. split. eapply T2_Let; eassumption.
    apply cap_subset_union_both.
    + eapply cap_subset_trans; eauto.
    + auto.
  - destruct (typing_if_inv_sub2 _ _ _ _ _ Htype)
      as [k1 [k2 [k3 [H1 [H2 [H3 [Hs1 [Hs2 Hs3]]]]]]]].
    destruct (IHE _ _ IH _ _ H1) as [k1' [H1' Hk1]].
    eexists. split. eapply T2_If; eassumption.
    apply cap_subset_union_both.
    + eapply cap_subset_trans; eauto.
    + apply cap_subset_union_both; auto.
  - destruct (typing_fst_inv_sub2 _ _ _ Htype) as [T2 [k0 [Hp Hs]]].
    destruct (IHE _ _ IH _ _ Hp) as [k0' [Hp' Hk]].
    eexists. split. eapply T2_Fst; eassumption. eapply cap_subset_trans; eauto.
  - destruct (typing_snd_inv_sub2 _ _ _ Htype) as [T1 [k0 [Hp Hs]]].
    destruct (IHE _ _ IH _ _ Hp) as [k0' [Hp' Hk]].
    eexists. split. eapply T2_Snd; eassumption. eapply cap_subset_trans; eauto.
  - destruct (typing_pair_inv_sub2 _ _ _ _ Htype)
      as [T1 [T2 [k1 [k2 [Heq [H1 [H2 [Hs1 Hs2]]]]]]]].
    subst. destruct (IHE _ _ IH _ _ H1) as [k1' [H1' Hk1]].
    eexists. split. eapply T2_Pair; eassumption.
    apply cap_subset_union_both.
    + eapply cap_subset_trans; eauto.
    + auto.
  - destruct (typing_pair_inv_sub2 _ _ _ _ Htype)
      as [T1 [T2 [k1 [k2 [Heq [H1 [H2 [Hs1 Hs2]]]]]]]].
    subst. destruct (IHE _ _ IH _ _ H2) as [k2' [H2' Hk2]].
    eexists. split. eapply T2_Pair; eassumption.
    apply cap_subset_union_both.
    + auto.
    + eapply cap_subset_trans; eauto.
  - destruct (typing_cons_inv_sub2 _ _ _ _ Htype)
      as [T1 [k1 [k2 [Heq [H1 [H2 [Hs1 Hs2]]]]]]].
    subst. destruct (IHE _ _ IH _ _ H1) as [k1' [H1' Hk1]].
    eexists. split. eapply T2_Cons; eassumption.
    apply cap_subset_union_both.
    + eapply cap_subset_trans; eauto.
    + auto.
  - destruct (typing_cons_inv_sub2 _ _ _ _ Htype)
      as [T1 [k1 [k2 [Heq [H1 [H2 [Hs1 Hs2]]]]]]].
    subst. destruct (IHE _ _ IH _ _ H2) as [k2' [H2' Hk2]].
    eexists. split. eapply T2_Cons; eassumption.
    apply cap_subset_union_both.
    + auto.
    + eapply cap_subset_trans; eauto.
  - (* EC2_AskParam: the v2 case. The parameter narrows; the
       action's own class was already accounted in kap. *)
    destruct (typing_ask_inv_sub2 _ _ _ _ _ _ Htype)
      as [HeqT [Hmem [Tp [kp [Hp Hskp]]]]]. subst.
    destruct (IHE _ _ IH _ _ Hp) as [kp' [Hp' Hkp']].
    eexists. split. eapply T2_Ask. exact Hp'.
    apply cap_subset_union_both.
    + eapply cap_subset_trans; eauto.
    + apply cap_singleton_subset. exact Hmem.
Qed.

(* ================================================================== *)
(** ** Preservation with a subset bound *)
(* ================================================================== *)

(** Stepping never grows a term's capability set: the v2
    cap-subset-tracking preservation variant. *)
Theorem preservation_subset2 :
  forall e T kap ps ledger tr c',
    has_type2 nil e T kap ->
    step2 (mk_config e ps ledger tr) c' ->
    exists kap', has_type2 nil (cfg_term c') T kap' /\ cap_subset kap' kap.
Proof.
  intros e T kap ps ledger tr c' Htype Hstep.
  remember (mk_config e ps ledger tr) as c.
  revert e ps ledger tr Heqc T kap Htype.
  induction Hstep; intros e0 ps0 ledger0 tr0 Heqc T0 kap0 Htype0;
    inversion Heqc; subst; clear Heqc; simpl.
  - (* S2_App *)
    destruct (typing_app_inv_sub2 _ _ _ _ Htype0)
      as [T1 [k1 [k2 [Ha [Hv [Hs1 Hs2]]]]]].
    destruct (typing_abs_type_sub2 _ _ _ _ Ha) as [kf [T2 [Heq [Hbody Hsf]]]].
    inversion Heq; subst.
    destruct (subst_gen_top_sub2 _ _ _ _ _ _ Hbody Hv) as [ko [Hko Hsub]].
    exists ko. split; auto.
    eapply cap_subset_trans. exact Hsub.
    apply cap_subset_union_both.
    + eapply cap_subset_trans. exact Hsf. exact Hs1.
    + exact Hs2.
  - (* S2_Let *)
    destruct (typing_let_inv_sub2 _ _ _ _ Htype0)
      as [T1 [k1 [k2 [H1 [H2 [Hs1 Hs2]]]]]].
    destruct (subst_gen_top_sub2 _ _ _ _ _ _ H2 H1) as [ko [Hko Hsub]].
    exists ko. split; auto.
    eapply cap_subset_trans. exact Hsub.
    apply cap_subset_union_both.
    + exact Hs2.
    + exact Hs1.
  - (* S2_IfTrue *)
    destruct (typing_if_inv_sub2 _ _ _ _ _ Htype0)
      as [k1 [k2 [k3 [_ [H2 [_ [_ [Hs2 _]]]]]]]].
    eauto.
  - (* S2_IfFalse *)
    destruct (typing_if_inv_sub2 _ _ _ _ _ Htype0)
      as [k1 [k2 [k3 [_ [_ [H3 [_ [_ Hs3]]]]]]]].
    eauto.
  - (* S2_Fix *)
    destruct (typing_fix_inv_sub2 _ _ _ _ Htype0) as [Heq [k0 [Hbody Hsk]]].
    subst.
    destruct (subst_gen_top_sub2 _ _ _ _ _ _ Hbody Htype0) as [ko [Hko Hsub]].
    exists ko. split; auto.
    eapply cap_subset_trans. exact Hsub.
    apply cap_subset_union_both; auto. apply cap_subset_refl.
  - (* S2_Fst *)
    destruct (typing_fst_inv_sub2 _ _ _ Htype0) as [T2 [k0 [Hp Hs]]].
    destruct (typing_pair_inv_sub2 _ _ _ _ Hp)
      as [T1 [T2' [k1 [k2 [Heq [H1 [H2 [Hs1 Hs2]]]]]]]].
    injection Heq as; subst. exists k1. split; auto.
    eapply cap_subset_trans; eauto.
  - (* S2_Snd *)
    destruct (typing_snd_inv_sub2 _ _ _ Htype0) as [T1 [k0 [Hp Hs]]].
    destruct (typing_pair_inv_sub2 _ _ _ _ Hp)
      as [T1' [T2 [k1 [k2 [Heq [H1 [H2 [Hs1 Hs2]]]]]]]].
    injection Heq as; subst. exists k2. split; auto.
    eapply cap_subset_trans; eauto.
  - (* S2_Allow *)
    subst. destruct (typing_ask_inv2 _ _ _ _ _ _ Htype0) as [Heq _]. subst.
    exists cap_empty. split. apply realize_typed_v2. apply cap_subset_empty.
  - (* S2_Deny *)
    destruct (typing_ask_inv2 _ _ _ _ _ _ Htype0) as [Heq _]. subst.
    exists cap_empty. split. apply T2_Denied. apply cap_subset_empty.
  - (* S2_Escalate *)
    destruct (typing_ask_inv2 _ _ _ _ _ _ Htype0) as [Heq _]. subst.
    exists cap_empty. split. apply T2_Suspended. apply cap_subset_empty.
  - (* S2_Ctx *)
    eapply plug_pres_sub2; try exact Htype0.
    intros T1 kap1 Ht1. eapply (IHHstep _ _ _ _ eq_refl _ _ Ht1); eauto.
Qed.

(* ================================================================== *)
(** ** The inner term of a plug is capability-bounded by the outer *)
(* ================================================================== *)

Lemma plug_typing_bounded2 :
  forall E e T kap,
    has_type2 nil (plug2 E e) T kap ->
    exists T' kap', has_type2 nil e T' kap' /\ cap_subset kap' kap.
Proof.
  induction E; intros e0 T0 kap0 Htype; simpl in *.
  - exists T0, kap0. auto using cap_subset_refl.
  - destruct (typing_app_inv_sub2 _ _ _ _ Htype)
      as [T1 [k1 [k2 [H1 [_ [Hs1 _]]]]]].
    destruct (IHE _ _ _ H1) as [T' [kap' [Ht Hs]]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
  - destruct (typing_app_inv_sub2 _ _ _ _ Htype)
      as [T1 [k1 [k2 [_ [H2 [_ Hs2]]]]]].
    destruct (IHE _ _ _ H2) as [T' [kap' [Ht Hs]]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
  - destruct (typing_let_inv_sub2 _ _ _ _ Htype)
      as [T1 [k1 [k2 [H1 [_ [Hs1 _]]]]]].
    destruct (IHE _ _ _ H1) as [T' [kap' [Ht Hs]]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
  - destruct (typing_if_inv_sub2 _ _ _ _ _ Htype)
      as [k1 [k2 [k3 [H1 [_ [_ [Hs1 _]]]]]]].
    destruct (IHE _ _ _ H1) as [T' [kap' [Ht Hs]]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
  - destruct (typing_fst_inv_sub2 _ _ _ Htype) as [T2 [k0 [Hp Hs]]].
    destruct (IHE _ _ _ Hp) as [T' [kap' [Ht Hs']]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
  - destruct (typing_snd_inv_sub2 _ _ _ Htype) as [T1 [k0 [Hp Hs]]].
    destruct (IHE _ _ _ Hp) as [T' [kap' [Ht Hs']]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
  - destruct (typing_pair_inv_sub2 _ _ _ _ Htype)
      as [T1 [T2 [k1 [k2 [_ [H1 [_ [Hs1 _]]]]]]]].
    destruct (IHE _ _ _ H1) as [T' [kap' [Ht Hs]]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
  - destruct (typing_pair_inv_sub2 _ _ _ _ Htype)
      as [T1 [T2 [k1 [k2 [_ [_ [H2 [_ Hs2]]]]]]]].
    destruct (IHE _ _ _ H2) as [T' [kap' [Ht Hs]]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
  - destruct (typing_cons_inv_sub2 _ _ _ _ Htype)
      as [T1 [k1 [k2 [_ [H1 [_ [Hs1 _]]]]]]].
    destruct (IHE _ _ _ H1) as [T' [kap' [Ht Hs]]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
  - destruct (typing_cons_inv_sub2 _ _ _ _ Htype)
      as [T1 [k1 [k2 [_ [_ [H2 [_ Hs2]]]]]]].
    destruct (IHE _ _ _ H2) as [T' [kap' [Ht Hs]]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
  - (* EC2_AskParam *)
    destruct (typing_ask_inv_sub2 _ _ _ _ _ _ Htype)
      as [_ [_ [Tp [kp [Hp Hskp]]]]].
    destruct (IHE _ _ _ Hp) as [T' [kap' [Ht Hs]]].
    exists T', kap'. split; auto. eapply cap_subset_trans; eauto.
Qed.

(* ================================================================== *)
(** ** Run-time capability confinement *)
(* ================================================================== *)

(** Single-step confinement: any NEW LGov k label added by a v2
    step — including one fired inside an action parameter — has k
    in the current term's typing capability set. *)
Lemma step_gov_cap2 :
  forall e T kap ps ledger tr c',
    has_type2 nil e T kap ->
    step2 (mk_config e ps ledger tr) c' ->
    forall k d r,
      In (LGov k d r) (cfg_trace c') ->
      ~ In (LGov k d r) tr ->
      cap_mem k kap = true.
Proof.
  intros e T kap ps ledger tr c' Htype Hstep.
  remember (mk_config e ps ledger tr) as c.
  revert e ps ledger tr Heqc T kap Htype.
  induction Hstep; intros e0 ps0 ledger0 tr0 Heqc T0 kap0 Htype0;
    inversion Heqc; subst; clear Heqc;
    intros k0 d0 r0 Hin Hnotin.
  (* Pure steps: only LSilent added, no LGov possible *)
  - apply in_app_iff in Hin; destruct Hin as [|[|[]]]; auto; try discriminate; contradiction.
  - apply in_app_iff in Hin; destruct Hin as [|[|[]]]; auto; try discriminate; contradiction.
  - apply in_app_iff in Hin; destruct Hin as [|[|[]]]; auto; try discriminate; contradiction.
  - apply in_app_iff in Hin; destruct Hin as [|[|[]]]; auto; try discriminate; contradiction.
  - apply in_app_iff in Hin; destruct Hin as [|[|[]]]; auto; try discriminate; contradiction.
  - apply in_app_iff in Hin; destruct Hin as [|[|[]]]; auto; try discriminate; contradiction.
  - apply in_app_iff in Hin; destruct Hin as [|[|[]]]; auto; try discriminate; contradiction.
  (* S2_Allow *)
  - apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + contradiction.
    + simpl in Hin. destruct Hin as [Hin | [Hin | Hin]].
      * injection Hin as; subst. eapply typing_ask_cap2; eauto.
      * discriminate.
      * contradiction.
  (* S2_Deny *)
  - apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + contradiction.
    + simpl in Hin. destruct Hin as [Hin | Hin].
      * injection Hin as; subst. eapply typing_ask_cap2; eauto.
      * contradiction.
  (* S2_Escalate *)
  - apply in_app_iff in Hin. destruct Hin as [Hin | Hin].
    + contradiction.
    + simpl in Hin. destruct Hin as [Hin | Hin].
      * injection Hin as; subst. eapply typing_ask_cap2; eauto.
      * contradiction.
  (* S2_Ctx *)
  - destruct (plug_typing_bounded2 E e T0 kap0 Htype0) as [T' [kap' [Ht' Hsub]]].
    apply Hsub. eapply (IHHstep _ _ _ _ eq_refl _ _ Ht'); eauto.
Qed.

(** THE THEOREM. Every governance label any v2 run adds to its
    trace is at a capability class contained in the initial term's
    typing capability set. The type is the run-time authority
    envelope — for straight-line actions, for actions whose
    parameters compute, and for actions nested inside other
    actions' parameters. *)
Theorem capability_confinement2 :
  forall e T kap ps ledger tr c',
    has_type2 nil e T kap ->
    multi_step2 (mk_config e ps ledger tr) c' ->
    forall k d r,
      In (LGov k d r) (cfg_trace c') ->
      ~ In (LGov k d r) tr ->
      cap_mem k kap = true.
Proof.
  intros e T kap ps ledger tr c' Htype Hmulti.
  remember (mk_config e ps ledger tr) as c.
  revert e ps ledger tr Heqc T kap Htype.
  induction Hmulti; intros e0 ps0 ledger0 tr0 Heqc T0 kap0 Htype0 k0 d0 r0 Hin Hnotin.
  - subst. contradiction.
  - subst.
    destruct (In_dec label_eq_dec (LGov k0 d0 r0) (cfg_trace c2)) as [Hin2 | Hnotin2].
    + eapply step_gov_cap2; eauto.
    + destruct c2 as [e2 ps2 l2 t2].
      destruct (preservation_subset2 _ _ _ _ _ _ _ Htype0 H) as [kap' [Htype' Hsub]].
      simpl in *.
      apply Hsub. eapply (IHHmulti _ _ _ _ eq_refl _ _ Htype'); eauto.
Qed.

(** The contrapositive reading: a capability class absent from the
    term's type never reaches governance at all — no new LGov k
    label of that class can appear in any run. Static absence IS
    dynamic absence. *)
Corollary undeclared_class_never_governed2 :
  forall e T kap ps ledger tr c' k,
    has_type2 nil e T kap ->
    cap_mem k kap = false ->
    multi_step2 (mk_config e ps ledger tr) c' ->
    forall d r,
      In (LGov k d r) (cfg_trace c') ->
      In (LGov k d r) tr.
Proof.
  intros e T kap ps ledger tr c' k Htype Hnot Hmulti d r Hin.
  destruct (In_dec label_eq_dec (LGov k d r) tr) as [Hold | Hnew].
  - exact Hold.
  - exfalso.
    assert (Hmem : cap_mem k kap = true)
      by (eapply capability_confinement2; eauto).
    congruence.
Qed.

(* ================================================================== *)
(** ** The showcase: nested actions are confined too *)
(* ================================================================== *)

(** The ask-in-ask term (MediationV2's nested_action_typed): an
    email action whose parameter is a network action. Its type
    carries {CapNetwork, CapEmail} — and every governance decision
    in EVERY run of it, from any policy set, is at one of exactly
    those two classes. The inner action's governance fires through
    the parameter context; confinement accounts for it like any
    other. v1 could not even type this term. *)
Corollary nested_action_confined :
  forall ps c',
    multi_step2
      (mk_config
         (task CapEmail "send" "ops@example.com"
               (task CapNetwork "http.get" "https://status" (tstr "")))
         ps nil nil) c' ->
    forall k d r,
      In (LGov k d r) (cfg_trace c') ->
      k = CapNetwork \/ k = CapEmail.
Proof.
  intros ps c' Hrun k d r Hin.
  assert (Htyped : has_type2 nil
            (task CapEmail "send" "ops@example.com"
                  (task CapNetwork "http.get" "https://status" (tstr "")))
            (TResponse CapEmail)
            (CapNetwork :: CapEmail :: nil)).
  { change (CapNetwork :: CapEmail :: nil)
      with (cap_union (cap_union cap_empty (cap_singleton CapNetwork))
                      (cap_singleton CapEmail)).
    eapply T2_Ask. eapply T2_Ask. apply T2_Str. }
  assert (Hmem : cap_mem k (CapNetwork :: CapEmail :: nil) = true).
  { eapply capability_confinement2.
    - exact Htyped.
    - exact Hrun.
    - exact Hin.
    - simpl. intro Habs. exact Habs. }
  simpl in Hmem.
  destruct (cap_class_eq_dec k CapNetwork) as [-> | Hn1]; [left; reflexivity |].
  destruct (cap_class_eq_dec k CapEmail) as [-> | Hn2]; [right; reflexivity |].
  exfalso.
  unfold cap_mem in Hmem. simpl in Hmem.
  destruct (cap_class_eq_dec k CapNetwork); [contradiction |].
  destruct (cap_class_eq_dec k CapEmail); [contradiction |].
  simpl in Hmem. discriminate.
Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                            | What It Says                                          |
    |-----------------------------------|-------------------------------------------------------|
    | typing_*_inv_sub2                 | Subterm capabilities are subsets of the whole         |
    | typing_ask_inv_sub2               | Parameter caps bounded; action's own class a member   |
    | substitution_at_pos_gen_sub2      | Substitution respects the capability bound            |
    | plug_pres_sub2                    | Context steps respect the bound (AskParam included)   |
    | preservation_subset2              | Stepping never GROWS the capability set               |
    | plug_typing_bounded2              | Inner term of a plug is capability-bounded            |
    | step_gov_cap2                     | A new LGov k label needs k in the current type        |
    | capability_confinement2           | THE theorem: the type is the run-time authority       |
    | undeclared_class_never_governed2  | Absent from the type => never reaches governance      |
    | nested_action_confined            | Ask-in-ask runs confined to {CapNetwork, CapEmail}    |

    With progress2/preservation2 (type safety), mediation2 and
    governance_soundness2 (mediation), conservativity and the
    paired expressiveness witnesses (SemanticsV2), this completes
    the v2 metatheory port. Next: MT_core's MSActionRef targets v2
    (MTCoreV2.v) and theorem B extends to data-flowing pipelines. *)
