(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * PreservationV2: Type Safety, Second Half

    Preservation for lambda^intent v2: stepping preserves the type
    (at a possibly different capability set). With [progress2]
    (MetatheoryV2.v) this completes v2 type safety.

    The port from v1 follows the standard de Bruijn template
    (weakening, generalized substitution, context preservation).
    The v2 differences are exactly where they should be:

    - the T2_Ask cases of weakening and substitution are ordinary
      CONGRUENCE cases (the parameter is a typed subterm), where
      v1 needed special value-preservation arguments;
    - [typing_ask_inv2] returns the parameter's TYPING, not merely
      its value-ness;
    - [plug_pres2] gains the parameter-context case: a step inside
      an action's parameter preserves the action's response type.

    Reference: intent-calculus-extension:5 (RULED: version v2). *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool
  Arith.Arith
  Lia.

From MashinGov.lambda_intent Require Import Syntax Typing Semantics Metatheory.
From MashinGov.lambda_intent_v2 Require Import TypingV2 SemanticsV2.

Import ListNotations.
Open Scope list_scope.

(* ================================================================== *)
(** ** Typing inversion for has_type2 *)
(* ================================================================== *)

Lemma typing_abs_type2 : forall T1 body T kap,
  has_type2 nil (tabs T1 body) T kap ->
  exists kf T2, T = TArrow T1 T2 /\ has_type2 (T1 :: nil) body T2 kf.
Proof.
  intros. remember (@nil ty) as G. remember (tabs T1 body) as e.
  induction H; subst; try discriminate.
  - injection Heqe as Ha Hb. subst. exists kap, T2. auto.
  - destruct (IHhas_type2 eq_refl eq_refl) as [kf2 [T2' [Heq Hb]]].
    exists kf2, T2'. auto.
Qed.

Lemma typing_pair_inv2 : forall v1 v2 T kap,
  has_type2 nil (tpair v1 v2) T kap ->
  exists T1 T2 k1 k2,
    T = TProd T1 T2 /\ has_type2 nil v1 T1 k1 /\ has_type2 nil v2 T2 k2.
Proof.
  intros. remember (@nil ty) as G. remember (tpair v1 v2) as e.
  induction H; subst; try discriminate.
  - injection Heqe as Ha Hb. subst. exists T1, T2, kap1, kap2. auto.
  - destruct (IHhas_type2 eq_refl eq_refl) as [T1 [T2 [k1 [k2 H']]]].
    exists T1, T2, k1, k2. auto.
Qed.

Lemma typing_cons_inv2 : forall v1 v2 T kap,
  has_type2 nil (tcons v1 v2) T kap ->
  exists T1 k1 k2,
    T = TList T1 /\ has_type2 nil v1 T1 k1 /\ has_type2 nil v2 (TList T1) k2.
Proof.
  intros. remember (@nil ty) as G. remember (tcons v1 v2) as e.
  induction H; subst; try discriminate.
  - injection Heqe as Ha Hb. subst. exists T, kap1, kap2. auto.
  - destruct (IHhas_type2 eq_refl eq_refl) as [T1 [k1 [k2 H']]].
    exists T1, k1, k2. auto.
Qed.

Lemma typing_app_inv2 : forall e1 e2 T kap,
  has_type2 nil (tapp e1 e2) T kap ->
  exists T1 k1 k2,
    has_type2 nil e1 (TArrow T1 T) k1 /\ has_type2 nil e2 T1 k2.
Proof.
  intros. remember (@nil ty) as G. remember (tapp e1 e2) as e.
  induction H; subst; try discriminate.
  - injection Heqe as. subst. eauto 6.
  - auto.
Qed.

Lemma typing_let_inv2 : forall e1 e2 T kap,
  has_type2 nil (tlet e1 e2) T kap ->
  exists T1 k1 k2,
    has_type2 nil e1 T1 k1 /\ has_type2 (T1 :: nil) e2 T k2.
Proof.
  intros. remember (@nil ty) as G. remember (tlet e1 e2) as e.
  induction H; subst; try discriminate.
  - injection Heqe as. subst. eauto 6.
  - auto.
Qed.

Lemma typing_if_inv2 : forall e1 e2 e3 T kap,
  has_type2 nil (tif e1 e2 e3) T kap ->
  exists k1 k2 k3,
    has_type2 nil e1 TBool k1 /\ has_type2 nil e2 T k2 /\
    has_type2 nil e3 T k3.
Proof.
  intros. remember (@nil ty) as G. remember (tif e1 e2 e3) as e.
  induction H; subst; try discriminate.
  - injection Heqe as. subst. eauto 8.
  - auto.
Qed.

Lemma typing_fix_inv2 : forall T0 body T kap,
  has_type2 nil (tfix T0 body) T kap ->
  T = T0 /\ exists k0, has_type2 (T0 :: nil) body T0 k0.
Proof.
  intros. remember (@nil ty) as G. remember (tfix T0 body) as e.
  induction H; subst; try discriminate.
  - injection Heqe as. subst. split; eauto.
  - auto.
Qed.

Lemma typing_fst_inv2 : forall e0 T kap,
  has_type2 nil (tfst e0) T kap ->
  exists T2 k0, has_type2 nil e0 (TProd T T2) k0.
Proof.
  intros. remember (@nil ty) as G. remember (tfst e0) as e.
  induction H; subst; try discriminate.
  - injection Heqe as. subst. eauto.
  - auto.
Qed.

Lemma typing_snd_inv2 : forall e0 T kap,
  has_type2 nil (tsnd e0) T kap ->
  exists T1 k0, has_type2 nil e0 (TProd T1 T) k0.
Proof.
  intros. remember (@nil ty) as G. remember (tsnd e0) as e.
  induction H; subst; try discriminate.
  - injection Heqe as. subst. eauto.
  - auto.
Qed.

(** The v2 shape: the parameter's TYPING comes back, not merely its
    value-ness. *)
Lemma typing_ask_inv2 : forall k a tgt p T kap,
  has_type2 nil (task k a tgt p) T kap ->
  T = TResponse k /\ exists Tp kp, has_type2 nil p Tp kp.
Proof.
  intros. remember (@nil ty) as G. remember (task k a tgt p) as e.
  induction H; subst; try discriminate.
  - injection Heqe as. subst. split; eauto.
  - auto.
Qed.

(* ================================================================== *)
(** ** Weakening *)
(* ================================================================== *)

Lemma shift_preserves_typing_gen2 :
  forall Gamma e T kap,
    has_type2 Gamma e T kap ->
    forall (Gamma1 Gamma2 : context) (U : ty),
    Gamma = Gamma1 ++ Gamma2 ->
    has_type2 (Gamma1 ++ (U :: Gamma2))
              (shift 1 (List.length Gamma1) e) T kap.
Proof.
  intros Gamma e T kap Htype.
  induction Htype; intros Gamma1 Gamma2 U HG; subst; simpl.
  - constructor. - constructor. - constructor.
  - unfold ctx_lookup in *.
    destruct (Nat.leb (List.length Gamma1) x) eqn:Eleb.
    + apply T2_Var. unfold ctx_lookup.
      apply Nat.leb_le in Eleb.
      rewrite nth_error_app2 in H by lia.
      rewrite nth_error_app2 by (simpl; lia).
      replace (x + 1 - List.length Gamma1)
        with (S (x - List.length Gamma1)) by lia.
      simpl. exact H.
    + apply T2_Var. unfold ctx_lookup.
      apply PeanoNat.Nat.leb_nle in Eleb.
      rewrite nth_error_app1 in H by lia.
      rewrite nth_error_app1 by (simpl; lia). exact H.
  - constructor. - constructor. - constructor.
  - apply T2_Abs. simpl.
    apply (IHHtype (T1 :: Gamma1) Gamma2 U). simpl. reflexivity.
  - eapply T2_App;
    [apply (IHHtype1 Gamma1 Gamma2 U); auto |
     apply (IHHtype2 Gamma1 Gamma2 U); auto].
  - eapply T2_Let;
    [apply (IHHtype1 Gamma1 Gamma2 U); auto |
     simpl; apply (IHHtype2 (T1 :: Gamma1) Gamma2 U); simpl; reflexivity].
  - eapply T2_If;
    [apply (IHHtype1 Gamma1 Gamma2 U); auto |
     apply (IHHtype2 Gamma1 Gamma2 U); auto |
     apply (IHHtype3 Gamma1 Gamma2 U); auto].
  - eapply T2_Pair;
    [apply (IHHtype1 Gamma1 Gamma2 U); auto |
     apply (IHHtype2 Gamma1 Gamma2 U); auto].
  - eapply T2_Fst. apply (IHHtype Gamma1 Gamma2 U); auto.
  - eapply T2_Snd. apply (IHHtype Gamma1 Gamma2 U); auto.
  - eapply T2_Cons;
    [apply (IHHtype1 Gamma1 Gamma2 U); auto |
     apply (IHHtype2 Gamma1 Gamma2 U); auto].
  - apply T2_Fix. simpl.
    apply (IHHtype (T :: Gamma1) Gamma2 U). simpl. reflexivity.
  - (* T2_Ask: an ordinary congruence case in v2 *)
    eapply T2_Ask. apply (IHHtype Gamma1 Gamma2 U); auto.
  - eapply T2_Sub;
    [apply (IHHtype Gamma1 Gamma2 U); auto | exact H].
Qed.

Lemma shift_preserves_typing2 :
  forall Gamma e T kap U,
    has_type2 Gamma e T kap ->
    has_type2 (U :: Gamma) (shift 1 0 e) T kap.
Proof.
  intros.
  change (has_type2 (nil ++ (U :: Gamma))
    (shift 1 (List.length (@nil ty)) e) T kap).
  apply (shift_preserves_typing_gen2 Gamma e T kap H nil Gamma U).
  reflexivity.
Qed.

(* ================================================================== *)
(** ** Generalized substitution *)
(* ================================================================== *)

Lemma substitution_at_pos_gen2 :
  forall Gamma e T kap,
    has_type2 Gamma e T kap ->
    forall (Gpre Gpost : list ty) T_s s kap_s,
      Gamma = Gpre ++ (T_s :: Gpost) ->
      has_type2 (Gpre ++ Gpost) s T_s kap_s ->
      exists kap_out,
        has_type2 (Gpre ++ Gpost) (subst (List.length Gpre) s e) T kap_out.
Proof.
  intros Gamma e T kap Htype.
  induction Htype; intros Gpre Gpost T_s0 s0 kap_s HG Hs; subst; simpl.
  - eauto using T2_Int. - eauto using T2_Bool. - eauto using T2_Str.
  - unfold ctx_lookup in H.
    destruct (Nat.eqb x (List.length Gpre)) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst.
      rewrite nth_error_app2 in H by lia.
      replace (List.length Gpre - List.length Gpre) with 0 in H by lia.
      simpl in H. injection H as. subst. eauto.
    + destruct (Nat.ltb (List.length Gpre) x) eqn:Hlt.
      * apply Nat.ltb_lt in Hlt. eexists. apply T2_Var. unfold ctx_lookup.
        rewrite nth_error_app2 in H by lia.
        replace (x - List.length Gpre)
          with (S (x - List.length Gpre - 1)) in H by lia.
        simpl in H. rewrite nth_error_app2 by lia.
        replace (pred x - List.length Gpre)
          with (x - List.length Gpre - 1) by lia.
        exact H.
      * apply Nat.ltb_nlt in Hlt. apply Nat.eqb_neq in Heq.
        assert (x < List.length Gpre) by lia.
        eexists. apply T2_Var. unfold ctx_lookup.
        rewrite nth_error_app1 in H by lia.
        rewrite nth_error_app1 by lia. exact H.
  - eauto using T2_Denied. - eauto using T2_Suspended. - eauto using T2_Nil.
  - (* T2_Abs *)
    destruct (IHHtype (T1 :: Gpre) Gpost T_s0 (shift 1 0 s0) kap_s eq_refl
      (shift_preserves_typing2 _ _ _ _ _ Hs)) as [ko Hko].
    eexists. eapply T2_Abs. exact Hko.
  - destruct (IHHtype1 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko1 Hko1].
    destruct (IHHtype2 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko2 Hko2].
    eexists. eapply T2_App; eassumption.
  - (* T2_Let *)
    destruct (IHHtype1 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko1 Hko1].
    destruct (IHHtype2 (T1 :: Gpre) Gpost T_s0 (shift 1 0 s0) kap_s eq_refl
      (shift_preserves_typing2 _ _ _ _ _ Hs)) as [ko2 Hko2].
    eexists. eapply T2_Let. exact Hko1. exact Hko2.
  - destruct (IHHtype1 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko1 Hko1].
    destruct (IHHtype2 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko2 Hko2].
    destruct (IHHtype3 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko3 Hko3].
    eexists. eapply T2_If; eassumption.
  - destruct (IHHtype1 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko1 Hko1].
    destruct (IHHtype2 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko2 Hko2].
    eexists. eapply T2_Pair; eassumption.
  - destruct (IHHtype Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko Hko].
    eexists. eapply T2_Fst; eassumption.
  - destruct (IHHtype Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko Hko].
    eexists. eapply T2_Snd; eassumption.
  - destruct (IHHtype1 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko1 Hko1].
    destruct (IHHtype2 Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko2 Hko2].
    eexists. eapply T2_Cons; eassumption.
  - (* T2_Fix *)
    destruct (IHHtype (T :: Gpre) Gpost T_s0 (shift 1 0 s0) kap_s eq_refl
      (shift_preserves_typing2 _ _ _ _ _ Hs)) as [ko Hko].
    eexists. eapply T2_Fix. exact Hko.
  - (* T2_Ask: congruence again *)
    destruct (IHHtype Gpre Gpost T_s0 s0 kap_s eq_refl Hs) as [ko Hko].
    eexists. eapply T2_Ask. exact Hko.
  - destruct (IHHtype Gpre Gpost T_s0 s0 kap_s) as [ko Hko]; auto.
    eauto using T2_Sub.
Qed.

Lemma subst_gen_top2 :
  forall e T kap s T_s kap_s,
    has_type2 (T_s :: nil) e T kap ->
    has_type2 nil s T_s kap_s ->
    exists kap', has_type2 nil (subst_top s e) T kap'.
Proof.
  intros e T kap s T_s kap_s Htype Hs. unfold subst_top.
  eapply (substitution_at_pos_gen2 (T_s :: nil) e T kap Htype
    (@nil ty) nil T_s s kap_s eq_refl).
  simpl. exact Hs.
Qed.

(* ================================================================== *)
(** ** Context preservation *)
(* ================================================================== *)

Lemma plug_pres2 :
  forall E e e',
    (forall T kap, has_type2 nil e T kap ->
       exists kap', has_type2 nil e' T kap') ->
    forall T kap, has_type2 nil (plug2 E e) T kap ->
    exists kap', has_type2 nil (plug2 E e') T kap'.
Proof.
  induction E; intros e0 e0' IH T0 kap0 Htype; simpl in *.
  - apply IH with (kap := kap0). exact Htype.
  - destruct (typing_app_inv2 _ _ _ _ Htype) as [T1 [k1 [k2 [H1 H2]]]].
    destruct (IHE _ _ IH _ _ H1) as [k1' H1']. eauto 6 using T2_App.
  - destruct (typing_app_inv2 _ _ _ _ Htype) as [T1 [k1 [k2 [H1 H2]]]].
    destruct (IHE _ _ IH _ _ H2) as [k2' H2']. eauto 6 using T2_App.
  - destruct (typing_let_inv2 _ _ _ _ Htype) as [T1 [k1 [k2 [H1 H2]]]].
    destruct (IHE _ _ IH _ _ H1) as [k1' H1']. eauto 6 using T2_Let.
  - destruct (typing_if_inv2 _ _ _ _ _ Htype)
      as [k1 [k2 [k3 [H1 [H2 H3]]]]].
    destruct (IHE _ _ IH _ _ H1) as [k1' H1']. eauto 8 using T2_If.
  - destruct (typing_fst_inv2 _ _ _ Htype) as [T2 [k0 Hp]].
    destruct (IHE _ _ IH _ _ Hp) as [k0' Hp']. eauto using T2_Fst.
  - destruct (typing_snd_inv2 _ _ _ Htype) as [T1 [k0 Hp]].
    destruct (IHE _ _ IH _ _ Hp) as [k0' Hp']. eauto using T2_Snd.
  - destruct (typing_pair_inv2 _ _ _ _ Htype)
      as [T1 [T2 [k1 [k2 [Heq [H1 H2]]]]]]. subst.
    destruct (IHE _ _ IH _ _ H1) as [k1' H1']. eauto 6 using T2_Pair.
  - destruct (typing_pair_inv2 _ _ _ _ Htype)
      as [T1 [T2 [k1 [k2 [Heq [H1 H2]]]]]]. subst.
    destruct (IHE _ _ IH _ _ H2) as [k2' H2']. eauto 6 using T2_Pair.
  - destruct (typing_cons_inv2 _ _ _ _ Htype)
      as [T1 [k1 [k2 [Heq [H1 H2]]]]]. subst.
    destruct (IHE _ _ IH _ _ H1) as [k1' H1']. eauto 6 using T2_Cons.
  - destruct (typing_cons_inv2 _ _ _ _ Htype)
      as [T1 [k1 [k2 [Heq [H1 H2]]]]]. subst.
    destruct (IHE _ _ IH _ _ H2) as [k2' H2']. eauto 6 using T2_Cons.
  - (* EC2_AskParam: THE v2 CASE — a step inside the parameter
       preserves the action's response type *)
    destruct (typing_ask_inv2 _ _ _ _ _ _ Htype)
      as [HeqT [Tp [kp Hp]]]. subst.
    destruct (IHE _ _ IH _ _ Hp) as [kp' Hp'].
    eexists. eapply T2_Ask. exact Hp'.
Qed.

(* ================================================================== *)
(** ** The oracle bridge *)
(* ================================================================== *)

(** The realize oracle is typed by v1's axiom. Canonical forms at
    [TResponse] carry it into v2: a VALUE typed at a response type
    (in v1) is [tdenied] or [tsuspended], and both are v2-typed at
    any response type. No new axiom. *)

Lemma v1_value_response_shape :
  forall v k kap,
    value v ->
    has_type nil v (TResponse k) kap ->
    v = tdenied \/ v = tsuspended.
Proof.
  intros v k kap Hval Htype.
  remember (@nil ty) as G eqn:HG.
  remember (TResponse k) as T eqn:HT.
  revert k HT.
  induction Htype; intros k0 HT; subst; try discriminate;
    try (inversion Hval; fail).
  - (* T_Denied *) left; reflexivity.
  - (* T_Suspended *) right; reflexivity.
  - (* T_Sub *) eauto.
Qed.

Lemma realize_typed_v2 :
  forall i k,
    has_type2 nil (realize i) (TResponse k) cap_empty.
Proof.
  intros i k.
  destruct (v1_value_response_shape (realize i) (intent_class i) cap_empty
              (realize_is_value i) (realize_well_typed i)) as [Hr | Hr];
    rewrite Hr.
  - apply T2_Denied.
  - apply T2_Suspended.
Qed.

(* ================================================================== *)
(** ** Preservation *)
(* ================================================================== *)

Theorem preservation2 :
  forall e T kap ps ledger tr c',
    has_type2 nil e T kap ->
    step2 (mk_config e ps ledger tr) c' ->
    exists kap', has_type2 nil (cfg_term c') T kap'.
Proof.
  intros e T kap ps ledger tr c' Htype Hstep.
  remember (mk_config e ps ledger tr) as c.
  revert e ps ledger tr Heqc T kap Htype.
  induction Hstep; intros e0 ps0 ledger0 tr0 Heqc T0 kap0 Htype0;
    inversion Heqc; subst; clear Heqc; simpl.
  - (* S2_App *)
    destruct (typing_app_inv2 _ _ _ _ Htype0) as [T1 [k1 [k2 [Ha Hv]]]].
    destruct (typing_abs_type2 _ _ _ _ Ha) as [kf [T2 [Heq Hbody]]].
    inversion Heq; subst. eapply subst_gen_top2; eauto.
  - (* S2_Let *)
    destruct (typing_let_inv2 _ _ _ _ Htype0) as [T1 [k1 [k2 [H1 H2]]]].
    eapply subst_gen_top2; eauto.
  - (* S2_IfTrue *)
    destruct (typing_if_inv2 _ _ _ _ _ Htype0)
      as [k1 [k2 [k3 [_ [H2 _]]]]].
    eauto.
  - (* S2_IfFalse *)
    destruct (typing_if_inv2 _ _ _ _ _ Htype0)
      as [k1 [k2 [k3 [_ [_ H3]]]]].
    eauto.
  - (* S2_Fix *)
    destruct (typing_fix_inv2 _ _ _ _ Htype0) as [Heq [k0 Hbody]]. subst.
    eapply subst_gen_top2. exact Hbody. exact Htype0.
  - (* S2_Fst *)
    destruct (typing_fst_inv2 _ _ _ Htype0) as [T2 [k0 Hp]].
    destruct (typing_pair_inv2 _ _ _ _ Hp)
      as [T1 [T2' [k1 [k2 [Heq [H1' H2']]]]]].
    inversion Heq; subst. eauto.
  - (* S2_Snd *)
    destruct (typing_snd_inv2 _ _ _ Htype0) as [T1 [k0 Hp]].
    destruct (typing_pair_inv2 _ _ _ _ Hp)
      as [T1' [T2 [k1 [k2 [Heq [H1' H2']]]]]].
    inversion Heq; subst. eauto.
  - (* S2_Allow *)
    subst. destruct (typing_ask_inv2 _ _ _ _ _ _ Htype0) as [Heq _]. subst.
    exists cap_empty. apply realize_typed_v2.
  - (* S2_Deny *)
    destruct (typing_ask_inv2 _ _ _ _ _ _ Htype0) as [Heq _]. subst.
    exists cap_empty. apply T2_Denied.
  - (* S2_Escalate *)
    destruct (typing_ask_inv2 _ _ _ _ _ _ Htype0) as [Heq _]. subst.
    exists cap_empty. apply T2_Suspended.
  - (* S2_Ctx *)
    eapply plug_pres2; try exact Htype0.
    intros T1 kap1 Ht1.
    eapply (IHHstep _ _ _ _ eq_refl). exact Ht1.
Qed.
