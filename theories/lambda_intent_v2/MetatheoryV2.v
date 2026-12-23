(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MetatheoryV2: Progress for lambda^intent v2

    The first half of v2 type safety. Canonical forms for
    [has_type2], and [progress2]: a closed well-typed v2 term is a
    value or can step.

    The case that IS the extension: an action whose parameter is
    typed. The induction gives the dichotomy directly — either the
    parameter is a VALUE, and the governed rules fire (governance
    is total), or the parameter STEPS, through the new parameter
    context. In v1 this case was closed by fiat (the typing rule
    demanded a value); in v2 it is closed by the semantics doing
    the right thing. A well-typed action is never stuck: it either
    computes its intent or crosses the boundary.

    Preservation2 (the substitution half) is the remaining
    metatheory slice; tracked in the extension program doc.

    Reference: intent-calculus-extension:5 (RULED: version v2). *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool.

From MashinGov.lambda_intent Require Import Syntax Typing Semantics.
From MashinGov.lambda_intent_v2 Require Import TypingV2 SemanticsV2.

Import ListNotations.
Open Scope list_scope.

(* ================================================================== *)
(** ** Canonical forms for has_type2 *)
(* ================================================================== *)

Lemma value_typed_bool_shape2 :
  forall v kap,
    value v ->
    has_type2 nil v TBool kap ->
    v = tbool true \/ v = tbool false.
Proof.
  intros v kap Hval Htype.
  remember (@nil ty) as G eqn:HG.
  remember TBool as T eqn:HT.
  induction Htype; subst; try discriminate;
    try (inversion Hval; fail).
  - (* T2_Bool *) destruct b; auto.
  - (* T2_Sub *) auto.
Qed.

Lemma value_typed_arrow_shape2 :
  forall v T1 T2 kap,
    value v ->
    has_type2 nil v (TArrow T1 T2) kap ->
    exists body, v = tabs T1 body.
Proof.
  intros v T1 T2 kap Hval Htype.
  remember (@nil ty) as G eqn:HG.
  remember (TArrow T1 T2) as T eqn:HT.
  revert T1 T2 HT.
  induction Htype; intros T1' T2' HT; subst; try discriminate;
    try (inversion Hval; fail).
  - (* T2_Abs *) inversion HT; subst. eexists. reflexivity.
  - (* T2_Sub *) eauto.
Qed.

Lemma value_typed_prod_shape2 :
  forall v T1 T2 kap,
    value v ->
    has_type2 nil v (TProd T1 T2) kap ->
    exists v1 v2, v = tpair v1 v2 /\ value v1 /\ value v2.
Proof.
  intros v T1 T2 kap Hval Htype.
  remember (@nil ty) as G eqn:HG.
  remember (TProd T1 T2) as T eqn:HT.
  revert T1 T2 HT.
  induction Htype; intros T1' T2' HT; subst; try discriminate;
    try (inversion Hval; fail).
  - (* T2_Pair *)
    inversion Hval; subst.
    eexists. eexists. repeat split; assumption.
  - (* T2_Sub *) eauto.
Qed.

(* ================================================================== *)
(** ** Progress *)
(* ================================================================== *)

Theorem progress2 :
  forall e T kap,
    has_type2 nil e T kap ->
    value e \/
    (forall ps ledger tr,
      exists c', step2 (mk_config e ps ledger tr) c').
Proof.
  intros e T kap Htype.
  remember (@nil ty) as Gamma.
  induction Htype; subst.
  - left. constructor.
  - left. constructor.
  - left. constructor.
  - destruct x; simpl in H; discriminate.
  - left. constructor.
  - left. constructor.
  - left. constructor.
  - left. constructor.
  - (* T2_App *)
    right. intros ps ledger tr.
    destruct IHHtype1 as [Hv1 | Hs1]; auto.
    + destruct IHHtype2 as [Hv2 | Hs2]; auto.
      * destruct (value_typed_arrow_shape2 _ _ _ _ Hv1 Htype1)
          as [bdy Heq].
        subst. eexists. apply S2_App. exact Hv2.
      * destruct (Hs2 ps ledger tr) as [[e' ps' l' t'] Hstep].
        eexists. eapply S2_Ctx with (E := EC2_AppR e1 EC2_Hole).
        discriminate. exact Hstep.
    + destruct (Hs1 ps ledger tr) as [[e' ps' l' t'] Hstep].
      eexists. eapply S2_Ctx with (E := EC2_AppL EC2_Hole e2).
      discriminate. exact Hstep.
  - (* T2_Let *)
    right. intros ps ledger tr.
    destruct IHHtype1 as [Hv1 | Hs1]; auto.
    + eexists. apply S2_Let. exact Hv1.
    + destruct (Hs1 ps ledger tr) as [[e' ps' l' t'] Hstep].
      eexists. eapply S2_Ctx with (E := EC2_LetBind EC2_Hole e2).
      discriminate. exact Hstep.
  - (* T2_If *)
    right. intros ps ledger tr.
    destruct IHHtype1 as [Hv1 | Hs1]; auto.
    + destruct (value_typed_bool_shape2 _ _ Hv1 Htype1)
        as [Heq | Heq]; subst.
      * eexists. apply S2_IfTrue.
      * eexists. apply S2_IfFalse.
    + destruct (Hs1 ps ledger tr) as [[e' ps' l' t'] Hstep].
      eexists. eapply S2_Ctx with (E := EC2_IfCond EC2_Hole e2 e3).
      discriminate. exact Hstep.
  - (* T2_Pair *)
    destruct IHHtype1 as [Hv1 | Hs1]; auto.
    + destruct IHHtype2 as [Hv2 | Hs2]; auto.
      * left. constructor; assumption.
      * right. intros ps ledger tr.
        destruct (Hs2 ps ledger tr) as [[e' ps' l' t'] Hstep].
        eexists. eapply S2_Ctx with (E := EC2_PairR e1 EC2_Hole).
        discriminate. exact Hstep.
    + right. intros ps ledger tr.
      destruct (Hs1 ps ledger tr) as [[e' ps' l' t'] Hstep].
      eexists. eapply S2_Ctx with (E := EC2_PairL EC2_Hole e2).
      discriminate. exact Hstep.
  - (* T2_Fst *)
    right. intros ps ledger tr.
    destruct IHHtype as [Hv | Hs]; auto.
    + destruct (value_typed_prod_shape2 _ _ _ _ Hv Htype)
        as [v1 [v2 [Heq [Hv1 Hv2]]]]. subst.
      eexists. apply S2_Fst; assumption.
    + destruct (Hs ps ledger tr) as [[e' ps' l' t'] Hstep].
      eexists. eapply S2_Ctx with (E := EC2_Fst EC2_Hole).
      discriminate. exact Hstep.
  - (* T2_Snd *)
    right. intros ps ledger tr.
    destruct IHHtype as [Hv | Hs]; auto.
    + destruct (value_typed_prod_shape2 _ _ _ _ Hv Htype)
        as [v1 [v2 [Heq [Hv1 Hv2]]]]. subst.
      eexists. apply S2_Snd; assumption.
    + destruct (Hs ps ledger tr) as [[e' ps' l' t'] Hstep].
      eexists. eapply S2_Ctx with (E := EC2_Snd EC2_Hole).
      discriminate. exact Hstep.
  - (* T2_Cons *)
    destruct IHHtype1 as [Hv1 | Hs1]; auto.
    + destruct IHHtype2 as [Hv2 | Hs2]; auto.
      * left. constructor; assumption.
      * right. intros ps ledger tr.
        destruct (Hs2 ps ledger tr) as [[e' ps' l' t'] Hstep].
        eexists. eapply S2_Ctx with (E := EC2_ConsR e1 EC2_Hole).
        discriminate. exact Hstep.
    + right. intros ps ledger tr.
      destruct (Hs1 ps ledger tr) as [[e' ps' l' t'] Hstep].
      eexists. eapply S2_Ctx with (E := EC2_ConsL EC2_Hole e2).
      discriminate. exact Hstep.
  - (* T2_Fix *) right. intros ps ledger tr. eexists. apply S2_Fix.
  - (* T2_Ask: THE v2 CASE — the parameter is typed, and the
       induction decides: finished, so governance fires; or not,
       so the parameter steps through the new context. *)
    right. intros ps ledger tr.
    destruct IHHtype as [Hvp | Hsp]; auto.
    + (* finished parameter: the boundary decides *)
      destruct (gov_interpret_total ps
        (mk_intent k a tgt p) (ledger_hash ledger)) as [d [r Hgov]].
      destruct d.
      * eexists. eapply S2_Allow; eauto.
      * eexists. eapply S2_Deny; eauto.
      * eexists. eapply S2_Escalate; eauto.
    + (* computing parameter: it steps in the parameter position *)
      destruct (Hsp ps ledger tr) as [[e' ps' l' t'] Hstep].
      eexists.
      eapply S2_Ctx with (E := EC2_AskParam k a tgt EC2_Hole).
      discriminate. exact Hstep.
  - (* T2_Sub *) apply IHHtype. reflexivity.
Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                     | What It Says                                      |
    |----------------------------|---------------------------------------------------|
    | value_typed_*_shape2       | Canonical forms for has_type2 (bool/arrow/prod)   |
    | progress2                  | Closed well-typed v2 terms are values or step;    |
    |                            | a well-typed action is NEVER stuck — it computes  |
    |                            | its intent or crosses the boundary                |

    Remaining metatheory: preservation2 (substitution typing for
    has_type2 — the shift/subst lemma port), then run-time
    confinement2, then MT_core MSActionRef targets v2. *)
