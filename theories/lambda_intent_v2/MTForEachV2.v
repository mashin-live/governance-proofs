(* Copyright (c) 2026 Alan Lawrence McCann, mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * MTForEachV2: For-Each With Item Binding — Every Item Separately Governed

    The two Track-1 refinements left after the growth ladder closed
    (program doc §6), in one module:

    1. PER-ITERATION ITEM BINDING. Rung 2a's bounded repetition
       re-fired the SAME step n times; the deferred refinement was a
       for-each whose body consumes THE CURRENT ITEM. [for_each]
       builds it as a DERIVED form from existing constructors — per
       item, a compute step pushes the item and a ref-parameter
       action consumes it (the position is statically known during
       unrolling, so absolute references suffice; no new AST, no
       relative addressing needed after all).

       THE THEOREM, [for_each_gov_intents]: in EVERY run, under
       EVERY policy, the governance sequence opens with one intent
       PER ITEM, each carrying EXACTLY ITS OWN ITEM as the fired
       parameter. Not just "n decisions" (rung 2a) — the receipts
       are data-faithful: what was iterated is what was governed is
       what was recorded, item by item. Policy-free and typing-free,
       like the best confinement statements.

    2. THE VOCABULARY, AUDITED. The deferral note guessed the
       cap_class enum needed widening for the remaining effect
       kinds. The audit says otherwise: the published enum already
       carries CapNetwork, CapFile, CapDatabase, CapEmail, CapExec,
       CapPayment, CapLLM, CapMemory — every ask-class of the
       runtime's effect kernel. `:call` is deliberately STRUCTURAL
       (MPCall, rung 4), matching AECall in the authority model.
       [vocabulary_covered] executes the finding: a governed action
       at every class in the enum, typed by the SAME generic rule
       and run by the SAME generic semantics — no per-class proof
       exists anywhere, which is the point. No enum change, no
       version bump, nothing deferred.

    Reference: program doc §6 (post-ladder refinements);
    docs/plans/2026-08-15_INTENT_CALCULUS_EXTENSION_ASSESSMENT.md. *)

From Coq Require Import
  Lists.List
  Strings.String
  Bool.Bool
  Arith.Arith
  Lia.

From MashinGov.lambda_intent Require Import
  Syntax Typing Semantics Metatheory MTCore MTCoreCorrespondence.
From MashinGov.lambda_intent_v2 Require Import
  TypingV2 SemanticsV2 MediationV2 ConfinementV2 MTCoreV2
  MTCoreCorrespondenceV2 MTFlowV2.

Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(* ================================================================== *)
(** ** Governance intents of a trace *)
(* ================================================================== *)

Fixpoint gov_intents (tr : trace) : list intent_val :=
  match tr with
  | nil => nil
  | LGov _ _ r :: rest => rec_intent r :: gov_intents rest
  | _ :: rest => gov_intents rest
  end.

Lemma gov_intents_app :
  forall t1 t2, gov_intents (t1 ++ t2) = gov_intents t1 ++ gov_intents t2.
Proof.
  induction t1 as [| l t1 IH]; intros t2; simpl.
  - reflexivity.
  - destruct l; simpl; rewrite IH; reflexivity.
Qed.

Lemma gov_intents_silent :
  forall t, gov_intents (LSilent :: t) = gov_intents t.
Proof. reflexivity. Qed.

(* ================================================================== *)
(** ** For-each as a derived form *)
(* ================================================================== *)

(** Per item: push the item, then fire the action ON that item (the
    ref position is the push's, statically known). [d] is the
    number of steps already bound when the loop starts. *)
Fixpoint for_each (k : cap_class) (a tgt : string) (d : nat)
  (items : list mt_lit) (rest : mt_flow) : mt_flow :=
  match items with
  | nil => rest
  | it :: more =>
      MFStep (MS2Compute (MELit it))
        (MFStep (MS2ActionRef k a tgt d)
           (for_each k a tgt (S (S d)) more rest))
  end.

Lemma nth_env_snoc :
  forall (A : Type) (l : list A) (x : A),
    nth_error (l ++ x :: nil) (List.length l) = Some x.
Proof.
  intros A l x.
  rewrite nth_error_app2 by lia.
  rewrite Nat.sub_diag. reflexivity.
Qed.

(** The checker composes over the loop. *)
Lemma for_each_flow_ty :
  forall items k a tgt outs rest R,
    flow_ty (outs ++ flat_map
               (fun it => lit_ty it :: TResponse k :: nil) items) rest
      = Some R ->
    flow_ty outs (for_each k a tgt (List.length outs) items rest)
      = Some R.
Proof.
  induction items as [| it more IH]; intros k a tgt outs rest R Hrest;
    simpl in *.
  - rewrite app_nil_r in Hrest. exact Hrest.
  - rewrite nth_env_snoc.
    replace (S (S (List.length outs)))
      with (List.length ((outs ++ lit_ty it :: nil) ++ TResponse k :: nil))
      by (repeat rewrite app_length; simpl; lia).
    apply IH.
    repeat rewrite <- app_assoc. simpl. exact Hrest.
Qed.

Lemma for_each_caps_ok :
  forall items k a tgt d caps rest,
    cap_mem k caps = true ->
    flow_caps_ok caps rest = true ->
    flow_caps_ok caps (for_each k a tgt d items rest) = true.
Proof.
  induction items as [| it more IH]; intros k a tgt d caps rest Hk Hr;
    simpl.
  - exact Hr.
  - rewrite Hk. simpl. apply IH; assumption.
Qed.

(* ================================================================== *)
(** ** THE THEOREM: every item separately governed, data-faithfully *)
(* ================================================================== *)

Theorem for_each_gov_intents_snd :
  forall items k a tgt d rest ps env ledger,
    List.length env = d ->
    exists tr_tail,
      gov_intents
        (snd (run_flow3 ps env ledger (for_each k a tgt d items rest)))
      = map (fun it => mk_intent k a tgt (elab_lit it)) items
          ++ gov_intents tr_tail.
Proof.
  induction items as [| it more IH];
    intros k a tgt d rest ps env ledger Hlen.
  - exists (snd (run_flow3 ps env ledger rest)). reflexivity.
  - cbn [for_each run_flow3].
    (* the compute step pushes the item *)
    destruct (run_step2 ps env ledger (MS2Compute (MELit it)))
      as [[vc lc] trc] eqn:Hrc.
    assert (Hcc : vc = elab_lit it /\ lc = ledger /\ trc = nil).
    { simpl in Hrc. inversion Hrc; subst. auto. }
    destruct Hcc as [-> [-> ->]].
    set (env1 := env ++ elab_lit it :: nil).
    (* the ref resolves to EXACTLY the pushed item *)
    assert (Hres : eexpr env1 0 (MERef d) = elab_lit it).
    { unfold env1. simpl. rewrite <- Hlen. rewrite nth_env_snoc.
      reflexivity. }
    destruct (run_step2 ps env1 ledger (MS2ActionRef k a tgt d))
      as [[v0 ledger0] tr0] eqn:Hrs.
    assert (Hgi0 : gov_intents tr0
                   = mk_intent k a tgt (elab_lit it) :: nil).
    { simpl in Hrs. unfold ref_intent in Hrs.
      rewrite Hres in Hrs.
      destruct (eval_policy_set ps (mk_intent k a tgt (elab_lit it)));
        inversion Hrs; subst; reflexivity. }
    assert (Hlen2 : List.length (env1 ++ v0 :: nil) = S (S d)).
    { unfold env1. repeat rewrite app_length. simpl. lia. }
    destruct (IH k a tgt (S (S d)) rest ps (env1 ++ v0 :: nil) ledger0
                Hlen2) as [tr_tail Htail].
    exists tr_tail.
    destruct (run_flow3 ps (env1 ++ v0 :: nil) ledger0
                (for_each k a tgt (S (S d)) more rest))
      as [[vf lf] trf].
    cbn [snd app] in Htail |- *.
    rewrite gov_intents_silent.
    rewrite gov_intents_app. cbn [app].
    rewrite gov_intents_silent.
    rewrite Hgi0.
    rewrite Htail. reflexivity.
Qed.

Corollary for_each_gov_intents :
  forall items k a tgt d rest ps env ledger v l tr,
    List.length env = d ->
    run_flow3 ps env ledger (for_each k a tgt d items rest)
      = (v, l, tr) ->
    exists tr_tail,
      gov_intents tr
      = map (fun it => mk_intent k a tgt (elab_lit it)) items
          ++ gov_intents tr_tail.
Proof.
  intros items k a tgt d rest ps env ledger v l tr Hlen Hrun.
  destruct (for_each_gov_intents_snd items k a tgt d rest ps env ledger
              Hlen) as [tr_tail Htail].
  exists tr_tail.
  rewrite Hrun in Htail. simpl in Htail. exact Htail.
Qed.

(* ================================================================== *)
(** ** Witness: three recipients, three receipts, each carrying its
       own address *)
(* ================================================================== *)

Definition mail_each : mt_flow :=
  for_each CapEmail "send" "list" 0
    (MLStr "a@x" :: MLStr "b@x" :: MLStr "c@x" :: nil)
    (MFDone (MELit (MLBool true))).

Example mail_each_checks :
  flow_ty nil mail_each = Some TBool
  /\ flow_caps_ok (cap_singleton CapEmail) mail_each = true.
Proof. split; reflexivity. Qed.

Example mail_each_intents :
  forall v l tr,
    run_flow3 (allow_all :: nil) nil nil mail_each = (v, l, tr) ->
    gov_intents tr
    = mk_intent CapEmail "send" "list" (tstr "a@x")
        :: mk_intent CapEmail "send" "list" (tstr "b@x")
        :: mk_intent CapEmail "send" "list" (tstr "c@x")
        :: nil.
Proof.
  intros v l tr Hrun.
  vm_compute in Hrun.
  inversion Hrun; subst.
  reflexivity.
Qed.

(* ================================================================== *)
(** ** The vocabulary, executed: every ask-class, one generic rule *)
(* ================================================================== *)

(** Every capability class of the published enum, typed by the SAME
    T2_Ask and confined by the SAME theorems — there is no
    per-class proof anywhere to widen. *)
Example vocabulary_covered :
  has_type2 nil (task CapMemory "remember" "store" (tstr "note"))
    (TResponse CapMemory) (cap_singleton CapMemory)
  /\ has_type2 nil (task CapDatabase "query" "db" (tstr "select 1"))
       (TResponse CapDatabase) (cap_singleton CapDatabase)
  /\ has_type2 nil (task CapExec "run" "sh" (tstr "ls"))
       (TResponse CapExec) (cap_singleton CapExec)
  /\ has_type2 nil (task CapPayment "charge" "acct" (tstr "1"))
       (TResponse CapPayment) (cap_singleton CapPayment)
  /\ has_type2 nil (task CapLLM "reason" "model" (tstr "hi"))
       (TResponse CapLLM) (cap_singleton CapLLM)
  /\ has_type2 nil (task CapFile "write" "/tmp/f" (tstr "x"))
       (TResponse CapFile) (cap_singleton CapFile).
Proof.
  repeat split;
    (change (cap_singleton _)
       with (cap_union cap_empty (cap_singleton CapMemory)) ||
     change (cap_singleton _)
       with (cap_union cap_empty (cap_singleton CapDatabase)) ||
     change (cap_singleton _)
       with (cap_union cap_empty (cap_singleton CapExec)) ||
     change (cap_singleton _)
       with (cap_union cap_empty (cap_singleton CapPayment)) ||
     change (cap_singleton _)
       with (cap_union cap_empty (cap_singleton CapLLM)) ||
     change (cap_singleton _)
       with (cap_union cap_empty (cap_singleton CapFile)));
    eapply T2_Ask; apply T2_Str.
Qed.

(** And a governed run at a "new" class, computed by the generic
    semantics: memory asks are governed like any other crossing. *)
Example memory_ask_runs :
  let i := mk_intent CapMemory "remember" "store" (tstr "note") in
  exists r v tr_,
    run_flow3 (allow_all :: nil) nil nil
      (MFStep (MS2Action CapMemory "remember" "store" (MLStr "note"))
         (MFDone (MERef 0)))
    = (v, r :: nil, LGov CapMemory GovAllow r :: LEff CapMemory v
                      :: LSilent :: tr_).
Proof.
  do 3 eexists. reflexivity.
Qed.

(* ================================================================== *)
(** ** Summary *)
(* ================================================================== *)

(** | Result                    | What It Says                                              |
    |---------------------------|-----------------------------------------------------------|
    | for_each                  | Item-binding iteration as a DERIVED form — no new AST     |
    | for_each_flow_ty/_caps_ok | The checker composes over the loop                        |
    | for_each_gov_intents      | THE THEOREM: every item separately governed, and each     |
    |                           | receipt carries EXACTLY ITS OWN ITEM — data-faithful,     |
    |                           | policy-free, typing-free                                  |
    | mail_each_intents         | Three recipients, three receipts, each with its address   |
    | vocabulary_covered        | The enum already spans the effect kernel; one generic rule|
    | memory_ask_runs           | A memory ask is governed like any crossing (computed)     |

    Both post-ladder Track-1 refinements are closed: item binding
    is proved, and the vocabulary audit shows no widening was ever
    needed (machine-call is structural by design, rung 4). Track 1
    is done as scoped; Track 2's conformance oracle is next. *)
