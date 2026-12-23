(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * Safety: All Effects Are Governed

    Formalizes Theorem 4.12 (Safety) from the paper:

    "Properties 4.1-4.3 hold for all programs expressible
     in the system."

    The safety theorem states that under the pure module
    constraint, every effect performed by the system passes
    through the governance pipeline.

    The key insight is structural: [Gov h] is defined so that
    every invocation of the base handler [h] is bracketed by
    governance events. The pure module constraint ensures that
    executor programs can only emit [DirectiveE] events, which
    are all handled by [Gov h]. Therefore every effect passes
    through governance.

    This module also defines [gov_safe], a coinductive predicate
    that captures governance safety as a semantic property of
    interaction trees. Unlike the structural proofs above,
    [gov_safe] is non-trivial: it is FALSE for bare IO events
    (Vis (inr1 e) k) at the [false] level, FALSE for any tree
    that performs IO after a governance check answered deny
    ([io_after_denial_not_safe]), and TRUE for any tree produced
    by [interp (Gov h)] ([governed_interp_safe]). Permission to
    perform IO follows only an allow, and it lasts for the one
    effect that allow admitted (GAP-11642). On the governed trace of
    one ask, the continuation of a denial performs no IO event at all
    ([denied_ask_performs_no_io]), while that of an allow can
    ([allowed_ask_performs_io]) (GAP-11650). *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.

From ITree Require Import
  Interp.InterpFacts
  Interp.TranslateFacts
  Eq.EqAxiom.

From Paco Require Import paco.

(** ** The Pure Module Constraint

    Definition 4.8 from the paper.

    An executor satisfies the pure module constraint if its
    output is an [itree DirectiveE R]: it can only emit
    DirectiveE events, not IOE events directly. *)

Definition pure_executor (R : Type) :=
  itree DirectiveE R.

(** An executor is a function from config and context to
    a pure executor program. *)
Definition executor_fn (Config Context Result : Type) :=
  Config -> Context -> pure_executor Result.

(** ** Structural Safety

    The core observation: [Gov h d] structurally decomposes as
    governance checks followed by the base handler followed by
    more governance checks. This is true by definition of [Gov]. *)

Section SafetyTheorem.

  Variable h : base_handler.

  (** Gov always runs pre-governance before the base handler.

      For any directive [d], [Gov h d] is equivalent to
      binding pre_governance and then conditionally running
      the handler. This is literally the definition of Gov. *)
  Lemma Gov_unfold :
    forall R (d : DirectiveE R),
      Gov h R d =
      ITree.bind pre_governance (fun ok =>
      if ok then
        ITree.bind (lift_io (h R d)) (fun r =>
        ITree.bind post_governance (fun _ =>
        ret r))
      else
        ITree.spin).
  Proof.
    intros R d.
    unfold Gov.
    reflexivity.
  Qed.

  (** ** Property 4.1: Governance Completeness (Structural Form)

      "If an effect is performed, governance was checked."

      Structural form: every IOE event in [Gov h d] is
      preceded by GovE events (from pre_governance) in the
      interaction tree. This follows from the bind structure:
      [pre_governance] runs first, then [lift_io (h R d)].

      We prove this by showing that [Gov h d] unfolds to a
      [Vis] node containing a governance check (TrustCheck),
      up to strong bisimulation. *)

  Lemma gov_starts_with_governance :
    forall R (d : DirectiveE R),
      eq_itree eq
        (Gov h R d)
        (Vis (inl1 (GovCheck TrustCheck))
             (fun (trust_ok : bool) =>
              ITree.bind
                (if trust_ok then
                   ITree.bind (gov_check PermissionCheck) (fun perm_ok =>
                   if perm_ok then
                     ITree.bind (gov_check PhaseValidation) (fun phase_ok =>
                     if phase_ok then gov_check PreHooks
                     else ret false)
                   else ret false)
                 else ret false)
                (fun ok =>
                 if ok then
                   ITree.bind (lift_io (h R d)) (fun r =>
                   ITree.bind post_governance (fun _ =>
                   ret r))
                 else ITree.spin))).
  Proof.
    intros R d.
    unfold Gov, pre_governance, gov_check.
    rewrite bind_bind.
    rewrite bind_trigger.
    apply eqit_Vis.
    intros u.
    reflexivity.
  Qed.

  (** ** Property 4.2: Provenance Completeness (Structural Form)

      "If an effect is performed, provenance was recorded."

      In the branch where governance passes (ok = true),
      [post_governance] runs after [lift_io (h R d)].
      [post_governance] includes [gov_check ProvenanceRecord].

      We prove this by showing post_governance unfolds to
      include a ProvenanceRecord check. *)

  Lemma post_governance_includes_provenance :
    eq_itree eq
      post_governance
      (ITree.bind (gov_check Guardrails) (fun guard_ok =>
       ITree.bind (gov_check ProvenanceRecord) (fun _ =>
       ITree.bind (gov_check EventBroadcast) (fun _ =>
       ret guard_ok)))).
  Proof.
    unfold post_governance.
    reflexivity.
  Qed.

  (** ** Property 4.3: No Ungoverned Effects (Type-Level Form)

      "It is never the case that an effect is performed
       without governance."

      This is the strongest form of the safety property.
      It follows from the TYPE of executor programs:

      A pure executor has type [itree DirectiveE R].
      It can ONLY emit [DirectiveE] events.
      It CANNOT emit [IOE] events.

      Therefore the only way IO happens is through
      [interp (Gov h)], which handles every [DirectiveE]
      event via [Gov h], which wraps every handler call
      with governance. *)

  (** The main safety theorem.

      The governed interpretation of any pure executor program
      satisfies: for every DirectiveE event in the original
      program, the interpretation applies [Gov h], which
      structurally wraps the handler with governance stages.

      We prove the structural form: [interp (Gov h) (Vis d k)]
      unfolds to [Gov h d >>= fun r => interp (Gov h) (k r)],
      which by [gov_starts_with_governance] begins with
      governance checks.

      This means no DirectiveE event can be handled without
      passing through governance. And since pure executors
      can ONLY emit DirectiveE events (by type), ALL effects
      are governed. *)
  Theorem safety_structural :
    forall R (d : DirectiveE R) (k : R -> itree DirectiveE R),
      eq_itree eq
        (interp (Gov h) (Vis d k))
        (ITree.bind (Gov h R d) (fun r => Tau (interp (Gov h) (k r)))).
  Proof.
    intros R d k.
    apply interp_vis.
  Qed.

  (** The safety theorem combined with Gov_unfold shows that
      every DirectiveE event in the executor program results
      in governance checks before any IO effect is performed.

      For completeness, we also show that pure values pass
      through without any effects. *)
  Theorem safety_ret :
    forall R (v : R),
      eq_itree eq
        (interp (Gov h) (Ret v : itree DirectiveE R))
        (Ret v).
  Proof.
    intros R v.
    apply interp_ret.
  Qed.

End SafetyTheorem.

(** ** The Pure Module Constraint Is Essential

    Without the pure module constraint, an executor could
    emit IOE events directly, bypassing governance. *)

(** A "cheating" executor type that can emit IO directly *)
Definition impure_executor (R : Type) := itree (DirectiveE +' IOE) R.

(** Example: an impure executor that performs IO directly *)
Definition cheating_executor : impure_executor unit :=
  ITree.bind (trigger (inr1 (PerformIO unit "direct_io_bypass")))
             (fun _ => ret tt).

(** The cheating executor's IO event is NOT governed.
    In the real system, this corresponds to an executor that
    calls [requests.post()] directly instead of returning
    an HTTPRequest directive. The type system prevents this:
    executors return [itree DirectiveE R], which cannot
    contain IOE events. *)


(* ================================================================= *)
(* gov_safe: Coinductive Governance Safety Predicate                  *)
(* ================================================================= *)

(** ** Semantic Safety: [gov_safe]

    The structural safety theorems above show that [Gov h] wraps
    every directive with governance checks. But a reviewer might
    ask: what does "governed" really mean as a semantic property
    of the resulting interaction tree?

    [gov_safe] answers this with a coinductive predicate over
    [itree GovIOE R] indexed by a bool, "IO is permitted here":

    - A governance event [GovCheck s] sets the permission to ITS
      OWN ANSWER, whatever the permission was before: an allow
      ([b = true]) grants it, a deny ([b = false]) revokes it.
      Nothing else grants permission.
    - An IO event requires permission. The IO events that follow
      one allow with no governance event between them are the one
      effect that allow admitted (in [Gov h]: the base handler's
      IO for one directive), and they share its permission.
    - The permission is consumed when that effect ends: the next
      governance event replaces it with its own answer, so every
      later effect needs an allow of its own.

    So [gov_safe false t] says: every IO event in [t] is preceded
    by a governance check that answered allow, and no governance
    event (in particular no denial) stands between that allow and
    the IO. In particular:
    - [Vis (inr1 e) k] does NOT satisfy [gov_safe false]
      ([bare_io_not_safe]: GS_IOE requires [true])
    - a tree that asks, is told no, and then performs IO does NOT
      satisfy [gov_safe] at ANY starting permission
      ([io_after_denial_not_safe])
    - [interp (Gov h) t] DOES satisfy [gov_safe false]
      for any t (the main theorem below)

    History (GAP-11642, 2026-12-20): the first form of this
    predicate continued [GS_GovE] with [F true (k b)] for both
    answers, so one check, even a denial, licensed every later IO.
    That form was satisfied by "ask once, be told no, then perform
    IO forever". The continuation is now [F b (k b)]. *)

Section GovSafe.

  Context {R : Type}.

  (** The generating functor for gov_safe, indexed by a bool
      that tracks whether IO is permitted at this point. A
      governance check's continuation is indexed by that check's
      own answer [b]: permission follows only an allow. *)
  Variant gov_safeF (F : bool -> itree GovIOE R -> Prop)
      : bool -> itreeF GovIOE R (itree GovIOE R) -> Prop :=
    | GS_Ret : forall allowed r,
        gov_safeF F allowed (RetF r)
    | GS_Tau : forall allowed t,
        F allowed t ->
        gov_safeF F allowed (TauF t)
    | GS_GovE : forall allowed (s : GovernanceStage) k,
        (forall b : bool, F b (k b)) ->
        gov_safeF F allowed (VisF (inl1 (GovCheck s)) k)
    | GS_IOE : forall (X : Type) (e : IOE X) (k : X -> itree GovIOE R),
        (forall x : X, F true (k x)) ->
        gov_safeF F true (VisF (inr1 e) k).

  Definition gov_safe_ (F : bool -> itree GovIOE R -> Prop)
      : bool -> itree GovIOE R -> Prop :=
    fun allowed t => gov_safeF F allowed (observe t).

  Lemma gov_safe_mon : monotone2 gov_safe_.
  Proof.
    unfold monotone2. intros allowed t r r' IN LE.
    unfold gov_safe_ in *. inv IN; constructor; auto.
  Qed.

  #[local] Hint Resolve gov_safe_mon : paco.

  Definition gov_safe : bool -> itree GovIOE R -> Prop :=
    paco2 gov_safe_ bot2.

  (* --- Basic lemmas --- *)

  (** Divergence is vacuously safe at any permission level. *)
  Lemma spin_gov_safe : forall allowed, gov_safe allowed ITree.spin.
  Proof.
    intros. pcofix CIH. pfold. red. cbn. apply GS_Tau. right. apply CIH.
  Qed.

  (** Pure values are trivially safe. *)
  Lemma ret_gov_safe : forall allowed v, gov_safe allowed (Ret v).
  Proof. intros. pfold. red. cbn. constructor. Qed.

  (** Negative test: bare IO is NOT gov_safe at permission level [false].
      This is the key non-triviality result: [gov_safe false] rejects
      ungoverned trees. *)
  Lemma bare_io_not_safe :
    forall (e : IOE R) (k : R -> itree GovIOE R),
      ~ gov_safe false (Vis (inr1 e) k).
  Proof. intros e k H. punfold H. red in H. cbn in H. inv H. Qed.

  (** gov_safe is upward closed: [false] implies [true].
      If a tree never does bare IO, it is also safe when IO is permitted. *)
  Lemma gov_safe_weaken :
    forall (t : itree GovIOE R), gov_safe false t -> gov_safe true t.
  Proof.
    pcofix CIH. intros t Hsafe.
    punfold Hsafe. red in Hsafe.
    pfold. red.
    inv Hsafe.
    - constructor.
    - apply GS_Tau. pclearbot. right. apply CIH. assumption.
    - apply GS_GovE. intros b. left.
      specialize (H1 b). destruct H1 as [H1|[]].
      eapply paco2_mon; eauto. intros ? ? [].
  Qed.

  (** Binding a continuation to a divergent tree is safe.
      Used for denied governance branches where [spin] blocks progress. *)
  Lemma bind_spin_gov_safe : forall S (k : S -> itree GovIOE R) allowed,
    gov_safe allowed (ITree.bind ITree.spin k).
  Proof.
    intros S k. pcofix CIH. intros allowed.
    pfold. red. cbn.
    apply GS_Tau. right. apply CIH.
  Qed.

  (* --- What a governance check decides (GAP-11642) --- *)

  (** The continuation a governance check hands its answer [b] to,
      read off an unfolded node by a match, so that using it needs no
      inversion of a dependent equality (and no axiom). [None] for
      every other node. *)
  Definition gov_check_cont (o : itreeF GovIOE R (itree GovIOE R)) (b : bool)
      : option (itree GovIOE R) :=
    match o with
    | VisF e k =>
        match e with
        | inl1 g =>
            match g in GovE Y
                  return (Y -> itree GovIOE R) -> option (itree GovIOE R) with
            | GovCheck _ => fun k' => Some (k' b)
            end k
        | inr1 _ => None
        end
    | _ => None
    end.

  (** Whether an unfolded node is an IO event. *)
  Definition is_io_node (o : itreeF GovIOE R (itree GovIOE R)) : bool :=
    match o with
    | VisF e _ => match e with inl1 _ => false | inr1 _ => true end
    | _ => false
    end.

  (** The continuations of an IO node, read off by a match. *)
  Definition io_conts (P : itree GovIOE R -> Prop)
      (o : itreeF GovIOE R (itree GovIOE R)) : Prop :=
    match o with
    | VisF e k => match e with inr1 _ => forall x, P (k x) | inl1 _ => True end
    | _ => True
    end.

  (** After an IO event the same effect may continue: its continuations
      keep the permission. *)
  Lemma gov_safeF_io_conts :
    forall F allowed o, gov_safeF F allowed o -> io_conts (F true) o.
  Proof. intros F allowed o H. destruct H; cbn; auto. Qed.

  Lemma gov_safeF_check_cont :
    forall F allowed o, gov_safeF F allowed o ->
    forall b t, gov_check_cont o b = Some t -> F b t.
  Proof.
    intros F allowed o H b t Ht.
    destruct H; cbn in Ht; try discriminate.
    injection Ht as <-. apply H.
  Qed.

  Lemma gov_safeF_io_needs_permission :
    forall F allowed o, gov_safeF F allowed o ->
    is_io_node o = true -> allowed = true.
  Proof.
    intros F allowed o H Hio.
    destruct H; cbn in Hio; try discriminate; reflexivity.
  Qed.

  (** Bare IO, of any answer type, is not [gov_safe false]. *)
  Lemma bare_io_not_safe_any :
    forall (X : Type) (e : IOE X) (k : X -> itree GovIOE R),
      ~ gov_safe false (Vis (inr1 e) k).
  Proof.
    intros X e k H. punfold H. red in H.
    pose proof (gov_safeF_io_needs_permission _ _ _ H eq_refl) as Hf.
    discriminate Hf.
  Qed.

  (** A governance check decides the permission that follows it,
      whatever permission came before: the continuation of answer
      [b] is held to [gov_safe b]. Permission follows only an allow,
      and a check ends the permission of the effect before it. *)
  Lemma gov_safe_check_decides :
    forall allowed (s : GovernanceStage) (k : bool -> itree GovIOE R),
      gov_safe allowed (Vis (inl1 (GovCheck s)) k) ->
      forall b : bool, gov_safe b (k b).
  Proof.
    intros allowed s k H b.
    punfold H. red in H.
    pose proof (gov_safeF_check_cont _ _ _ H b (k b) eq_refl) as Hk.
    pclearbot. exact Hk.
  Qed.

  (** A denial revokes IO permission, even when IO was permitted
      before the check. *)
  Corollary denial_revokes_permission :
    forall allowed (s : GovernanceStage) (k : bool -> itree GovIOE R),
      gov_safe allowed (Vis (inl1 (GovCheck s)) k) ->
      gov_safe false (k false).
  Proof.
    intros allowed s k H. exact (gov_safe_check_decides allowed s k H false).
  Qed.

  (** Negative test (GAP-11642): a tree whose governance check answers
      deny and which then performs IO is NOT gov_safe, at ANY starting
      permission. "Ask once, be told no, then act anyway" is rejected. *)
  Theorem io_after_denial_not_safe :
    forall allowed (s : GovernanceStage) (k : bool -> itree GovIOE R)
           (X : Type) (e : IOE X) (k' : X -> itree GovIOE R),
      k false = Vis (inr1 e) k' ->
      ~ gov_safe allowed (Vis (inl1 (GovCheck s)) k).
  Proof.
    intros allowed s k X e k' Hk H.
    pose proof (denial_revokes_permission allowed s k H) as Hf.
    rewrite Hk in Hf. exact (bare_io_not_safe_any X e k' Hf).
  Qed.

  (** The attack in its plainest form: ask, and whatever the answer,
      perform IO. Not gov_safe at any starting permission. *)
  Corollary ask_then_io_anyway_not_safe :
    forall allowed (s : GovernanceStage)
           (X : Type) (e : IOE X) (k' : X -> itree GovIOE R),
      ~ gov_safe allowed
          (Vis (inl1 (GovCheck s)) (fun _ : bool => Vis (inr1 e) k')).
  Proof.
    intros allowed s X e k'.
    exact (io_after_denial_not_safe allowed s _ X e k' eq_refl).
  Qed.

  (* --- Performing no IO at all (GAP-11650) --- *)

  (** [performs_no_io t]: no IO event is reachable in [t], whatever any
      governance check in it answers. This is stronger than
      [gov_safe false t], which admits IO after a later check answers
      allow: here no answer to any later check leads to IO. It is the
      predicate charter conjunct (B3) concludes about the trace that
      follows a denied ask. *)
  Variant performs_no_ioF (F : itree GovIOE R -> Prop)
      : itreeF GovIOE R (itree GovIOE R) -> Prop :=
    | NI_Ret : forall r, performs_no_ioF F (RetF r)
    | NI_Tau : forall t, F t -> performs_no_ioF F (TauF t)
    | NI_GovE : forall (s : GovernanceStage) k,
        (forall b : bool, F (k b)) ->
        performs_no_ioF F (VisF (inl1 (GovCheck s)) k).

  Definition performs_no_io_ (F : itree GovIOE R -> Prop)
      : itree GovIOE R -> Prop :=
    fun t => performs_no_ioF F (observe t).

  Lemma performs_no_io_mon : monotone1 performs_no_io_.
  Proof.
    unfold monotone1. intros t r r' IN LE.
    unfold performs_no_io_ in *. destruct IN; constructor; auto.
  Qed.

  #[local] Hint Resolve performs_no_io_mon : paco.

  Definition performs_no_io : itree GovIOE R -> Prop :=
    paco1 performs_no_io_ bot1.

  Lemma performs_no_ioF_not_io :
    forall F o, performs_no_ioF F o -> is_io_node o = false.
  Proof. intros F o H. destruct H; reflexivity. Qed.

  Lemma performs_no_ioF_check_cont :
    forall F o, performs_no_ioF F o ->
    forall b t, gov_check_cont o b = Some t -> F t.
  Proof.
    intros F o H b t Ht. destruct H; cbn in Ht; try discriminate.
    injection Ht as <-. apply H.
  Qed.

  (** Negative test: a tree that performs an IO event does not perform
      no IO. The predicate is not vacuous. *)
  Lemma io_is_not_no_io :
    forall (X : Type) (e : IOE X) (k : X -> itree GovIOE R),
      ~ performs_no_io (Vis (inr1 e) k).
  Proof.
    intros X e k H. punfold H. red in H.
    pose proof (performs_no_ioF_not_io _ _ H) as Hf. discriminate Hf.
  Qed.

  (** A tree that performs no IO is [gov_safe] at every permission. *)
  Lemma performs_no_io_gov_safe :
    forall allowed t, performs_no_io t -> gov_safe allowed t.
  Proof.
    pcofix CIH. intros allowed t Ht.
    punfold Ht. red in Ht. pfold. red.
    destruct Ht as [r0 | t' Ht' | s k Hk].
    - constructor.
    - apply GS_Tau. pclearbot. right. apply CIH. exact Ht'.
    - apply GS_GovE. intros b. right. specialize (Hk b). pclearbot.
      apply CIH. exact Hk.
  Qed.

End GovSafe.

#[global] Hint Resolve gov_safe_mon : paco.
#[global] Hint Resolve performs_no_io_mon : paco.

(* ================================================================= *)
(* Main Semantic Safety Theorem                                       *)
(* ================================================================= *)

(** ** Theorem: Governed Interpretation is gov_safe

    This is the central semantic safety result: for any pure executor
    program [t : itree DirectiveE R] and any base handler [h],
    the governed interpretation [interp (Gov h) t] satisfies
    [gov_safe false].

    The proof proceeds by parameterized coinduction (paco) on the
    structure of [t]:

    - [Ret]: trivially safe (GS_Ret)
    - [Tau]: one Tau step, then coinduction (GS_Tau + CIH)
    - [Vis d k]: the Gov pipeline unfolds as:
      1. Four pre-governance GovE events (TrustCheck, PermissionCheck,
         PhaseValidation, PreHooks); after each, the permission is that
         check's own answer
      2. If all pass: the base handler [h] runs via [translate inr1],
         which produces IOE events (allowed because the last check,
         PreHooks, answered allow, so permission = true)
      3. Three post-governance GovE events (Guardrails, ProvenanceRecord,
         EventBroadcast), each again setting the permission to its own
         answer, which ends the permission of the effect just performed
      4. Finally [Tau (interp (Gov h) (k result))], where coinduction
         applies at whatever permission the last check left

    Denied branches (any pre-governance check answers deny) continue at
    permission [false] and result in [ITree.spin], which performs no
    event at all.

    The theorem is strengthened to quantify over [allowed] so the
    coinductive hypothesis works at both [true] and [false]. *)

Section MainSafetyTheorem.

  Variable h : base_handler.

  Theorem governed_interp_safe :
    forall R allowed (t : itree DirectiveE R),
      @gov_safe R allowed (interp (Gov h) t).
  Proof.
    intros R. pcofix CIH. intros allowed t.
    rewrite (bisimulation_is_eq _ _ (@unfold_interp DirectiveE GovIOE R (Gov h) t)).
    destruct (observe t) eqn:Ht.
    - (* RetF *) cbn. pfold. red. cbn. constructor.
    - (* TauF *) cbn. pfold. red. cbn. apply GS_Tau. right. apply CIH.
    - (* VisF e k0: Gov h pipeline bound to interp continuation *)
      cbn.
      (* Protect the continuation so [unfold Gov] doesn't expand
         the [Gov h] inside [interp (Gov h) (k x)]. *)
      set (K_cont := fun x : X => Tau (interp (Gov h) (k x))).
      unfold Gov, pre_governance, post_governance, gov_check, lift_io.
      (* Normalize bind associations and expose trigger as Vis *)
      repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
      rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
      (* Pre-governance event 1: TrustCheck *)
      pfold. red. cbn.
      apply GS_GovE. intros trust_ok.
      destruct trust_ok.
      + (* Trust passed *)
        left.
        repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
        rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
        pfold. red. cbn.
        (* Pre-governance event 2: PermissionCheck *)
        apply GS_GovE. intros perm_ok.
        destruct perm_ok.
        * (* Permission passed *)
          left.
          repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
          rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
          pfold. red. cbn.
          (* Pre-governance event 3: PhaseValidation *)
          apply GS_GovE. intros phase_ok.
          destruct phase_ok.
          -- (* Phase passed *)
             left.
             repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
             rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
             pfold. red. cbn.
             (* Pre-governance event 4: PreHooks *)
             apply GS_GovE. intros hooks_ok.
             destruct hooks_ok.
             ++ (* === All pre-governance passed: IO + post-governance === *)
                left.
                repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
                repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
                (* Nested coinduction on the IO tree (translate inr1 (h _ e)) *)
                generalize (h _ e) as t_io.
                pcofix CIH2. intros t_io.
                (* Replace translate with translateF to enable case analysis *)
                replace (@translate IOE GovIOE (@inr1 GovE IOE) X t_io) with
                  (@translateF IOE GovIOE X (@inr1 GovE IOE)
                    (fun t0 => translate inr1 t0) (observe t_io))
                  by (symmetry; apply bisimulation_is_eq; apply unfold_translate).
                destruct (observe t_io) eqn:Htio; cbn.
                ** (* IO tree returns: step through post-governance *)
                   repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
                   rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
                   pfold. red. cbn.
                   (* Post-governance event 1: Guardrails *)
                   apply GS_GovE. intros guard_ok. left.
                   repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
                   rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
                   pfold. red. cbn.
                   (* Post-governance event 2: ProvenanceRecord *)
                   apply GS_GovE. intros prov_ok. left.
                   repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
                   rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
                   pfold. red. cbn.
                   (* Post-governance event 3: EventBroadcast *)
                   apply GS_GovE. intros event_ok. left.
                   repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
                   repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
                   (* Unfold K_cont to expose interp (Gov h) (k r0) *)
                   subst K_cont.
                   pfold. red. cbn.
                   (* Tau step back to main coinduction *)
                   apply GS_Tau. right. apply CIH.
                ** (* IO tree taus: GS_Tau + inner coinduction *)
                   pfold. red. cbn.
                   apply GS_Tau. right. apply CIH2.
                ** (* IO tree performs IO: GS_IOE (allowed=true, the same admitted effect) + inner coinduction *)
                   pfold. red. cbn.
                   apply GS_IOE. intros x. right. apply CIH2.
             ++ (* Pre-hooks denied: spin *)
                left.
                repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
                cbn.
                eapply paco2_mon.
                apply (@bind_spin_gov_safe _ _ _ false).
                intros ? ? [].
          -- (* Phase denied: spin *)
             left.
             repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
             cbn.
             eapply paco2_mon.
             apply (@bind_spin_gov_safe _ _ _ false).
             intros ? ? [].
        * (* Permission denied: spin *)
          left.
          repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
          cbn.
          eapply paco2_mon.
          apply (@bind_spin_gov_safe _ _ _ false).
          intros ? ? [].
      + (* Trust denied: spin *)
        left.
        repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
        cbn.
        eapply paco2_mon.
        apply (@bind_spin_gov_safe _ _ _ false).
        intros ? ? [].
  Qed.

  (** Corollary: the standard statement with [false]. *)
  Corollary governed_interp_safe_false :
    forall R (t : itree DirectiveE R),
      @gov_safe R false (interp (Gov h) t).
  Proof. intros. apply governed_interp_safe. Qed.

End MainSafetyTheorem.

(* ================================================================= *)
(* A denied ask performs no IO, on the governed trace (GAP-11650)     *)
(* ================================================================= *)

(** ** The trace that follows a denied ask

    [interp (Gov h) (trigger d)] is the governed trace of a program
    that asks [d] once: the object conjunct (A) is about, for the
    program [trigger d]. Its first event is a governance check, and
    [answered_ask_performs_no_io h d b] says what follows when that
    check answers [b]: the continuation holds no IO permission
    ([gov_safe false]) and performs no IO event, whatever any later
    check answers ([performs_no_io]).

    [denied_ask_performs_no_io] proves it for the answer deny, the
    permission half from conjunct (A) by the GAP-11642 rule that a
    check's continuation is held to that check's own answer
    ([gov_safeF_check_cont], the step behind [denial_revokes_permission]).
    [allowed_ask_performs_io] proves it FALSE for the answer allow and
    a handler that performs IO, so the predicate tells a denial from an
    allow. The charters' (B3) apply it to the decision the reference
    interpreter reached for the ask: the answer is that decision, and
    (B3) holds because the decision is a denial.

    History: before GAP-11650, (B3) concluded [gov_safe R false ITree.spin],
    a closed fact that names no ask and holds for an allowed one too. *)

Section DeniedAsk.

  Variable h : base_handler.

  Definition answered_ask_performs_no_io {R} (d : DirectiveE R) (b : bool)
      : Prop :=
    exists t,
      @gov_check_cont R (observe (interp (Gov h) (trigger d))) b = Some t
      /\ @gov_safe R false t
      /\ @performs_no_io R t.

  Theorem denied_ask_performs_no_io :
    forall R (d : DirectiveE R), answered_ask_performs_no_io d false.
  Proof.
    intros R d. unfold answered_ask_performs_no_io.
    eexists. split; [reflexivity | split].
    - (* No IO permission after the denial: conjunct (A), at the
         check's own answer (GAP-11642). *)
      pose proof (governed_interp_safe_false h R (trigger d)) as H.
      punfold H. red in H.
      pose proof (gov_safeF_check_cont _ _ _ H false _ eq_refl) as Hk.
      pclearbot. exact Hk.
    - (* No IO event at all: the denied branch never reaches the
         handler. *)
      pfold. red. cbn. constructor. left.
      pcofix CIH. pfold. red. cbn. constructor. right. exact CIH.
  Qed.

End DeniedAsk.

(** A base handler that performs one IO event per directive. *)
Definition one_io_handler : base_handler :=
  fun R _ => Vis (PerformIO R "effect") (fun r => Ret r).

(** Non-vacuity of [answered_ask_performs_no_io]: when the first check
    answers allow (and the later checks do too), the handler's IO is
    reached. So the conclusion of (B3) does not hold for an allowed ask,
    and a (B3) that concludes it must use its denial hypothesis. *)
Theorem allowed_ask_performs_io :
  forall R (d : DirectiveE R),
    ~ answered_ask_performs_no_io one_io_handler d true.
Proof.
  intros R d (t & Heq & _ & Hno).
  cbn in Heq. injection Heq as <-.
  (* PermissionCheck, PhaseValidation and PreHooks, each answered allow. *)
  punfold Hno. red in Hno. cbn in Hno.
  pose proof (performs_no_ioF_check_cont _ _ Hno true _ eq_refl) as H1.
  pclearbot. punfold H1. red in H1. cbn in H1.
  pose proof (performs_no_ioF_check_cont _ _ H1 true _ eq_refl) as H2.
  pclearbot. punfold H2. red in H2. cbn in H2.
  pose proof (performs_no_ioF_check_cont _ _ H2 true _ eq_refl) as H3.
  pclearbot. punfold H3. red in H3. cbn in H3.
  (* The handler's IO event. *)
  pose proof (performs_no_ioF_not_io _ _ H3) as Hf. discriminate Hf.
Qed.

(* ================================================================= *)
(* Why the permission lasts for one effect, not one IO event          *)
(* ================================================================= *)

(** ** The per-IO-event reading is false, and why that is not a defect

    [gov_safe] lets the IO events that follow one allow, with no
    governance event between them, share that allow's permission:
    they are the one effect the allow admitted. A stricter reading,
    in which every single IO event needs an allow of its own
    ([GS_IOE] continuing at [false]), is FALSE for [Gov h]: the base
    handler for one directive is any [itree IOE R], and may perform
    several IO events after the single admission decision for that
    directive. [gov_safe_per_io_fails_for_Gov] below exhibits such a
    handler. The second IO event is part of the same admitted
    directive, with no governance answer, allow or deny, between the
    two; nothing follows a denial. The unit of permission is therefore
    the directive (the effect), as Directive Totality requires: every
    effectful capability has exactly one directive form, decided once. *)

Section PerIOEventReading.

  Context {R : Type}.

  Variant gov_safe_per_ioF (F : bool -> itree GovIOE R -> Prop)
      : bool -> itreeF GovIOE R (itree GovIOE R) -> Prop :=
    | GSP_Ret : forall allowed r,
        gov_safe_per_ioF F allowed (RetF r)
    | GSP_Tau : forall allowed t,
        F allowed t -> gov_safe_per_ioF F allowed (TauF t)
    | GSP_GovE : forall allowed (s : GovernanceStage) k,
        (forall b : bool, F b (k b)) ->
        gov_safe_per_ioF F allowed (VisF (inl1 (GovCheck s)) k)
    | GSP_IOE : forall (X : Type) (e : IOE X) (k : X -> itree GovIOE R),
        (forall x : X, F false (k x)) ->
        gov_safe_per_ioF F true (VisF (inr1 e) k).

  Definition gov_safe_per_io_ (F : bool -> itree GovIOE R -> Prop)
      : bool -> itree GovIOE R -> Prop :=
    fun allowed t => gov_safe_per_ioF F allowed (observe t).

  Lemma gov_safe_per_io_mon : monotone2 gov_safe_per_io_.
  Proof.
    unfold monotone2. intros allowed t r r' IN LE.
    unfold gov_safe_per_io_ in *. inv IN; constructor; auto.
  Qed.

  #[local] Hint Resolve gov_safe_per_io_mon : paco.

  Definition gov_safe_per_io : bool -> itree GovIOE R -> Prop :=
    paco2 gov_safe_per_io_ bot2.

  Lemma gov_safe_per_ioF_check_cont :
    forall F allowed o, gov_safe_per_ioF F allowed o ->
    forall b t, gov_check_cont o b = Some t -> F b t.
  Proof.
    intros F allowed o H b t Ht.
    destruct H; cbn in Ht; try discriminate.
    injection Ht as <-. apply H.
  Qed.

  Lemma gov_safe_per_ioF_io_conts :
    forall F allowed o, gov_safe_per_ioF F allowed o -> io_conts (F false) o.
  Proof. intros F allowed o H. destruct H; cbn; auto. Qed.

  Lemma gov_safe_per_ioF_io_needs_permission :
    forall F allowed o, gov_safe_per_ioF F allowed o ->
    is_io_node o = true -> allowed = true.
  Proof.
    intros F allowed o H Hio.
    destruct H; cbn in Hio; try discriminate; reflexivity.
  Qed.

  Lemma gov_safe_per_io_allow_step :
    forall allowed s (k : bool -> itree GovIOE R),
      gov_safe_per_io allowed (Vis (inl1 (GovCheck s)) k) ->
      gov_safe_per_io true (k true).
  Proof.
    intros allowed s k H. punfold H. red in H.
    pose proof (gov_safe_per_ioF_check_cont _ _ _ H true (k true) eq_refl) as Hk.
    pclearbot. exact Hk.
  Qed.

End PerIOEventReading.

#[global] Hint Resolve gov_safe_per_io_mon : paco.

(** A base handler that performs two IO events for one directive. *)
Definition two_io_handler : base_handler :=
  fun R _ =>
    Vis (PerformIO unit "first")
        (fun _ => Vis (PerformIO R "second") (fun r => Ret r)).

(** The per-IO-event reading fails for [Gov two_io_handler] on a single
    directive, while [gov_safe] holds for it ([governed_interp_safe]). *)
Theorem gov_safe_per_io_fails_for_Gov :
  forall R (d : DirectiveE R),
    ~ @gov_safe_per_io R false (interp (Gov two_io_handler) (trigger d)).
Proof.
  intros R d H.
  unfold trigger in H.
  rewrite (bisimulation_is_eq _ _ (interp_vis _ _ _)) in H.
  unfold Gov, pre_governance, post_governance, gov_check, lift_io in H.
  (* The four pre-governance checks, each answering allow. *)
  repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)) in H.
  rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)) in H.
  apply gov_safe_per_io_allow_step in H. cbn beta iota in H.
  repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)) in H.
  rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)) in H.
  apply gov_safe_per_io_allow_step in H. cbn beta iota in H.
  repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)) in H.
  rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)) in H.
  apply gov_safe_per_io_allow_step in H. cbn beta iota in H.
  repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)) in H.
  rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)) in H.
  apply gov_safe_per_io_allow_step in H. cbn beta iota in H.
  repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)) in H.
  repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)) in H.
  (* The handler's first IO event, under the admission. *)
  unfold two_io_handler in H.
  rewrite (bisimulation_is_eq _ _ (translate_vis _ _ _ _)) in H.
  rewrite (bisimulation_is_eq _ _ (bind_vis _ _ _ _ _)) in H.
  punfold H. red in H. cbn in H.
  pose proof (gov_safe_per_ioF_io_conts _ _ _ H) as Hc. cbn in Hc.
  specialize (Hc tt). pclearbot.
  (* The handler's second IO event: permission was consumed. *)
  rewrite (bisimulation_is_eq _ _ (translate_vis _ _ _ _)) in Hc.
  rewrite (bisimulation_is_eq _ _ (bind_vis _ _ _ _ _)) in Hc.
  punfold Hc. red in Hc. cbn in Hc.
  pose proof (gov_safe_per_ioF_io_needs_permission _ _ _ Hc eq_refl) as Hf.
  discriminate Hf.
Qed.
