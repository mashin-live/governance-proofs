(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * IntentEffectCorrespondence: The Proposer-Agnostic Capstone

    One end-to-end theorem for ANY proposer whatsoever.

    A proposer is anything that produces an executor program — an
    LLM, a hand-written program, a human, any generative process,
    a proposer that has never been seen before. The theorems here
    quantify over ALL of them: they are properties of the governed
    MEDIUM, not of any particular intelligence.

    The capstone [intent_effect_correspondence] states: for any
    proposer and any base handler, every terminating behavior of
    the governed interpretation satisfies, simultaneously:

    1. COMPLETE MEDIATION: every I/O effect in the trace is
       preceded by a PASSING governance check ([mediated_trace]).
    2. RECEIPTS ARE A VALID CHAIN: the ledger constructed from the
       trace is a valid, correctly linked hash chain.
    3. RECEIPTS ARE COMPLETE: the ledger records exactly the trace
       events, in order — no omissions, no additions.
    4. EVERY EFFECT HAS A RECEIPTED AUTHORIZATION: for every I/O
       event in the trace there exists an EARLIER passing
       governance check, and that check is itself recorded in the
       ledger.

    This was written against the first form of [gov_safe]
    (Safety.v), which granted I/O permission after ANY governance
    event, passing or failing; [mediated_safe] grants permission
    only after a PASSING check. Since GAP-11642 (2026-12-20)
    [gov_safe] takes each check's own answer, so it rejects the
    failed-check tree too ([failed_check_io_not_gov_safe]) and is
    now the STRONGER of the two: every [gov_safe] tree is
    [mediated_safe] ([gov_safe_mediated]), and an allow followed by
    a deny and then I/O is [mediated_safe] but not [gov_safe]
    ([allow_deny_io_mediated], [allow_deny_io_not_gov_safe]). The
    capstone below keeps [mediated_safe], which is what its trace
    theorems need.

    Runtime invariants covered: Inv 3 (Governance Mediation),
    Inv 4 (Decision Completeness), Inv 6 (Trace Integrity),
    combined in one proposer-agnostic statement.

    Dependencies: Prelude, Directives, Governance, Safety,
                  TraceSemantics, LedgerConnection *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import Safety.
From MashinGov Require Import TraceSemantics.
From MashinGov Require Import LedgerConnection.

From ITree Require Import
  Interp.InterpFacts
  Interp.TranslateFacts
  Eq.EqAxiom.

From Paco Require Import paco.

From Coq Require Import List.
Import ListNotations.

(* ================================================================= *)
(* mediated_safe: pass-sensitive coinductive safety                    *)
(* ================================================================= *)

(** ** [mediated_safe]

    A coinductive predicate over [itree GovIOE R], indexed by a
    boolean [seen] recording whether a PASSING governance check has
    been observed on the current path.

    - Governance events update [seen] to [seen || decision]:
      a passing check grants I/O permission, a failing check
      leaves permission unchanged.
    - I/O events require [seen = true].

    Contrast with [gov_safe] (Safety.v), whose [GS_GovE] rule
    sets permission to each check's own answer, so a later denial
    revokes it ([gov_safe_mediated] below relates the two). *)

Section MediatedSafe.

  Context {R : Type}.

  Definition mediated_safe_body
      (F : bool -> itree GovIOE R -> Prop)
      (seen : bool) (t : itree GovIOE R) : Prop :=
    match observe t with
    | RetF _ => True
    | TauF t' => F seen t'
    | VisF e k =>
        match e with
        | inl1 ge =>
            match ge in (GovE X')
                  return ((X' -> itree GovIOE R) -> Prop) with
            | GovCheck _ =>
                fun k' => forall b : bool, F (orb seen b) (k' b)
            end k
        | inr1 _ => seen = true /\ (forall x, F true (k x))
        end
    end.

  Lemma mediated_safe_mon : monotone2 mediated_safe_body.
  Proof.
    unfold monotone2. intros seen t r r' IN LE.
    unfold mediated_safe_body in *.
    destruct (observe t) as [x | t' | X e k]; auto.
    destruct e as [ge | io].
    - destruct ge. intros b. apply LE. apply IN.
    - destruct IN as [Hseen HF]. split.
      + exact Hseen.
      + intros x. apply LE. apply HF.
  Qed.

  #[local] Hint Resolve mediated_safe_mon : paco.

  Definition mediated_safe : bool -> itree GovIOE R -> Prop :=
    paco2 mediated_safe_body bot2.

  (* --- Basic lemmas --- *)

  (** Pure values are trivially mediated-safe. *)
  Lemma mediated_ret : forall seen v, mediated_safe seen (Ret v).
  Proof. intros. pfold. red. cbn. exact I. Qed.

  (** Divergence is vacuously mediated-safe. *)
  Lemma mediated_spin : forall seen, mediated_safe seen ITree.spin.
  Proof.
    intros. pcofix CIH. pfold. red. cbn. right. apply CIH.
  Qed.

  (** Binding a continuation onto a divergent tree is mediated-safe.
      Used for denied-governance branches, which spin. *)
  Lemma mediated_bind_spin :
    forall S (k : S -> itree GovIOE R) seen,
      mediated_safe seen (ITree.bind ITree.spin k).
  Proof.
    intros S k. pcofix CIH. intros seen.
    pfold. red. cbn. right. apply CIH.
  Qed.

  (* --- Negative tests: the predicate is non-trivial and strictly
         stronger than gov_safe --- *)

  (** Bare I/O without any preceding check is NOT mediated-safe. *)
  Lemma bare_io_not_mediated :
    forall (e : IOE R) (k : R -> itree GovIOE R),
      ~ mediated_safe false (Vis (inr1 e) k).
  Proof.
    intros e k H. punfold H. red in H. cbn in H.
    destruct H as [Habs _]. discriminate.
  Qed.

  (** The strengthening over [gov_safe] is strict: a tree that
      performs I/O regardless of the check's DECISION is rejected
      by [mediated_safe] ... *)
  Lemma failed_check_io_not_mediated :
    forall stage (e : IOE R) (r0 : R),
      ~ mediated_safe false
          (Vis (inl1 (GovCheck stage))
               (fun _ : bool => Vis (inr1 e) (fun _ => Ret r0))).
  Proof.
    intros stage e r0 H.
    punfold H. red in H. cbn in H.
    specialize (H false).
    destruct H as [H | []].
    punfold H. red in H. cbn in H.
    destruct H as [Habs _]. discriminate.
  Qed.

  (** ... and, since GAP-11642, by [gov_safe] as well: [GS_GovE]
      continues the failing branch at permission [false]. (The first
      form of [gov_safe] accepted this tree.) *)
  Lemma failed_check_io_not_gov_safe :
    forall stage (e : IOE R) (r0 : R),
      ~ gov_safe false
          (Vis (inl1 (GovCheck stage))
               (fun _ : bool => Vis (inr1 e) (fun _ => Ret r0))).
  Proof.
    intros stage e r0.
    exact (ask_then_io_anyway_not_safe false stage R e (fun _ => Ret r0)).
  Qed.

  (** Every [gov_safe] tree is [mediated_safe]: the answer of the most
      recent check being allow implies some check on the path passed. *)
  Lemma gov_safe_mediated :
    forall allowed t, gov_safe allowed t -> mediated_safe allowed t.
  Proof.
    pcofix CIH. intros allowed t H.
    punfold H. unfold gov_safe_ in H.
    pfold. unfold mediated_safe_body.
    revert H. destruct (observe t) as [x | t' | X e k]; intros H.
    - exact I.
    - inversion H; subst. pclearbot. right. apply CIH. assumption.
    - destruct e as [ge | io].
      + destruct ge as [stage]. intros b.
        pose proof (gov_safeF_check_cont _ _ _ H b (k b) eq_refl) as Hb.
        pclearbot.
        destruct allowed, b; cbn.
        * right. apply CIH. exact Hb.
        * right. apply CIH. exact (gov_safe_weaken _ Hb).
        * right. apply CIH. exact Hb.
        * right. apply CIH. exact Hb.
      + pose proof (gov_safeF_io_needs_permission _ _ _ H eq_refl) as Ha.
        subst allowed. split; [reflexivity |].
        intros x.
        pose proof (gov_safeF_io_conts _ _ _ H) as Hc. cbn in Hc.
        specialize (Hc x). pclearbot. right. apply CIH. exact Hc.
  Qed.

  (** The two predicates differ: an allow, then a deny, then I/O. *)
  Definition allow_deny_io (stage1 stage2 : GovernanceStage)
      (e : IOE R) (r0 : R) : itree GovIOE R :=
    Vis (inl1 (GovCheck stage1))
        (fun b1 : bool =>
           if b1
           then Vis (inl1 (GovCheck stage2))
                    (fun _ : bool => Vis (inr1 e) (fun _ => Ret r0))
           else Ret r0).

  Lemma allow_deny_io_mediated :
    forall stage1 stage2 (e : IOE R) (r0 : R),
      mediated_safe false (allow_deny_io stage1 stage2 e r0).
  Proof.
    intros stage1 stage2 e r0.
    pfold. red. cbn. intros b1. left.
    destruct b1; cbn.
    - pfold. red. cbn. intros b2. left.
      pfold. red. cbn. split; [reflexivity |].
      intros x. left. pfold. red. cbn. exact I.
    - pfold. red. cbn. exact I.
  Qed.

  Lemma allow_deny_io_not_gov_safe :
    forall stage1 stage2 (e : IOE R) (r0 : R),
      ~ gov_safe false (allow_deny_io stage1 stage2 e r0).
  Proof.
    intros stage1 stage2 e r0 H.
    pose proof (gov_safe_check_decides false stage1 _ H true) as H1.
    cbn in H1.
    exact (ask_then_io_anyway_not_safe true stage2 R e (fun _ => Ret r0) H1).
  Qed.

End MediatedSafe.

#[global] Hint Resolve mediated_safe_mon : paco.

(* ================================================================= *)
(* Main theorem: the governed interpretation of ANY proposer          *)
(* is mediated-safe                                                    *)
(* ================================================================= *)

(** ** A proposer

    An executor program over the directive vocabulary. ANY source
    of such a program — an LLM, a compiled machine, a human, an
    arbitrary generative process — is a proposer. Nothing below
    assumes anything about how the program was produced. *)

Definition proposer (R : Type) : Type := itree DirectiveE R.

Section MediatedInterp.

  Variable h : base_handler.

  (** The governed interpretation of any proposer satisfies
      [mediated_safe]: I/O can occur only after a PASSING
      governance check. The proof mirrors [governed_interp_safe]
      (Safety.v), tracking the pass-sensitive permission index
      through the Gov pipeline: only the all-checks-pass path
      reaches the handler's I/O, and on that path the index has
      been raised to [true] by the first passing check. Denied
      branches spin and are vacuously safe. *)
  Theorem governed_interp_mediated :
    forall R seen (t : proposer R),
      @mediated_safe R seen (interp (Gov h) t).
  Proof.
    intros R. pcofix CIH. intros seen t.
    rewrite (bisimulation_is_eq _ _ (@unfold_interp DirectiveE GovIOE R (Gov h) t)).
    destruct (observe t) eqn:Ht.
    - (* RetF *) cbn. pfold. red. cbn. exact I.
    - (* TauF *) cbn. pfold. red. cbn. right. apply CIH.
    - (* VisF e k0: the Gov pipeline bound to the interp continuation *)
      cbn.
      set (K_cont := fun x : X => Tau (interp (Gov h) (k x))).
      unfold Gov, pre_governance, post_governance, gov_check, lift_io.
      repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
      rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
      (* Pre-governance event 1: TrustCheck *)
      pfold. red. cbn.
      intros trust_ok.
      destruct trust_ok.
      + (* Trust passed: permission index becomes true *)
        rewrite Bool.orb_true_r.
        left.
        repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
        rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
        pfold. red. cbn.
        (* Pre-governance event 2: PermissionCheck. Index is
           [true || b], which cbn reduces to [true]. *)
        intros perm_ok.
        destruct perm_ok.
        * (* Permission passed *)
          left.
          repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
          rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
          pfold. red. cbn.
          (* Pre-governance event 3: PhaseValidation *)
          intros phase_ok.
          destruct phase_ok.
          -- (* Phase passed *)
             left.
             repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
             rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
             pfold. red. cbn.
             (* Pre-governance event 4: PreHooks *)
             intros hooks_ok.
             destruct hooks_ok.
             ++ (* === All pre-governance passed: I/O runs under
                   permission [true] === *)
                left.
                repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
                repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
                (* Nested coinduction on the handler's I/O tree *)
                generalize (h _ e) as t_io.
                pcofix CIH2. intros t_io.
                replace (@translate IOE GovIOE (@inr1 GovE IOE) X t_io) with
                  (@translateF IOE GovIOE X (@inr1 GovE IOE)
                    (fun t0 => translate inr1 t0) (observe t_io))
                  by (symmetry; apply bisimulation_is_eq; apply unfold_translate).
                destruct (observe t_io) eqn:Htio; cbn.
                ** (* I/O tree returns: step through post-governance *)
                   repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
                   rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
                   pfold. red. cbn.
                   (* Post-governance event 1: Guardrails *)
                   intros guard_ok. left.
                   repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
                   rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
                   pfold. red. cbn.
                   (* Post-governance event 2: ProvenanceRecord *)
                   intros prov_ok. left.
                   repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
                   rewrite (bisimulation_is_eq _ _ (bind_trigger _ _ _)).
                   pfold. red. cbn.
                   (* Post-governance event 3: EventBroadcast *)
                   intros event_ok. left.
                   repeat rewrite (bisimulation_is_eq _ _ (bind_bind _ _ _)).
                   repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
                   subst K_cont.
                   pfold. red. cbn.
                   (* Tau step back to the main coinduction *)
                   right. apply CIH.
                ** (* I/O tree taus *)
                   pfold. red. cbn.
                   right. apply CIH2.
                ** (* I/O tree performs I/O: permission is [true] *)
                   pfold. red. cbn.
                   split.
                   --- reflexivity.
                   --- intros x. right. apply CIH2.
             ++ (* Pre-hooks denied: spin *)
                left.
                repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
                cbn.
                eapply paco2_mon.
                apply (@mediated_bind_spin _ _ _ true).
                intros ? ? [].
          -- (* Phase denied: spin *)
             left.
             repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
             cbn.
             eapply paco2_mon.
             apply (@mediated_bind_spin _ _ _ true).
             intros ? ? [].
        * (* Permission denied: spin *)
          left.
          repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
          cbn.
          eapply paco2_mon.
          apply (@mediated_bind_spin _ _ _ true).
          intros ? ? [].
      + (* Trust denied: permission index unchanged; spin *)
        rewrite Bool.orb_false_r.
        left.
        repeat rewrite (bisimulation_is_eq _ _ (bind_ret_l _ _)).
        cbn.
        eapply paco2_mon.
        apply (@mediated_bind_spin _ _ _ seen).
        intros ? ? [].
  Qed.

End MediatedInterp.

(* ================================================================= *)
(* Trace-level mediation                                               *)
(* ================================================================= *)

(** ** [trace_mediated] / [mediated_trace]

    The trace-level counterpart of [mediated_safe]: walking the
    trace with a [seen] flag that a passing check raises and a
    failing check leaves unchanged, every I/O event must find
    [seen = true].

    Note the contrast with [well_governed_trace]
    (TraceSemantics.v), which resets its flag after each I/O
    event. [trace_mediated] does not reset: one Allow authorizes
    the realization of its directive, which may involve several
    primitive I/O operations — matching the actual granularity of
    the Gov pipeline for an arbitrary handler. *)

Fixpoint trace_mediated (seen : bool) (trace : list TraceEvent) : Prop :=
  match trace with
  | nil => True
  | TE_GovCheck _ b :: rest => trace_mediated (orb seen b) rest
  | TE_IO _ :: rest => seen = true /\ trace_mediated true rest
  (* A recorded sense (governed perception, step 5a) is an INPUT, not an
     effect: it is transparent to effect mediation. The mediation of senses
     themselves -- every delivered sense preceded by its admission row -- is
     the perception twin of this predicate, stated in step 5b. *)
  | TE_Sense _ :: rest => trace_mediated seen rest
  end.

Definition mediated_trace (trace : list TraceEvent) : Prop :=
  trace_mediated false trace.

(** The empty trace is mediated. *)
Lemma mediated_trace_nil : mediated_trace nil.
Proof. exact I. Qed.

(** A well-governed trace (TraceSemantics.v) is in particular
    mediated: the well-governed discipline (a fresh pass before
    every I/O) implies the mediated discipline (some pass before
    every I/O). *)
Lemma well_governed_trace_mediated :
  forall trace seen,
    trace_governed seen trace -> trace_mediated seen trace.
Proof.
  induction trace as [| ev rest IH]; intros seen H.
  - exact I.
  - destruct ev as [stage b | tag | se].
    + destruct b; cbn in H |- *.
      * rewrite Bool.orb_true_r. apply IH. exact H.
      * rewrite Bool.orb_false_r. apply IH. exact H.
    + cbn in H |- *. destruct H as [Hseen Hrest].
      split.
      * exact Hseen.
      * apply IH. apply trace_governed_mono. exact Hrest.
    + (* TE_Sense: transparent on both sides *)
      cbn in H |- *. apply IH. exact H.
Qed.

(* ================================================================= *)
(* Bridge: mediated_safe trees only produce mediated traces           *)
(* ================================================================= *)

(** ** The bridge theorem

    Every finite behavior extracted from a [mediated_safe] tree is
    a mediated trace. This connects the coinductive safety
    predicate to the trace/ledger world. *)

Theorem mediated_safe_trace :
  forall R (t : itree GovIOE R) trace r seen,
    mediated_safe seen t ->
    @trace_of R t trace r ->
    trace_mediated seen trace.
Proof.
  intros R t trace r seen Hsafe Htr.
  revert seen Hsafe.
  induction Htr; intros seen Hsafe.
  - (* TO_Ret *) exact I.
  - (* TO_Tau *)
    punfold Hsafe. unfold mediated_safe_body in Hsafe.
    rewrite H in Hsafe. cbn in Hsafe.
    pclearbot. apply IHHtr. exact Hsafe.
  - (* TO_GovVis *)
    punfold Hsafe. unfold mediated_safe_body in Hsafe.
    rewrite H in Hsafe. cbn in Hsafe.
    specialize (Hsafe decision). pclearbot.
    cbn. apply IHHtr. exact Hsafe.
  - (* TO_IOVis *)
    change (fun X0 : Type => (GovE +' IOE) X0) with GovIOE in *.
    punfold Hsafe. unfold mediated_safe_body in Hsafe.
    rewrite H in Hsafe. cbn in Hsafe.
    destruct Hsafe as [Hseen HF].
    specialize (HF x). pclearbot.
    cbn. split.
    + exact Hseen.
    + apply IHHtr. exact HF.
Qed.

(** ** Every terminating behavior of the governed interpretation
       of ANY proposer is a mediated trace. *)

Theorem governed_traces_mediated :
  forall (h : base_handler) R (p : proposer R) trace r,
    trace_of (interp (Gov h) p) trace r ->
    mediated_trace trace.
Proof.
  intros h R p trace r Htr.
  eapply mediated_safe_trace.
  - apply governed_interp_mediated.
  - exact Htr.
Qed.

(* ================================================================= *)
(* Every effect has an earlier passing check                           *)
(* ================================================================= *)

(** In a mediated trace, every I/O event is preceded by a PASSING
    governance check earlier in the trace. *)

Lemma trace_mediated_io_prefix :
  forall l1 tag l2 seen,
    trace_mediated seen (l1 ++ TE_IO tag :: l2) ->
    seen = true \/ exists stage, In (TE_GovCheck stage true) l1.
Proof.
  induction l1 as [| ev l1' IH]; intros tag l2 seen H.
  - cbn in H. destruct H as [Hseen _]. left. exact Hseen.
  - destruct ev as [stage b | tag' | se].
    + cbn in H. destruct b.
      * (* a passing check heads the prefix *)
        right. exists stage. left. reflexivity.
      * rewrite Bool.orb_false_r in H.
        destruct (IH _ _ _ H) as [Hseen | [st Hin]].
        -- left. exact Hseen.
        -- right. exists st. right. exact Hin.
    + cbn in H. destruct H as [Hseen _]. left. exact Hseen.
    + (* TE_Sense heads the prefix: transparent, recurse *)
      cbn in H.
      destruct (IH _ _ _ H) as [Hseen | [st Hin]].
      * left. exact Hseen.
      * right. exists st. right. exact Hin.
Qed.

Theorem mediated_trace_effect_has_pass :
  forall trace l1 l2 tag,
    mediated_trace trace ->
    trace = l1 ++ TE_IO tag :: l2 ->
    exists stage, In (TE_GovCheck stage true) l1.
Proof.
  intros trace l1 l2 tag Hmed Heq.
  subst trace.
  destruct (trace_mediated_io_prefix l1 tag l2 false Hmed)
    as [Habs | Hex].
  - discriminate.
  - exact Hex.
Qed.

(* ================================================================= *)
(* The Capstone                                                        *)
(* ================================================================= *)

(** ** Intent-Effect Correspondence

    For ANY proposer whatsoever and any handler, every terminating
    behavior of the governed interpretation satisfies:

    1. complete mediation (every effect under a passing check),
    2. its receipt ledger is a valid hash chain,
    3. the ledger records exactly the trace, in order, and
    4. every effect has an earlier passing check that is itself
       recorded in the ledger.

    The hash-chain parameters are those of LedgerConnection.v. *)

Section IntentEffectCapstone.

  Variable Hash : Type.
  Variable genesis_hash : Hash.
  Variable EventData : Type.
  Variable compute_hash : EventData -> Hash -> Hash.
  Variable encode_event : TraceEvent -> EventData.

  Notation ledger_of :=
    (trace_to_ledger Hash genesis_hash EventData compute_hash encode_event).
  Notation ledger_valid' :=
    (ledger_valid Hash genesis_hash EventData compute_hash encode_event).
  Notation le_event' := (le_event Hash EventData).

  Theorem intent_effect_correspondence :
    forall (h : base_handler) (R : Type)
           (p : proposer R)
           (trace : list TraceEvent) (result : R),
      trace_of (interp (Gov h) p) trace result ->
      (* 1. complete mediation *)
      mediated_trace trace
      (* 2. the receipt ledger is a valid hash chain *)
      /\ ledger_valid' (ledger_of trace)
      (* 3. the ledger records exactly the trace, in order *)
      /\ map le_event' (ledger_of trace) = trace
      (* 4. every effect has an earlier passing check, itself
            recorded in the ledger *)
      /\ (forall l1 l2 tag,
            trace = l1 ++ TE_IO tag :: l2 ->
            exists stage entry,
              In (TE_GovCheck stage true) l1
              /\ In entry (ledger_of trace)
              /\ le_event' entry = TE_GovCheck stage true).
  Proof.
    intros h R p trace result Htr.
    assert (Hmed : mediated_trace trace)
      by (eapply governed_traces_mediated; exact Htr).
    repeat split.
    - exact Hmed.
    - apply trace_to_ledger_valid.
    - apply trace_to_ledger_events.
    - intros l1 l2 tag Heq.
      destruct (mediated_trace_effect_has_pass trace l1 l2 tag Hmed Heq)
        as [stage Hin].
      assert (Hin_trace : In (TE_GovCheck stage true) trace).
      { subst trace. apply in_or_app. left. exact Hin. }
      destruct (proj1 (ledger_complete Hash genesis_hash EventData
                         compute_hash encode_event trace
                         (TE_GovCheck stage true)) Hin_trace)
        as [entry [Hentry Hev]].
      exists stage, entry. auto.
  Qed.

End IntentEffectCapstone.

(* ================================================================= *)
(* Summary                                                             *)
(* ================================================================= *)

(** ** Summary

    | Result                            | What It Says                                        |
    |-----------------------------------|-----------------------------------------------------|
    | mediated_safe                     | Pass-sensitive coinductive safety predicate         |
    | bare_io_not_mediated              | Ungoverned I/O is rejected                          |
    | failed_check_io_not_mediated      | I/O after a FAILING check is rejected               |
    | failed_check_io_gov_safe          | ...but gov_safe accepts it: strictly stronger       |
    | governed_interp_mediated          | ANY proposer's governed interpretation is mediated  |
    | trace_mediated / mediated_trace   | Trace-level mediation (no reset per directive)      |
    | well_governed_trace_mediated      | well_governed implies mediated                      |
    | mediated_safe_trace               | Bridge: safe trees produce only mediated traces     |
    | governed_traces_mediated          | Any proposer's finite behaviors are mediated        |
    | mediated_trace_effect_has_pass    | Every effect has an earlier PASSING check           |
    | intent_effect_correspondence      | THE CAPSTONE: mediation + valid receipts + every    |
    |                                   | effect's authorization recorded, for ANY proposer   |

    The capstone quantifies over every proposer and every handler:
    it is a property of the medium, not of the intelligence. *)
