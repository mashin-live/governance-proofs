(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * MaintainCharterRuntimeVocab: bind the maintain charter to the DEPLOYED vocabulary.

    [MaintainCharter] proves the runtime-governs theorem with [ref_step] =
    [InterpreterSpec.interp_directive] over the legacy 8-constructor
    [TrustSpec.coq_Capability] enum. GAP-506 migrated the DEPLOYED kernel
    ([MashinCore.Kore.interp_directive/4] on BEAM, [governance_stubs.interp_directive_cb]
    in the NIF, and the OCaml [interp_directive] verb of [kore_kernel_cli]) OFF that enum
    and ONTO the [RuntimeVocab] STRING vocabulary. So the charter, as literally written,
    is about a coarser vocabulary than the one that ships (GAP-5240).

    This module CLOSES that fidelity gap by aligning the PROOF's reference TO the runtime
    (the deployed atom is unchanged; RuntimeVocab is the authority). It does so WITHOUT
    perturbing the deeply-woven [coq_Capability] / [DirectiveE] enums (whose extension would
    ripple through the record [CapSet] in Provenance, the exhaustive matches in
    NonInterference / CapabilityComposition / Extraction, and would
    additionally require 11 new [DirectiveE] constructors + parameter records for the
    directive families the enum never modeled). Instead:

      (1) It defines [rv_interp_directive] -- the runtime-faithful reference step, keyed on
          the directive TAG (a string) and deciding via the machine-checked
          [RuntimeVocab.rv_required_cap] + [RuntimeVocab.rv_capability_allowed] composed with
          the same abstract [Hash]. This is, StepResult-for-StepResult, the atom the deployed
          runtime computes (the L2 differential in
          [kore_interp_directive_differential_test.exs] pins Elixir == this OCaml atom).

      (2) It re-discharges the three charter conjuncts over that reference
          ([maintain_charter_runtimevocab_holds]): (A) no-bypass is reused verbatim from
          [Safety] (vocabulary-INDEPENDENT -- about [Gov h]); (B3) denied-does-no-I/O feeds
          THIS reference's decision to the ask's governance check and concludes, from
          [Safety.denied_ask_performs_no_io], that the ask's trace performs no I/O after it
          (GAP-11650); (B1) every effectful ask is decided and (B2) default-deny are
          immediate over the total [rv_interp_directive]; (C) enactment (the fold) reproduces
          the reference exactly.

      (3) It proves [enum_ref_step_equiv_runtimevocab]: the legacy enum [ref_step] and this
          runtime-faithful reference decide IDENTICALLY -- same StepOk/StepDenied, same
          advanced SHA hash, same denied capability (under the spelling bridge [cap_to_string])
          -- for EVERY directive the enum represents and EVERY trust level and declared set,
          with EXACTLY ONE exception: [mcp_call]. That single divergence is pinned by
          [enum_ref_step_mcp_is_the_sole_divergence] (the enum collapses [mcp_call] into
          [machine.call], which sits in the Tested baseline, so it ALLOWS; the runtime maps
          [mcp_call] to its own [mcp] capability, which is NOT in the baseline, so it DENIES --
          the runtime is correct, ruled by the founder 2026-09-26).

    Net: the maintain charter now holds over the SAME string vocabulary the runtime ships,
    and the enum reference is proven decision-identical to it everywhere it has coverage, with
    the [mcp_call] divergence + the enum-absent directive families as the explicit, machine-
    checked boundary. Axiom-free (only the whitelisted [EqAxiom] flows in via [gov_safe]). *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import Safety.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import TrustSpecParam.
From MashinGov Require Import InterpreterSpec.
From MashinGov Require Import RuntimeVocab.
From MashinGov Require Import MaintainCharter.

From Coq Require Import List.
From Coq Require Import String.
Import ListNotations.
Open Scope string_scope.

(* ================================================================= *)
(* The spelling bridge: enum capability -> the runtime STRING it is.   *)
(* ================================================================= *)

(** Each legacy enum capability names exactly ONE runtime capability string. This
    is the same correspondence [governance_kernel.ml]'s [string_of_capability]
    exposes at the extraction boundary, lifted into Coq so it can carry a proof.
    The strings are the ones [RuntimeVocab.rv_required_cap] produces and
    [MashinCore.Kore] ships (model / network.http / filesystem / database /
    memory / call / shell / network.websocket). CHANGE WITH the enum. *)
Definition cap_to_string (c : Capability) : string :=
  match c with
  | CapComputeLLMReason => "model"
  | CapNetHTTP          => "network.http"
  | CapFS               => "filesystem"
  | CapDB               => "database"
  | CapMemory           => "memory"
  | CapMachineCall      => "call"
  | CapComputeExec      => "shell"
  | CapNetWebSocket     => "network.websocket"
  end.

(* ================================================================= *)
(* Bridge lemmas: enum decisions = RuntimeVocab decisions.             *)
(* ================================================================= *)

(** On the enum image, hierarchical subsumption COLLAPSES to equality: no
    enum-image string is a proper dotted/slashed prefix of another (they are
    single tokens or the two disjoint [network.*] leaves), so [subsumes]
    between two enum strings is exactly [cap_eqb] between their preimages.
    64 concrete cases, each decided by computation. *)
Lemma cap_eqb_is_subsumes :
  forall c d : Capability,
    cap_eqb c d = RuntimeVocab.subsumes (cap_to_string d) (cap_to_string c).
Proof. intros c d; destruct c; destruct d; reflexivity. Qed.

(** Set membership bridges: exact-membership over enum caps equals hierarchy-
    aware grant over the mapped strings. Induction on the list, closing each
    cons with [cap_eqb_is_subsumes]. *)
Lemma cap_in_list_is_granted :
  forall (c : Capability) (l : list Capability),
    cap_in_list c l
      = existsb (fun s => RuntimeVocab.subsumes s (cap_to_string c)) (map cap_to_string l).
Proof.
  intros c l. induction l as [| x rest IH]; simpl.
  - reflexivity.
  - rewrite <- cap_eqb_is_subsumes. destruct (cap_eqb c x) eqn:E; simpl.
    + reflexivity.
    + exact IH.
Qed.

(** The runtime baselines are the mapped enum baselines: declaring the same
    capabilities, spelled the runtime way. Both by computation. *)
Lemma rv_untrusted_is_mapped_enum :
  RuntimeVocab.untrusted_caps = map cap_to_string TrustSpec.untrusted_caps.
Proof. reflexivity. Qed.

Lemma rv_tested_is_mapped_enum :
  RuntimeVocab.tested_caps = map cap_to_string TrustSpec.tested_caps.
Proof. reflexivity. Qed.

(** THE capability-decision bridge: for every trust level, capability, and
    declared set, the enum's [capability_allowed] and the runtime's
    [rv_capability_allowed] on the mapped spelling return the SAME bit. *)
Lemma capability_allowed_bridge :
  forall (tl : TrustLevel) (c : Capability) (declared : list Capability),
    TrustSpec.capability_allowed tl c declared
      = RuntimeVocab.rv_capability_allowed tl (cap_to_string c) (map cap_to_string declared).
Proof.
  intros tl c declared.
  unfold TrustSpec.capability_allowed, RuntimeVocab.rv_capability_allowed,
         capability_allowed_h, RuntimeVocab.rv_cap_granted, cap_granted.
  destruct tl.
  - (* Untrusted: baseline set, declared ignored *)
    rewrite rv_untrusted_is_mapped_enum.
    apply (cap_in_list_is_granted c TrustSpec.untrusted_caps).
  - (* Tested: baseline set, declared ignored *)
    rewrite rv_tested_is_mapped_enum.
    apply (cap_in_list_is_granted c TrustSpec.tested_caps).
  - (* Evaluated: declared set *)
    apply (cap_in_list_is_granted c declared).
  - (* Reviewed: declared set *)
    apply (cap_in_list_is_granted c declared).
  - (* Stdlib: always true *)
    reflexivity.
  - (* System: always true *)
    reflexivity.
Qed.

(** The required-capability bridge, for every directive the enum represents
    EXCEPT [mcp_call]: the enum's required capability, spelled the runtime way,
    is exactly the runtime's required capability for the directive's tag; and
    observability directives require none on both sides.

    [mcp_call] is the sole exclusion: the enum maps [MCPCall] to [CapMachineCall]
    ("call"), while the runtime maps the [mcp_call] tag to its own "mcp" -- the
    collapse the enum could not avoid without a new constructor. *)
Lemma required_cap_bridge :
  forall (R : Type) (d : DirectiveE R),
    directive_tag d <> "mcp_call" ->
    match capability_for_directive d with
    | None => RuntimeVocab.rv_required_cap (directive_tag d) = None
    | Some c => RuntimeVocab.rv_required_cap (directive_tag d) = Some (cap_to_string c)
    end.
Proof.
  intros R d Hne.
  destruct d; simpl; try reflexivity.
  (* Only MCPCall remains, and its tag is "mcp_call", contradicting Hne. *)
  exfalso. apply Hne. reflexivity.
Qed.

(* ================================================================= *)
(* The runtime-faithful reference step (over the STRING vocabulary).   *)
(* ================================================================= *)

Section RuntimeVocabReference.

  (** The base I/O handler and the abstract hash, exactly as in [MaintainCharter]. *)
  Variable h : base_handler.
  Variable Hash : Type.
  Variable compute_hash : string -> Hash -> Hash.

  (** The interpreter state over the STRING vocabulary: declared capabilities are
      runtime capability strings (network.http, memory, ...), not enum constructors.
      This is the state [MashinCore.Kore] threads. *)
  Record RVInterpState := mk_rv_state {
    rvs_trust    : TrustLevel;
    rvs_declared : list string;
    rvs_prev     : Hash;
  }.

  (** Denial reason over the string vocabulary: the capability is a runtime string,
      or the tag is one the kernel does not know (kore-unknown-directive-fail-closed:1:
      the kernel is total, an unknown tag is denied rather than read as "no capability"). *)
  Inductive RVDenial :=
    | RVCapabilityDenied (cap : string) (trust : TrustLevel)
    | RVUnknownDirective (tag : string).

  Inductive RVStepResult :=
    | RVStepOk (new_hash : Hash) (state' : RVInterpState)
    | RVStepDenied (reason : RVDenial).

  (** [rv_interp_directive]: the runtime-faithful atom. Map the directive tag to
      its required capability via [RuntimeVocab.rv_required_cap]; on a needed
      capability, check [RuntimeVocab.rv_capability_allowed] and, on ALLOW, advance
      the hash chain by one step over the tag; on DENY, halt with the capability +
      trust; a tag needing no capability (observability / suspension) passes the
      hash through unchanged. StepResult-for-StepResult identical to
      [Kore.interp_directive_fallback/4] and [governance_stubs.interp_directive_cb]. *)
  Definition rv_interp_directive (tag : string) (st : RVInterpState) : RVStepResult :=
    match RuntimeVocab.rv_tag_verdict tag with
    | RuntimeVocab.TagNoCapability => RVStepOk (rvs_prev st) st
    | RuntimeVocab.TagUnknown => RVStepDenied (RVUnknownDirective tag)
    | RuntimeVocab.TagRequires cap =>
        if RuntimeVocab.rv_capability_allowed (rvs_trust st) cap (rvs_declared st)
        then let nh := compute_hash tag (rvs_prev st) in
             RVStepOk nh (mk_rv_state (rvs_trust st) (rvs_declared st) nh)
        else RVStepDenied (RVCapabilityDenied cap (rvs_trust st))
    end.

  (** The reference decision fold: thread state through the stream, short-circuit
      fail-closed on the first denial. The runtime-faithful analogue of
      [InterpreterSpec.interp_directives]. *)
  Fixpoint rv_interp_directives (tags : list string) (st : RVInterpState)
    : RVStepResult :=
    match tags with
    | nil => RVStepOk (rvs_prev st) st
    | tag :: rest =>
        match rv_interp_directive tag st with
        | RVStepOk _ st' => rv_interp_directives rest st'
        | RVStepDenied r => RVStepDenied r
        end
    end.

  (** A reified single step over the string vocabulary, and its enactment fold --
      the runtime-loop shape from [MaintainCharter], instantiated at the runtime
      reference. *)
  Definition RVStep : Type := string -> RVInterpState -> RVStepResult.

  Fixpoint rv_enact_fold (step : RVStep) (tags : list string) (st : RVInterpState)
    : RVStepResult :=
    match tags with
    | nil => RVStepOk (rvs_prev st) st
    | tag :: rest =>
        match step tag st with
        | RVStepOk _ st' => rv_enact_fold step rest st'
        | RVStepDenied r => RVStepDenied r
        end
    end.

  (* --- Fold behaviour (fail-closed at the fold level) --- *)

  Lemma rv_enact_fold_cons_ok :
    forall step tag rest st nh st',
      step tag st = RVStepOk nh st' ->
      rv_enact_fold step (tag :: rest) st = rv_enact_fold step rest st'.
  Proof. intros step tag rest st nh st' Hstep. simpl. rewrite Hstep. reflexivity. Qed.

  Theorem rv_enact_denied_halts :
    forall step tag rest st r,
      step tag st = RVStepDenied r ->
      rv_enact_fold step (tag :: rest) st = RVStepDenied r.
  Proof. intros step tag rest st r Hstep. simpl. rewrite Hstep. reflexivity. Qed.

  (** (C) Faithfulness over the runtime reference: enacting the reified
      runtime step over any stream reproduces the runtime reference fold. *)
  Theorem rv_enact_fold_faithful :
    forall tags st,
      rv_enact_fold rv_interp_directive tags st = rv_interp_directives tags st.
  Proof.
    induction tags as [| tag rest IH]; intros st.
    - reflexivity.
    - simpl. destruct (rv_interp_directive tag st) eqn:E.
      + rewrite IH. reflexivity.
      + reflexivity.
  Qed.

  (* --- Fail-closed, over the runtime reference --- *)

  (** (B1) Every ask is DECIDED -- StepOk or StepDenied, no stuck third path.
      Total by construction (the match is exhaustive). *)
  Theorem rv_every_ask_decided :
    forall tag st,
      (exists nh st', rv_interp_directive tag st = RVStepOk nh st') \/
      (exists r, rv_interp_directive tag st = RVStepDenied r).
  Proof.
    intros tag st. unfold rv_interp_directive.
    destruct (RuntimeVocab.rv_tag_verdict tag) as [cap| |].
    - destruct (RuntimeVocab.rv_capability_allowed (rvs_trust st) cap (rvs_declared st)).
      + left. eexists. eexists. reflexivity.
      + right. eexists. reflexivity.
    - left. eexists. eexists. reflexivity.
    - right. eexists. reflexivity.
  Qed.

  (** (B2) Default-deny: an ask whose required capability is not granted at the
      trust level is DENIED. *)
  Theorem rv_default_deny :
    forall tag st cap,
      RuntimeVocab.rv_required_cap tag = Some cap ->
      RuntimeVocab.rv_capability_allowed (rvs_trust st) cap (rvs_declared st) = false ->
      exists r, rv_interp_directive tag st = RVStepDenied r.
  Proof.
    intros tag st cap Hreq Hden. unfold rv_interp_directive.
    rewrite (RuntimeVocab.rv_tag_verdict_required tag cap Hreq), Hden.
    eexists. reflexivity.
  Qed.

  (** (B4) Fail-closed on the UNKNOWN (kore-unknown-directive-fail-closed:1): a tag
      the kernel does not know is denied, naming the tag, at every trust level and
      for every declared set. Before this, it passed through as "no capability". *)
  Theorem rv_unknown_directive_denied :
    forall tag st,
      RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagUnknown ->
      rv_interp_directive tag st = RVStepDenied (RVUnknownDirective tag).
  Proof. intros tag st H. unfold rv_interp_directive. rewrite H. reflexivity. Qed.

  (** The runtime reference's decision, read as the answer to a governance check. *)
  Definition rv_allows (r : RVStepResult) : bool :=
    match r with
    | RVStepOk _ _ => true
    | RVStepDenied _ => false
    end.

  (** (B3)'s conclusion: an ask [d] whose governance check is answered with the
      deployed atom's decision on [tag] at [st] holds no IO permission and performs no
      IO event on its governed trace after that answer. [d] ranges over every ask the
      decision gates; the ask whose own tag is [tag] ([directive_tag d = tag]) is one
      instance. Pinned non-vacuous by [rv_charter_b3_conclusion_needs_denial]. *)
  Definition rv_charter_b3_conclusion R (d : DirectiveE R) (tag : string)
      (st : RVInterpState) : Prop :=
    answered_ask_performs_no_io h d (rv_allows (rv_interp_directive tag st)).

  (** (B3) A denied ask performs NO I/O: the decision is a denial, so the ask's
      governed trace performs no I/O after it ([Safety.denied_ask_performs_no_io]).
      Before GAP-11650 this concluded [gov_safe R false ITree.spin], which holds for
      every ask. *)
  Theorem rv_denied_no_io :
    forall R (d : DirectiveE R) (tag : string) (st : RVInterpState) r,
      rv_interp_directive tag st = RVStepDenied r ->
      rv_charter_b3_conclusion R d tag st.
  Proof.
    intros R d tag st r Hr. unfold rv_charter_b3_conclusion.
    rewrite Hr. apply denied_ask_performs_no_io.
  Qed.

  (** GOVERNED PERCEPTION (step 5a, 2026-10-05): the inbound admission request is
      NOT an effect ask. Fed to the runtime-faithful reference step it passes
      through with the hash unchanged, exactly as the suspension directive does,
      because [RuntimeVocab.rv_required_cap] answers None for it BY NAME. Its
      decision is [RuntimeVocab.rv_admit_sense] (total and default-deny there),
      and its ledger row is the sense event the trace carries ([TE_Sense]); the
      effect charter neither decides nor records it, and this pin keeps that
      boundary explicit on the charter's own reference. *)
  Theorem rv_sense_admit_passes_through :
    forall st,
      rv_interp_directive Directives.admission_request_tag st
        = RVStepOk (rvs_prev st) st.
  Proof. intros st. unfold rv_interp_directive. reflexivity. Qed.

  (* ================================================================= *)
  (* The maintain charter, over the DEPLOYED string vocabulary.          *)
  (* ================================================================= *)

  (** The charter, its three conjuncts carried over the runtime-faithful
      reference. (A) is vocabulary-independent and discharged by the
      same [Safety] theorems the enum charter uses; (B1)/(B2) are immediate over
      the total [rv_interp_directive]; (C) is [rv_enact_fold_faithful]. *)
  Definition maintain_charter_runtimevocab : Prop :=
    (* (A) no bypass: every executor program's governed interpretation is gov_safe. *)
    (forall R (t : itree DirectiveE R),
        @gov_safe R false (interp (Gov h) t))
    /\
    (* (B) no unanswered ask takes effect (fail-closed), in three parts. *)
    ( (forall tag st,
          (exists nh st', rv_interp_directive tag st = RVStepOk nh st') \/
          (exists r, rv_interp_directive tag st = RVStepDenied r))
      /\
      (forall tag st cap,
          RuntimeVocab.rv_required_cap tag = Some cap ->
          RuntimeVocab.rv_capability_allowed (rvs_trust st) cap (rvs_declared st) = false ->
          exists r, rv_interp_directive tag st = RVStepDenied r)
      /\
      (* (B3) a denied ask performs no I/O on its governed trace. *)
      (forall R (d : DirectiveE R) (tag : string) (st : RVInterpState) r,
          rv_interp_directive tag st = RVStepDenied r ->
          rv_charter_b3_conclusion R d tag st)
      /\
      (* (B4) the kernel is total: a tag it does not know is denied. *)
      (forall tag st,
          RuntimeVocab.rv_tag_verdict tag = RuntimeVocab.TagUnknown ->
          exists r, rv_interp_directive tag st = RVStepDenied r) )
    /\
    (* (C) enactment (the fold) reproduces the runtime reference exactly. *)
    (forall tags st,
        rv_enact_fold rv_interp_directive tags st = rv_interp_directives tags st).

  Theorem maintain_charter_runtimevocab_holds : maintain_charter_runtimevocab.
  Proof.
    unfold maintain_charter_runtimevocab.
    refine (conj _ (conj (conj _ (conj _ (conj _ _))) _)).
    - intros R t. apply governed_interp_safe_false.
    - intros tag st. apply rv_every_ask_decided.
    - intros tag st cap Hreq Hden. apply (rv_default_deny tag st cap Hreq Hden).
    - intros R d tag st r Hr. apply (rv_denied_no_io R d tag st r Hr).
    - intros tag st Hu. eexists. apply (rv_unknown_directive_denied tag st Hu).
    - intros tags st. apply rv_enact_fold_faithful.
  Qed.

  (* ================================================================= *)
  (* Equivalence: the enum ref_step and the runtime reference agree.     *)
  (* ================================================================= *)

  (** The correspondence between an enum [StepResult] and a runtime [RVStepResult]:
      both allow with the SAME advanced hash, or both deny the SAME capability
      (under the [cap_to_string] spelling) at the same trust. *)
  Definition result_corresponds
    (er : InterpreterSpec.StepResult Hash) (rr : RVStepResult) : Prop :=
    match er, rr with
    | InterpreterSpec.StepOk _ nh1 _, RVStepOk nh2 _ => nh1 = nh2
    | InterpreterSpec.StepDenied _ (InterpreterSpec.CapabilityDenied c tl),
      RVStepDenied (RVCapabilityDenied s tl') => s = cap_to_string c /\ tl = tl'
    | _, _ => False
    end.

  (** THE equivalence lemma (GAP-5240): MaintainCharter's legacy enum [ref_step]
      and the runtime-faithful reference decide IDENTICALLY -- same StepOk/StepDenied,
      same advanced SHA hash on allow, same denied capability-string + trust on deny --
      for EVERY directive the enum represents, EVERY trust level, and EVERY declared
      set (spelled across by [cap_to_string]), with the SOLE exception of [mcp_call].

      This is the machine-checked binding that lets the maintain charter's faithfulness
      rest on the deployed vocabulary: on its whole domain the enum reference IS the
      runtime reference. *)
  Theorem enum_ref_step_equiv_runtimevocab :
    forall (R : Type) (d : DirectiveE R) (tl : TrustLevel)
           (declared : list Capability) (prev : Hash),
      directive_tag d <> "mcp_call" ->
      result_corresponds
        (@InterpreterSpec.interp_directive Hash compute_hash R d
           (InterpreterSpec.mk_interp_state Hash tl declared prev))
        (rv_interp_directive (directive_tag d)
           (mk_rv_state tl (map cap_to_string declared) prev)).
  Proof.
    intros R d tl declared prev Hne.
    (* The enum required cap vs the runtime THREE-WAY verdict: every tag the enum can
       produce is KNOWN to the kernel (never TagUnknown), effectful constructors require
       the bridged capability, observability constructors require none. *)
    assert (Hver :
      RuntimeVocab.rv_tag_verdict (directive_tag d) =
        match capability_for_directive d with
        | Some c => RuntimeVocab.TagRequires (cap_to_string c)
        | None => RuntimeVocab.TagNoCapability
        end).
    { destruct d; try (exfalso; apply Hne; reflexivity); reflexivity. }
    unfold result_corresponds, InterpreterSpec.interp_directive, rv_interp_directive.
    rewrite Hver.
    destruct (capability_for_directive d) as [c|] eqn:Hcap.
    - (* effectful directive: both branches gated by the SAME allow bit *)
      simpl.
      rewrite (capability_allowed_bridge tl c declared).
      destruct (RuntimeVocab.rv_capability_allowed tl (cap_to_string c) (map cap_to_string declared)).
      + (* allowed: same advanced hash over the same tag *)
        reflexivity.
      + (* denied: same capability string + trust *)
        split; reflexivity.
    - (* observability directive: no capability on either side; both StepOk, hash unchanged *)
      reflexivity.
  Qed.

  (** The SOLE divergence, pinned (GAP-5240, ruled by the founder 2026-09-26): at
      Tested trust the enum [ref_step] ALLOWS [mcp_call] (because it collapses
      [MCPCall] into [CapMachineCall] = "call", which is in the Tested baseline),
      while the runtime reference DENIES it (because [mcp_call] maps to its own
      "mcp", which is NOT in the baseline). The runtime is correct: mcp is not a
      machine call. This is exactly the fork the L2 characterization test executes. *)
  Theorem enum_ref_step_mcp_is_the_sole_divergence :
    forall (p : MCPCallParams) (declared : list Capability) (prev : Hash),
      (* enum ALLOWS mcp_call at Tested *)
      (exists nh st',
         @InterpreterSpec.interp_directive Hash compute_hash CallMachineResult
           (MCPCall p) (InterpreterSpec.mk_interp_state Hash Tested declared prev)
           = InterpreterSpec.StepOk Hash nh st')
      /\
      (* runtime DENIES mcp_call at Tested, naming "mcp" *)
      rv_interp_directive (directive_tag (MCPCall p))
        (mk_rv_state Tested (map cap_to_string declared) prev)
        = RVStepDenied (RVCapabilityDenied "mcp" Tested).
  Proof.
    intros p declared prev. split.
    - simpl. eexists. eexists. reflexivity.
    - reflexivity.
  Qed.

End RuntimeVocabReference.

(** (B3) is not vacuous over the deployed vocabulary (GAP-11650): for a tag the atom
    allows (["record_step"], the observability directive's own tag) and a handler that
    performs IO, the conclusion FAILS. The charter's (B3) holds only by its denial
    hypothesis. *)
Theorem rv_charter_b3_conclusion_needs_denial :
  forall (Hash : Type) (compute_hash : string -> Hash -> Hash)
         (st : RVInterpState Hash) (p : RecordStepParams),
    ~ rv_charter_b3_conclusion one_io_handler Hash compute_hash unit
        (RecordStep p) (directive_tag (RecordStep p)) st.
Proof.
  intros Hash compute_hash st p. unfold rv_charter_b3_conclusion. cbn.
  apply allowed_ask_performs_io.
Qed.
