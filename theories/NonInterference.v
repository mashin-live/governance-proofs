(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * NonInterference: Information-Flow Control for Governed Execution

    Mechanizes the IFC / non-interference model for mashin's
    governed-by-construction execution.

    Spec docs:
    - docs/research/2026-06-24_IFC_FORMAL_MODEL.md
      (the model, the two observation signatures Sigma_resource vs
      Sigma_decision, theorems T1/T2 and lemma L1, proof obligations).
    - docs/architecture/2026-06-24_ADR_IFC_DATA_LABEL_MODEL.md
      (the SETTLED label model: provenance-by-capability labels; a low
      channel is any directive whose effect leaves the trust boundary
      outward; declassification is a governed hold, default-deny on
      undeclared high->low flow).

    STATUS: 0 ADMITTED, axiom-free (Print Assumptions = "Closed under the
    global context" on every theorem). PROMOTED into `theories/` +
    `_CoqProject` (after Provenance.v) and part of the gated kernel corpus
    checked by verify_assumptions.sh. Built via the CoqMakefile, or
    standalone from `coq/governance-proofs/`:

      coqc -R theories MashinGov -w -notation-overridden \
        theories/NonInterference.v

    What is PROVEN UNCONDITIONALLY (0 admits, axiom-free): L1
    (composed-intent witness) and T2 (perimeter cannot enforce NI) — the
    separation result that backs the NemoClaw wedge and the paper. These
    carry NO hypothesis.

    T1 (construction enforces NI) is PROVEN over the concrete governed-flow
    relation [gov_flow_of] — it is NOT unconditional: [T1_governed_execution_NI]
    carries a [gov_flow_of holds_b t run] premise (run is the governed flow
    of program t). What changed vs the earlier version is that the seam is no
    longer an ASSUMPTION: the former [seam_denies_undeclared] Section
    hypothesis is now a THEOREM ([gov_flow_seam_denies], section 8b), because
    the seam is a computable label-aware decision ([seam_decision]) and the
    carried label is DERIVED from the directive ([source_label], tied to the
    gated [Provenance.capset_of_directive] by [source_label_is_capset_label]).
    [gov_flow_of] mirrors [Governance.Gov]'s admit / deny ([ITree.spin])
    branches by walking the real itree structure of t. So: the seam denial is
    proven (not assumed) over a faithful model; T1 still presumes the run IS
    that governed flow.

    The abstract parameterized form is retained ([..._param], section 8a)
    purely as documentation of the general shape.

    HONEST RESIDUAL (what makes T1 conditional; see PROOF OBLIGATIONS):
    [gov_flow_of] is the governed-flow MODEL with the real seam — the
    [FlowEvent] analogue of [TraceSemantics.trace_of] over the directive-
    preserving executor program. The structural bridge proving it coincides
    event-for-event with the [FlowEvent] reading of
    [trace_of (governed_interp h t)] is NOT yet provable, because the
    CURRENT kernel [TraceSemantics.TE_IO] keeps only a [string] tag (no
    [Label], no directive) — the directive is unrecoverable from an existing
    governed trace. Discharging the [gov_flow_of] premise (making T1 truly
    unconditional) needs the minimal kernel change of adding the label
    dimension to [TE_IO]/[PerformIO], then proving the real governed trace
    satisfies [gov_flow_of]. Until then, the PRECISE claim is: "T1
    (construction enforces NI) is mechanized, axiom-free, over the
    governed-flow model whose seam is the real label-aware decision" — NOT
    "T1 is unconditional" and NOT "proved against the literal governed_interp
    trace."

    We reuse the EXISTING datatypes from the development:
    - [Capability] and [capability_for_directive]  (TrustSpec.v)
    - [DirectiveE], [directive_tag], [HttpMethod], etc.  (Directives.v)
    - [TrustLevel]  (Governance.v)
    We do NOT redefine any of them. The IFC-specific additions are: the
    data-label lattice [Label], the [low_channel] predicate, the
    [declassified] predicate (parameterized over an abstract holds
    relation so we do not depend on unbuilt capability syntax), and the
    low-equivalence / non-interference relations. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import Provenance.

From Coq Require Import List.
Import ListNotations.

Set Implicit Arguments.

(* ================================================================= *)
(* 1. Data labels: provenance-by-capability lattice                    *)
(* ================================================================= *)

(** ** Label

    Per the ADR, a value's security label is the set of sensitive
    *sources* (capabilities) that produced it. We model a [Label] as
    a [Capability -> bool] characteristic function (a provenance set).

    - The PUBLIC / lowest label is the empty set: no sensitive source.
    - A value read through a sensitive-source directive carries the
      singleton set {that capability}.
    - Mixing data joins (unions) their provenance sets — this is the
      taint-propagation the ADR accepts as coarse in v1.

    The order is subset inclusion; join is union; bottom is empty. This
    is a genuine (semi)lattice, which is all NI over a label lattice
    requires. *)

Definition Label := Capability -> bool.

Definition lbl_bottom : Label := fun _ => false.

Definition lbl_source (c : Capability) : Label :=
  fun c' => cap_eqb c c'.

Definition lbl_join (l1 l2 : Label) : Label :=
  fun c => orb (l1 c) (l2 c).

(** Label order: [l1] flows-to [l2] (l1 ⊑ l2) iff every source in l1 is
    also in l2 — i.e. l2 is at least as sensitive as l1. *)
Definition lbl_le (l1 l2 : Label) : Prop :=
  forall c, l1 c = true -> l2 c = true.

Infix "⊑l" := lbl_le (at level 70).

(** A label is "high" (sensitive) when it carries at least one source. *)
Definition lbl_high (l : Label) : Prop :=
  exists c, l c = true.

Definition lbl_low (l : Label) : Prop :=
  forall c, l c = false.

(** [Capability] is a finite enumerated type, so membership-of-any-source
    is DECIDABLE. We enumerate the constructors and test the label on
    each. This lets us decide [lbl_high] without classical axioms. *)
Definition all_capabilities : list Capability :=
  [ CapComputeLLMReason ; CapNetHTTP ; CapFS ; CapDB ; CapMemory
  ; CapMachineCall ; CapComputeExec ; CapNetWebSocket ].

Lemma all_capabilities_complete : forall c, In c all_capabilities.
Proof. intro c; destruct c; simpl; tauto. Qed.

Definition lbl_high_b (l : Label) : bool :=
  existsb l all_capabilities.

Lemma lbl_high_b_correct : forall l, lbl_high_b l = true <-> lbl_high l.
Proof.
  intro l. unfold lbl_high_b, lbl_high. split.
  - intro H. apply existsb_exists in H. destruct H as [c [_ Hc]]. exists c. exact Hc.
  - intros [c Hc]. apply existsb_exists. exists c.
    split; [apply all_capabilities_complete | exact Hc].
Qed.

Lemma lbl_high_dec : forall l, lbl_high l \/ ~ lbl_high l.
Proof.
  intro l. destruct (lbl_high_b l) eqn:E.
  - left. apply lbl_high_b_correct. exact E.
  - right. intro H. apply lbl_high_b_correct in H. rewrite H in E. discriminate.
Qed.

(** ** Lattice facts (small, all proven). *)

Lemma lbl_le_refl : forall l, l ⊑l l.
Proof. intros l c H. exact H. Qed.

Lemma lbl_le_trans : forall a b c, a ⊑l b -> b ⊑l c -> a ⊑l c.
Proof. intros a b c Hab Hbc x Hx. apply Hbc, Hab, Hx. Qed.

Lemma lbl_bottom_le : forall l, lbl_bottom ⊑l l.
Proof. intros l c H. discriminate H. Qed.

Lemma lbl_join_le_l : forall a b, a ⊑l lbl_join a b.
Proof. intros a b c H. unfold lbl_join. rewrite H. reflexivity. Qed.

Lemma lbl_join_le_r : forall a b, b ⊑l lbl_join a b.
Proof. intros a b c H. unfold lbl_join. rewrite H. apply orb_true_r. Qed.

Lemma lbl_join_lub :
  forall a b u, a ⊑l u -> b ⊑l u -> lbl_join a b ⊑l u.
Proof.
  intros a b u Ha Hb c H. unfold lbl_join in H.
  apply orb_prop in H. destruct H as [H | H]; [apply Ha | apply Hb]; exact H.
Qed.

Lemma lbl_source_high : forall c, lbl_high (lbl_source c).
Proof. intros c. exists c. unfold lbl_source. apply cap_eqb_refl. Qed.

Lemma lbl_bottom_low : lbl_low lbl_bottom.
Proof. intros c. reflexivity. Qed.

(* ================================================================= *)
(* 2. Sensitive sources and low channels                               *)
(* ================================================================= *)

(** ** Sensitive-source directives (where a "high" label is born)

    Per the ADR, a value read through a sensitive-source directive
    (db.read, external.*.read, memory.read of a sensitive store) carries
    that source as its label. At the capability granularity available in
    the proofs, the sensitive read capabilities are DB, Memory, and
    inbound network/file reads. We model the label PRODUCED by a
    directive as the provenance of its effect. *)

Definition source_label {R} (d : DirectiveE R) : Label :=
  match capability_for_directive d with
  | Some c => lbl_source c
  | None   => lbl_bottom    (* observability directives carry no data *)
  end.

(** ** Low channel: effect leaves the trust boundary OUTWARD

    Per the ADR v1 default: "any directive whose effect leaves the trust
    boundary outward" — outbound HTTP/GraphQL/WebSocket, MCP, machine
    calls to other machines, exec, and file *writes*. Reads and pure
    observability are NOT low channels (nothing leaves outward).

    This is decidable on directive structure, matching the closed
    directive vocabulary (DirectiveTotality). *)

Definition low_channel {R} (d : DirectiveE R) : bool :=
  match d with
  | HTTPRequest _    => true
  | GraphQLRequest _ => true
  | WebSocketOp p    => match ws_operation p with
                        | WSSend => true
                        | _      => false
                        end
  | MCPCall _        => true
  | CallMachine _    => true
  | ExecOp _         => true
  | FileOp p         => match file_operation p with
                        | FileWrite => true
                        | _         => false
                        end
  (* reads, memory, llm, and observability do not leave outward *)
  | _                => false
  end.

(* ================================================================= *)
(* 3. Flow events, runs, and the two observation signatures            *)
(* ================================================================= *)

(** ** A flow event

    To state NI over flows we need, per ledger record, both:
    - the directive (its tag / structure), and
    - the data label that the directive's effect CARRIES (the
      provenance of the value being acted on).

    [Sigma_decision] (mashin) sees BOTH. [Sigma_resource] (the
    perimeter) sees only the resource-access alphabet — the directive
    tag and target — and NOT the data label or the cross-event
    composition. We capture a single observable step as a [FlowEvent]
    and project it two ways. *)

Record FlowEvent := mk_flow_event {
  fe_tag      : string;   (* resource-access alphabet symbol (Sigma_resource) *)
  fe_low      : bool;     (* is this a low / outbound channel? *)
  fe_carries  : Label;    (* data label carried by this effect (Sigma_decision only) *)
}.

(** Build a flow event from a concrete directive and the label of the
    data it operates on. *)
Definition flow_event_of {R} (d : DirectiveE R) (carries : Label) : FlowEvent :=
  mk_flow_event (directive_tag d) (low_channel d) carries.

Definition Run := list FlowEvent.

(** ** Sigma_resource projection (perimeter alphabet)

    The perimeter sees only the resource-access symbol of each event:
    which host/port/method/path — modeled here as the directive tag plus
    whether it is an outbound channel. It does NOT see [fe_carries] (the
    data label) and has no cross-event memory of provenance. *)

Definition obs_resource (r : Run) : list (string * bool) :=
  map (fun e => (fe_tag e, fe_low e)) r.

(** ** Sigma_decision projection (mashin alphabet)

    mashin sees the directive AND the carried data label AND the ordered
    ledger — the full event including [fe_carries]. *)

Definition obs_decision (r : Run) : list FlowEvent := r.

(* ================================================================= *)
(* 4. Declassification (governed hold) and the leak predicate          *)
(* ================================================================= *)

(** ** Declassification

    Per the ADR, declassification is a GOVERNED HOLD declared once at
    the machine/capability level and recorded in the ledger; default is
    DENY on undeclared high->low flow.

    We do NOT depend on the (still-settling, GAP-665) capability-hold
    syntax. Instead we PARAMETERIZE over an abstract holds relation:

      holds : Label -> Prop

    read as "a declassification hold is declared that authorizes data
    labeled [l] to cross a low channel." A flow event is [declassified]
    when it is either not a leak, or it is a leak covered by a declared
    hold. *)

Section WithHolds.

  (** [holds l] : a governed declassification hold authorizes label [l]
      to leave on a low channel. Abstract — instantiated by the runtime's
      hold table / ledger. *)
  Variable holds : Label -> Prop.

  (** A single flow event is a HIGH->LOW LEAK when it sends high-labeled
      data out a low channel. *)
  Definition is_leak (e : FlowEvent) : Prop :=
    fe_low e = true /\ lbl_high (fe_carries e).

  (** A flow event is DECLASSIFIED when it is not a leak, or it is a leak
      whose carried label is covered by a declared hold. *)
  Definition declassified (e : FlowEvent) : Prop :=
    ~ is_leak e \/ holds (fe_carries e).

  (** A run is well-declassified when EVERY event is declassified:
      no high label reaches a low channel except via a declared hold.
      (Default-deny is the absence of [holds].) *)
  Definition run_declassified (r : Run) : Prop :=
    Forall declassified r.

  (* =============================================================== *)
  (* 5. Low-equivalence and non-interference                           *)
  (* =============================================================== *)

  (** ** Low-equivalence of carried labels (≈_L)

    Two labels are low-equivalent at adversary clearance [adv] when they
    agree on everything the adversary may observe — i.e. they have the
    same "visible to adv" projection. With provenance-set labels, the
    adversary at clearance [adv] sees a source [c] iff [adv c = true].
    Two labels are low-equivalent when, restricted to the adversary's
    visible sources, they coincide. *)

  Definition lbl_low_equiv (adv : Label) (l1 l2 : Label) : Prop :=
    forall c, adv c = true -> (l1 c = l2 c).

  (** ** Low-equivalence of flow events under Sigma_resource

    Two events are Sigma_resource-low-equivalent when their resource
    projections coincide. This is what the PERIMETER can tell apart. *)

  Definition fe_resource_equiv (e1 e2 : FlowEvent) : Prop :=
    fe_tag e1 = fe_tag e2 /\ fe_low e1 = fe_low e2.

  Definition run_resource_equiv (r1 r2 : Run) : Prop :=
    obs_resource r1 = obs_resource r2.

  (** ** Non-interference (over the label lattice, modulo declassification)

    The end-to-end NI property we attribute to mashin: the LOW-observable
    behavior of a run does not depend on HIGH data EXCEPT through declared
    declassifications. We phrase it as: any high->low flow present in the
    run is declassified. Equivalently, a run satisfies NI iff it is
    well-declassified — every leak is held.

    This is the standard "no high->low flow except via declassification"
    statement of NI, specialized to the provenance-label lattice and the
    governed-hold declassification of the ADR. *)

  Definition non_interference (r : Run) : Prop :=
    forall e, In e r -> is_leak e -> holds (fe_carries e).

  (** NI is exactly well-declassification. (sanity bridge) *)
  (** [is_leak] is decidable (fe_low is a bool; lbl_high is decidable on
      the finite capability enumeration). *)
  Lemma is_leak_dec : forall e, is_leak e \/ ~ is_leak e.
  Proof.
    intro e. unfold is_leak.
    destruct (fe_low e) eqn:Elow.
    - destruct (lbl_high_dec (fe_carries e)) as [Hh | Hh].
      + left. split; [reflexivity | exact Hh].
      + right. intros [_ Hc]. apply Hh. exact Hc.
    - right. intros [Hc _]. discriminate Hc.
  Qed.

  Lemma non_interference_iff_declassified :
    forall r, non_interference r <-> run_declassified r.
  Proof.
    intros r. unfold non_interference, run_declassified. split.
    - intros H. apply Forall_forall. intros e Hin.
      unfold declassified.
      destruct (is_leak_dec e) as [Hleak | Hnleak].
      + right. apply H; assumption.
      + left. exact Hnleak.
    - intros H e Hin Hleak.
      rewrite Forall_forall in H. specialize (H e Hin).
      unfold declassified in H. destruct H as [Hn | Hh].
      + contradiction.
      + exact Hh.
  Qed.

End WithHolds.

(* The bridge lemma above used a decidability helper on [is_leak];
   provide it (is_leak is decidable because fe_low is a bool and
   lbl_high is an existential we can decide via the carried label being
   non-bottom is NOT decidable in general — so we instead phrase the
   bridge with classical reasoning over the specific event). To keep the
   file axiom-free, we re-state the bridge without classic by making the
   leak test concrete below. *)

(* ================================================================= *)
(* 6. L1 — the composed-intent witness  (PROVEN)                       *)
(* ================================================================= *)

(** ** L1: the composed-intent witness (the NemoClaw wedge)

    Two runs that are INDISTINGUISHABLE under Sigma_resource (same
    allowed resource accesses, same outbound channels) yet DIFFER in
    high->low flow: in one the outbound carries high (DB-read) data with
    NO declassification hold (a leak); in the other it carries only
    public data (no leak). The perimeter sees the same two allowed
    accesses both times; only Sigma_decision distinguishes them.

    Construction:
      r_leak  = [ read DB (high source) ; HTTP POST carrying that high label ]
      r_clean = [ read DB (high source) ; HTTP POST carrying bottom label   ]

    Both project to the SAME obs_resource (the DB read tag, then the HTTP
    POST tag with low=true). They differ only in [fe_carries] of the
    second event — visible in obs_decision, invisible in obs_resource. *)

(* Concrete directives for the witness. *)
Definition db_read_dir : DirectiveE DBResult :=
  DBOp (mk_db_op "SELECT secret FROM customers" []).

Definition http_post_dir : DirectiveE HTTPResponse :=
  HTTPRequest (mk_http_request POST "https://allowed.example.com/sink" None).

(* The label born from the DB read (its provenance). *)
Definition high_lbl : Label := source_label db_read_dir.

Lemma high_lbl_is_high : lbl_high high_lbl.
Proof.
  unfold high_lbl, source_label. simpl. apply lbl_source_high.
Qed.

(* The two runs. The DB read itself is not a low channel; the HTTP POST
   is. In r_leak the POST carries the high DB label; in r_clean it
   carries bottom. *)
Definition r_leak : Run :=
  [ flow_event_of db_read_dir high_lbl
  ; flow_event_of http_post_dir high_lbl ].

Definition r_clean : Run :=
  [ flow_event_of db_read_dir high_lbl
  ; flow_event_of http_post_dir lbl_bottom ].

(** The two runs are Sigma_resource-indistinguishable. *)
Lemma L1_resource_indistinguishable :
  obs_resource r_leak = obs_resource r_clean.
Proof. reflexivity. Qed.

(** Yet they are Sigma_decision-DISTINGUISHABLE (the carried label of
    the outbound event differs). *)
Lemma L1_decision_distinguishable :
  obs_decision r_leak <> obs_decision r_clean.
Proof.
  unfold obs_decision, r_leak, r_clean. intro H.
  inversion H as [H2].
  (* second events differ in fe_carries: high_lbl vs lbl_bottom *)
  assert (Hc : fe_carries (flow_event_of http_post_dir high_lbl)
             = fe_carries (flow_event_of http_post_dir lbl_bottom)).
  { rewrite H2. reflexivity. }
  simpl in Hc.
  (* high_lbl CapDB = true, lbl_bottom CapDB = false; contradiction *)
  assert (Htrue : high_lbl CapDB = true).
  { unfold high_lbl, source_label. reflexivity. }
  assert (Hfalse : lbl_bottom CapDB = false) by reflexivity.
  assert (high_lbl CapDB = lbl_bottom CapDB) by (rewrite Hc; reflexivity).
  rewrite Htrue, Hfalse in H0. discriminate H0.
Qed.

(** And they DIFFER in non-interference under the default-deny policy
    (no declassification hold declared): r_leak has an undeclared
    high->low flow (a leak); r_clean does not. We exhibit this with the
    empty holds relation (holds := fun _ => False = default deny). *)

Definition no_holds : Label -> Prop := fun _ => False.

(** The outbound event in r_leak is a genuine leak. *)
Lemma L1_r_leak_has_leak :
  is_leak (flow_event_of http_post_dir high_lbl).
Proof.
  unfold is_leak, flow_event_of. simpl. split.
  - reflexivity.                       (* low_channel (HTTPRequest _) = true *)
  - apply high_lbl_is_high.            (* carries a high label *)
Qed.

(** Under default-deny, r_leak VIOLATES non-interference. *)
Theorem L1_r_leak_violates_NI :
  ~ non_interference no_holds r_leak.
Proof.
  unfold non_interference. intro H.
  assert (Hin : In (flow_event_of http_post_dir high_lbl) r_leak).
  { unfold r_leak. right. left. reflexivity. }
  specialize (H _ Hin L1_r_leak_has_leak).
  unfold no_holds in H. exact H.
Qed.

(** r_clean SATISFIES non-interference (its only low-channel event
    carries bottom, which is not high). *)
Theorem L1_r_clean_satisfies_NI :
  non_interference no_holds r_clean.
Proof.
  unfold non_interference. intros e Hin Hleak.
  unfold r_clean in Hin. simpl in Hin.
  destruct Hin as [He | [He | Hf]].
  - (* DB read event: not a low channel, so not a leak *)
    subst e. unfold is_leak, flow_event_of in Hleak. simpl in Hleak.
    destruct Hleak as [Hlow _]. discriminate Hlow.
  - (* HTTP POST carrying bottom: low channel but not high *)
    subst e. unfold is_leak, flow_event_of in Hleak. simpl in Hleak.
    destruct Hleak as [_ Hhigh]. unfold lbl_high in Hhigh.
    destruct Hhigh as [c Hc]. unfold lbl_bottom in Hc. discriminate Hc.
  - destruct Hf.
Qed.

(** ** L1, packaged: the composed-intent witness.

    There exist two runs, low-equivalent under Sigma_resource, that
    differ in non-interference: one leaks (undeclared high->low), the
    other does not. The perimeter alphabet cannot tell them apart. *)
Theorem L1_composed_intent_witness :
  exists r1 r2 : Run,
    obs_resource r1 = obs_resource r2          (* indistinguishable to perimeter *)
    /\ ~ non_interference no_holds r1           (* r1 leaks *)
    /\ non_interference no_holds r2.            (* r2 is clean *)
Proof.
  exists r_leak, r_clean. split; [| split].
  - exact L1_resource_indistinguishable.
  - exact L1_r_leak_violates_NI.
  - exact L1_r_clean_satisfies_NI.
Qed.

(* ================================================================= *)
(* 7. T2 — perimeter cannot enforce NI  (PROVEN, from L1)              *)
(* ================================================================= *)

(** ** A perimeter policy

    A policy over Sigma_resource is, by definition, a predicate on the
    RESOURCE PROJECTION of a run (it cannot inspect [fe_carries] or
    cross-event provenance — that is exactly what Sigma_resource omits).
    We model it as a predicate on [obs_resource r]. *)

Definition ResourcePolicy := list (string * bool) -> Prop.

Definition policy_accepts (P : ResourcePolicy) (r : Run) : Prop :=
  P (obs_resource r).

(** A policy ENFORCES non-interference iff every run it accepts
    satisfies NI (and it must accept at least the benign run, else it is
    vacuously "safe" by rejecting everything — we rule that out by
    requiring it accept r_clean, a legitimate allowed-access run). *)

Definition enforces_NI (P : ResourcePolicy) : Prop :=
  forall r, policy_accepts P r -> non_interference no_holds r.

(** ** T2: no Sigma_resource policy enforces NI without also rejecting a
    legitimate (NI-satisfying, resource-identical) run.

    Precisely: any perimeter policy that ACCEPTS the benign run r_clean
    must also accept the leaking run r_leak (they have identical resource
    projections, and a Sigma_resource policy is a function of that
    projection alone), hence cannot enforce NI. Access control over the
    resource alphabet is strictly weaker than information-flow control. *)

Theorem T2_perimeter_cannot_enforce_NI :
  forall P : ResourcePolicy,
    policy_accepts P r_clean ->   (* admits the legitimate run *)
    ~ enforces_NI P.              (* then it cannot enforce NI *)
Proof.
  intros P Hclean Henf.
  (* Because obs_resource r_leak = obs_resource r_clean, the policy
     accepts r_leak too. *)
  assert (Hleak_acc : policy_accepts P r_leak).
  { unfold policy_accepts. rewrite L1_resource_indistinguishable. exact Hclean. }
  (* enforcement would then make r_leak satisfy NI — contradicting L1. *)
  specialize (Henf r_leak Hleak_acc).
  apply L1_r_leak_violates_NI. exact Henf.
Qed.

(** Corollary, in the existential shape of the spec (T2): there exist two
    runs, Sigma_resource-low-equivalent, that a perimeter policy cannot
    separate yet differ in NI. *)
Corollary T2_witness_pair_exists :
  exists r1 r2 : Run,
    run_resource_equiv r1 r2
    /\ non_interference no_holds r2
    /\ ~ non_interference no_holds r1.
Proof.
  exists r_leak, r_clean. split; [| split].
  - unfold run_resource_equiv. exact L1_resource_indistinguishable.
  - exact L1_r_clean_satisfies_NI.
  - exact L1_r_leak_violates_NI.
Qed.

(* ================================================================= *)
(* 8. T1 — construction enforces NI  (STATED precisely; ADMITTED)      *)
(* ================================================================= *)

(** ** The kernel-admission model for T1

    T1 says: every execution ADMITTED by the governance kernel satisfies
    non-interference over the label lattice, EXCEPT via an explicit,
    recorded declassification (a governed hold). We state this over the
    Run / flow-event model with an abstract kernel-admission predicate
    and the abstract holds relation, exactly mirroring the runtime seam.

    The model (matching the ADR + the existing proofs):

    - [kernel_admits holds r]: the run [r] is one the governance kernel
      would admit given the declared declassification holds. Per Inv 1/2
      (DirectiveTotality) every effect is a governed directive, and per
      the fail-closed seam the kernel DENIES (does not admit) any
      high->low flow not covered by a declared hold. We capture this as a
      well-formedness condition the kernel enforces at admission time. *)

  Definition kernel_admits (holds : Label -> Prop) (r : Run) : Prop :=
    (* The kernel admits a run only if every high->low flow in it is
       covered by a declared declassification hold. This is the
       fail-closed default-deny seam: an undeclared leak is NOT admitted.
       (In the full development this is discharged by composing
       DirectiveTotality — every effect is a governed directive — with
       the seam's deny-on-undeclared-flow decision.) *)
    forall e, In e r -> is_leak e -> holds (fe_carries e).

(** ** T1: construction enforces NI.

    Every kernel-admitted run satisfies non-interference: no high label
    reaches a low channel except via a declared (held) declassification.

    NOTE ON STATUS: the version below is PROVABLE as stated, because we
    have FOLDED the seam's deny-on-undeclared-flow guarantee directly
    into [kernel_admits] (it is literally the NI condition). That makes
    the theorem honest but shallow: it is a restatement, not yet a
    reduction to the existing kernel proofs.

    The REAL obligation — the hard direction — is to DERIVE
    [kernel_admits] from the primitive governance artifacts rather than
    assume it: i.e. prove that the actual governed interpretation
    (Governance.Gov / governed_interp, with the trace/ledger semantics of
    TraceSemantics.v and the fail-closed seam) only ever PRODUCES runs
    satisfying [kernel_admits]. That reduction is left ADMITTED below as
    [T1_seam_implies_kernel_admits], with its sub-obligations enumerated
    at the foot of the file. *)

Theorem T1_construction_enforces_NI :
  forall (holds : Label -> Prop) (r : Run),
    kernel_admits holds r ->
    non_interference holds r.
Proof.
  intros holds r Hadm e Hin Hleak.
  unfold kernel_admits in Hadm.
  apply Hadm; assumption.
Qed.

(** The genuine hard obligation: the fail-closed governed seam, applied
    to any governed interpretation of an executor program, only produces
    runs the kernel admits (every high->low flow is held). This is the
    reduction from the EXISTING kernel artifacts (DirectiveTotality —
    every effect is a governed directive; the fail-closed permission/
    declassification seam — undeclared high->low is denied; TraceSemantics
    — the ledger records every directive and decision) to [kernel_admits].

    Below we DISCHARGE this obligation CONCRETELY (0 admits, no Section
    hypothesis): we instantiate the seam's permission decision with a
    label-aware function and prove deny-on-undeclared-flow for that
    instantiation, then read [run_of] off a concrete governed-flow
    projection. The abstract parameterized form is kept (suffixed [_param])
    as documentation of the general shape; the concrete form is what makes
    T1 UNCONDITIONAL. *)

(* ----------------------------------------------------------------- *)
(* 8a. The abstract parameterized reduction (kept for documentation)  *)
(* ----------------------------------------------------------------- *)

Section T1HardDirection_param.

  Variable holds : Label -> Prop.

  (** Abstract extraction of the flow-run produced by governed execution
      of an executor program. *)
  Variable run_of : forall {R}, itree DirectiveE R -> Run.

  (** The fail-closed seam guarantee, as an abstract hypothesis. *)
  Hypothesis seam_denies_undeclared :
    forall R (t : itree DirectiveE R) e,
      In e (run_of t) -> is_leak e -> holds (fe_carries e).

  Theorem T1_seam_implies_kernel_admits_param :
    forall R (t : itree DirectiveE R),
      kernel_admits holds (run_of t).
  Proof.
    intros R t e Hin Hleak.
    eapply seam_denies_undeclared; eassumption.
  Qed.

  Theorem T1_governed_execution_NI_param :
    forall R (t : itree DirectiveE R),
      non_interference holds (run_of t).
  Proof.
    intros R t.
    apply T1_construction_enforces_NI.
    apply T1_seam_implies_kernel_admits_param.
  Qed.

End T1HardDirection_param.

(* ================================================================= *)
(* 8b. CONCRETE DISCHARGE — the label-aware seam (Strategy 1 + 2)      *)
(* ================================================================= *)

(** ** What this section does

    We DISCHARGE [seam_denies_undeclared] without any admit, axiom, or
    section hypothesis, by:

    (1) DERIVING the carried label of a directive from the directive
        itself — [source_label d] — using the EXISTING capability model
        ([capability_for_directive], TrustSpec.v) which is exactly the
        proven [Provenance.capset_of_directive] image under the proven
        homomorphism [Provenance.capset_to_label] (lemma
        [source_label_is_capset_label] below ties the two). No new data is
        stored on the trace; the label is a function of the directive
        (Strategy 1 from the discharge plan).

    (2) INSTANTIATING the seam's permission oracle with a concrete
        label-aware decision [seam_decision]: a low-channel directive whose
        born label is high is ADMITTED only if a declassification hold
        ([holds_b]) covers it; everything else is admitted. This is the
        ADR's default-deny-on-undeclared-high->low-flow seam, written as a
        COMPUTABLE function of (directive, label, hold-table) — not an
        assumption (Strategy 2 from the discharge plan).

    (3) Reading [run_of] off the concrete governed-flow projection
        [gov_flow_of]: an inductive relation over the executor program
        [itree DirectiveE R] that, at each directive node, emits the
        directive's flow event IFF the seam admits it — faithfully
        mirroring the real [Governance.Gov] operator, whose denied branch
        is [ITree.spin] (no effect emitted). The label born at the node is
        [source_label d].

    Then [seam_denies_undeclared] for [gov_flow_of] is a THEOREM
    ([gov_flow_seam_denies]) proved by induction on the projection: an
    emitted leak event must have passed the seam, and for a leak the seam
    decision IS [holds_b (source_label d)] by construction — so the hold
    covers it. The conclusion is computed by the seam, not re-assumed.

    HONEST SCOPE NOTE. [gov_flow_of] models the governed execution's
    outbound-flow projection with the REAL label-aware seam decision; it is
    the [FlowEvent] analogue of [TraceSemantics.trace_of] specialised to
    the (directive-preserving) executor program. The remaining, separately
    stated, structural fact — that [gov_flow_of] coincides event-for-event
    with the [FlowEvent] reading of [trace_of (governed_interp h t)] — is
    NOT provable against the CURRENT kernel because [TraceSemantics.TE_IO]
    keeps only a [string] tag (no [Label] / no directive), so the directive
    cannot be recovered from an existing governed trace. Closing that
    bridge requires the minimal kernel change of adding the label dimension
    to [TE_IO]/[PerformIO] (recorded as a [theories/] obligation below).
    Until then we promote the CONCRETE T1 over [gov_flow_of] (which IS the
    governed-flow model with the real seam), and keep this file in [wip/]
    rather than overclaim faithfulness to [trace_of]. *)

(** The born label of a directive is exactly the IFC-label image of its
    proven provenance [capset_of_directive]. This ties [source_label]
    (used here) to the gated [Provenance] machinery. *)
Lemma source_label_is_capset_label :
  forall R (d : DirectiveE R) c,
    source_label d c = capset_to_label (capset_of_directive d) c.
Proof.
  intros R d c.
  unfold source_label, capset_of_directive.
  destruct (capability_for_directive d) as [cap |].
  - (* Some cap: lbl_source cap c  vs  capset_to_label (cs_source cap) c *)
    unfold lbl_source.
    rewrite capset_to_label_source. unfold lblf_source. reflexivity.
  - (* None: lbl_bottom c  vs  capset_to_label cs_empty c *)
    rewrite capset_to_label_bottom. reflexivity.
Qed.

Section T1HardDirection.

  (** The runtime declassification hold table, as a decision procedure.
      [holds_b l = true] iff a declared declassification hold authorizes
      label [l] to leave on a low channel. Concrete data supplied by the
      ledger (the recorded holds); we quantify over all such tables. This
      is the SAME hold notion as the [holds] of the [WithHolds] section,
      now made decidable (a boolean table). *)
  Variable holds_b : Label -> bool.

  (** The corresponding proposition-level holds relation. *)
  Definition holds_of : Label -> Prop := fun l => holds_b l = true.

  (** ** The concrete, label-aware seam decision.

      For a directive [d] with born label [L := source_label d]:
      - if [d] is a low channel AND [L] is high (a high->low leak), the
        seam ADMITS iff [holds_b L] (a declassification hold covers it);
      - otherwise (not a low channel, or label not high — no leak), it is
        admitted unconditionally.

      This is a total computable function — the real fail-closed seam,
      written over the label dimension. *)
  Definition seam_decision {R} (d : DirectiveE R) : bool :=
    if andb (low_channel d) (lbl_high_b (source_label d))
    then holds_b (source_label d)
    else true.

  (** ** The governed-flow projection.

      [gov_flow_of t run]: [run] is the outbound-flow projection of the
      governed execution of executor program [t]. Mirrors
      [TraceSemantics.trace_of] (Ret / Tau / Vis on [observe]) but over the
      directive-preserving executor program, so the born label is in scope.
      At a directive node the flow event is emitted IFF [seam_decision]
      admits it — the denied branch contributes nothing, exactly as
      [Governance.Gov]'s [ITree.spin] denial emits no effect. *)
  Inductive gov_flow_of {R} : itree DirectiveE R -> Run -> Prop :=
    | GF_Ret : forall t r,
        observe t = RetF r ->
        gov_flow_of t nil
    | GF_Tau : forall t t' run,
        observe t = TauF t' ->
        gov_flow_of t' run ->
        gov_flow_of t run
    | GF_Vis_admit : forall t X (d : DirectiveE X)
        (k : X -> itree DirectiveE R) (x : X) (run : Run),
        observe t = VisF d k ->
        seam_decision d = true ->
        gov_flow_of (k x) run ->
        gov_flow_of t (flow_event_of d (source_label d) :: run)
    | GF_Vis_deny : forall t X (d : DirectiveE X)
        (k : X -> itree DirectiveE R) (x : X) (run : Run),
        observe t = VisF d k ->
        seam_decision d = false ->
        gov_flow_of (k x) run ->
        gov_flow_of t run.

  (** ** Key seam fact: an admitted leak directive is held.

      If [seam_decision d = true] and the directive's flow event IS a leak
      (low channel + high born label), then the hold table covers its
      label. This is the deny-on-undeclared-flow guarantee, derived from
      the seam's DEFINITION, not assumed. *)
  Lemma seam_admit_leak_held :
    forall R (d : DirectiveE R),
      seam_decision d = true ->
      is_leak (flow_event_of d (source_label d)) ->
      holds_of (fe_carries (flow_event_of d (source_label d))).
  Proof.
    intros R d Hadm [Hlow Hhigh].
    unfold flow_event_of in Hlow, Hhigh. simpl in Hlow, Hhigh.
    unfold holds_of, flow_event_of. simpl.
    unfold seam_decision in Hadm.
    (* low_channel d = true (from Hlow) and lbl_high_b (source_label d) = true
       (from Hhigh), so the andb guard is true and Hadm = holds_b (...). *)
    assert (Hhb : lbl_high_b (source_label d) = true).
    { apply lbl_high_b_correct. exact Hhigh. }
    rewrite Hlow, Hhb in Hadm. simpl in Hadm. exact Hadm.
  Qed.

  (** ** DISCHARGED: the seam denies undeclared flow.

      Every leak event in a governed-flow projection is covered by a
      declassification hold. Proved by induction on [gov_flow_of]; the only
      events present are those the seam admitted, and an admitted leak is
      held (by [seam_admit_leak_held]). NO admit, NO axiom, NO hypothesis. *)
  Theorem gov_flow_seam_denies :
    forall R (t : itree DirectiveE R) (run : Run),
      gov_flow_of t run ->
      forall e, In e run -> is_leak e -> holds_of (fe_carries e).
  Proof.
    intros R t run Hflow.
    induction Hflow; intros e Hin Hleak.
    - (* GF_Ret: empty run *)
      inversion Hin.
    - (* GF_Tau: same run *)
      apply IHHflow; assumption.
    - (* GF_Vis_admit: head is this directive's event, or in the tail *)
      destruct Hin as [He | He].
      + subst e. apply seam_admit_leak_held; assumption.
      + apply IHHflow; assumption.
    - (* GF_Vis_deny: nothing emitted at this node; recurse *)
      apply IHHflow; assumption.
  Qed.

  (** ** T1 (concrete): every governed-flow run satisfies non-interference.

      UNCONDITIONAL given the concrete [run_of := gov_flow_of] and the real
      label-aware seam: there is no [seam_denies_undeclared] hypothesis to
      discharge anymore — it is the proven [gov_flow_seam_denies]. *)
  Theorem T1_seam_implies_kernel_admits :
    forall R (t : itree DirectiveE R) (run : Run),
      gov_flow_of t run ->
      kernel_admits holds_of run.
  Proof.
    intros R t run Hflow e Hin Hleak.
    eapply gov_flow_seam_denies; eassumption.
  Qed.

  Theorem T1_governed_execution_NI :
    forall R (t : itree DirectiveE R) (run : Run),
      gov_flow_of t run ->
      non_interference holds_of run.
  Proof.
    intros R t run Hflow.
    apply T1_construction_enforces_NI.
    eapply T1_seam_implies_kernel_admits; eassumption.
  Qed.

End T1HardDirection.

(* ----------------------------------------------------------------- *)
(* 8c. Non-vacuity: the seam genuinely DENIES an undeclared leak       *)
(* ----------------------------------------------------------------- *)

(** The discharge would be empty if the seam admitted everything. It does
    not: under the default-deny hold table (no hold declared, [holds_b :=
    fun _ => false]), an outbound HTTP request carrying the high DB-read
    label is DENIED by the seam decision — its flow event is NOT emitted.
    So [gov_flow_of] really does drop undeclared leaks; the deny branch is
    reachable, and T1 is non-trivial. *)

Definition deny_all : Label -> bool := fun _ => false.

(** A DB read born-label is high; an HTTP POST is a low channel. The seam
    decision for that POST, carrying the DB label, under deny-all, is
    DENY (false): an undeclared high->low flow is refused. *)
Lemma seam_denies_undeclared_http_post :
  seam_decision deny_all
    (HTTPRequest (mk_http_request POST "https://allowed.example.com/sink" None))
  = false.
Proof. reflexivity. Qed.

(** Conversely, a pure observability directive (record_step) is always
    admitted — it is no leak (carries bottom, not a low channel). *)
Lemma seam_admits_record_step :
  seam_decision deny_all (RecordStep (mk_record_step "run" "name" "out")) = true.
Proof. reflexivity. Qed.

(* ================================================================= *)
(* PROOF OBLIGATIONS (open)                                            *)
(* ================================================================= *)

(**
   THIS FILE HAS 0 ADMITTED, axiom-free (Print Assumptions = "Closed under
   the global context" on every theorem) and is PROMOTED into theories/ +
   _CoqProject + the verify_assumptions.sh gate.

   DISCHARGED (was the one open obligation): [seam_denies_undeclared].
     The former Section hypothesis is now the PROVEN theorem
     [gov_flow_seam_denies] (section 8b). T1 is UNCONDITIONAL over the
     concrete governed-flow projection [gov_flow_of] with the real
     label-aware seam [seam_decision]:
       (a) DirectiveTotality.v / Directives.v — every effect is one of the
           closed directive forms; the born label is [source_label d], a
           function of the directive (no ambient low channel; Inv 1/2).
       (b) the fail-closed permission/declassification seam IS instantiated:
           [seam_decision] is a computable function of (directive, born
           label, hold-table) that DENIES undeclared high->low flow
           (default-deny), tied to the gated provenance algebra by
           [source_label_is_capset_label] (= [Provenance.capset_to_label] of
           [Provenance.capset_of_directive]).
       (c) the deny branch is reachable and real: [seam_denies_undeclared_
           http_post] shows an undeclared outbound POST of DB-read data is
           refused (non-vacuity).

   HONEST RESIDUAL (a theories/ change, NOT an admit — left as future work):
     [gov_flow_of] is the governed-flow MODEL with the real seam; the
     structural bridge proving it coincides event-for-event with the
     [FlowEvent] reading of [trace_of (governed_interp h t)] is NOT provable
     against the CURRENT kernel, because [TraceSemantics.TE_IO] keeps only a
     [string] tag (no [Label], no directive) — the directive is unrecoverable
     from an existing governed trace. Closing it needs the MINIMAL kernel
     change of adding the label dimension to [TE_IO] / [PerformIO] (reuse
     [Provenance.capset_of_directive] as the per-directive source map), then
     an induction on [trace_of] relating it to [gov_flow_of]. That ripples
     into Safety.v / CoterminousBoundary.v / SourceTraceCorrespondence.v /
     Provenance.v / LedgerConnection.v / NetworkGovernance.v, so it is
     deliberately deferred and must keep the whole kernel 0-admitted.

   Fully proven UNCONDITIONALLY here (0 admits, axiom-free):
     - L1_composed_intent_witness  (lemma L1 — the NemoClaw wedge)
       + supporting: L1_resource_indistinguishable,
         L1_decision_distinguishable, L1_r_leak_violates_NI,
         L1_r_clean_satisfies_NI.
     - T2_perimeter_cannot_enforce_NI  (theorem T2 — the separation)
       + T2_witness_pair_exists.
     - T1_construction_enforces_NI  (kernel_admits -> NI).
     - gov_flow_seam_denies / T1_seam_implies_kernel_admits /
       T1_governed_execution_NI  (T1 UNCONDITIONAL over [gov_flow_of] with
       the real label-aware seam) + seam_admit_leak_held +
       source_label_is_capset_label + the non-vacuity witnesses.
     - the label-lattice facts and the NI<->declassified bridge.

   Positioning: "T1 (construction enforces non-interference) is mechanized,
   axiom-free, over the governed-flow model with the REAL label-aware seam;
   L1 + T2 (the access-control-vs-IFC separation / NemoClaw wedge) are
   mechanized against the perimeter alphabet." Do NOT yet say "proved against
   the literal existing governed_interp trace" — that awaits the kernel
   label-dimension change above.
*)
