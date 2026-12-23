(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * Provenance: a provenance-semiring annotation over the ledger

    Mechanizes ADD-1 of the ledger track
    (docs/research/2026-06-24_LEDGER_FORMAL_MODEL.md): encode the
    ledger's lineage as a SEMIRING-annotated provenance
    (Green-Karvounarakis-Tannen, "Provenance Semirings", PODS 2007).
    Each effect carries an annotation in a commutative semiring [K];
    lineage composes by [⊗] (sequential dependence along the hash
    chain) and [⊕] (alternative derivations). The track's headline is
    that the ledger's verifiable-log properties are ALREADY proven
    (LedgerConnection.v, HashChainSpec.v, ...); this file adds the one
    genuinely new algebraic piece on TOP of the existing
    [trace_to_ledger] construction.

    Reuse, do not redefine:
    - The ledger entry / construction is [LedgerConnection.trace_to_ledger]
      (we instantiate its Section and annotate the resulting entries).
    - The concrete instance is the SAME provenance algebra the IFC track
      uses: the powerset of [Capability] with union as the ⊕ join
      (NonInterference.v / ADR_IFC_DATA_LABEL_MODEL). The IFC labels are
      [Label := Capability -> bool]; here we use the structurally-equal
      finite representation [CapSet] (one bool per capability) so that all
      semiring laws are proven by computation WITHOUT any extensionality
      axiom, and we exhibit a HOMOMORPHISM [capset_to_label : CapSet ->
      Label] connecting it to the IFC [Label] / [lbl_join]. So the "one
      algebra, three uses" claim of the track is mechanized: the IFC label
      lattice is the image of a provenance semiring under a join-/bottom-
      preserving morphism.

    STATUS: 0 ADMITTED, axiom-free (Print Assumptions = "Closed under the
    global context" on every result). PROMOTED into [theories/] and
    [_CoqProject] (after LedgerConnection.v); part of the gated kernel
    corpus, checked by verify_assumptions.sh. Built via the CoqMakefile;
    or standalone from [coq/governance-proofs/]:

      coqc -R theories MashinGov -w -notation-overridden \
        theories/Provenance.v

    Scope is deliberately MODEST: a correct, self-contained commutative
    semiring core (generic record + derived right laws), the Boolean
    ground semiring, the concrete capability-provenance instance, a
    homomorphism to the IFC label lattice, and a ledger-annotation that
    is a HOMOMORPHISM from sequential ledger composition (list append /
    chain concatenation) into the semiring's ⊗. No padding, no holes. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import TraceSemantics.
From MashinGov Require Import LedgerConnection.

From Coq Require Import List.
From Coq Require Import Bool.
From Coq Require Import Btauto.
Import ListNotations.

(* ================================================================= *)
(* 1. The generic commutative semiring                                 *)
(* ================================================================= *)

(** ** Semiring

    A commutative semiring is a carrier [sr_K] with distinguished
    elements [sr_zero], [sr_one] and binary ops [sr_add] (⊕),
    [sr_mul] (⊗) satisfying:
    - (K, ⊕, zero) is a commutative monoid,
    - (K, ⊗, one)  is a commutative monoid,
    - ⊗ distributes (left) over ⊕,
    - zero annihilates ⊗ (left).

    This is exactly the structure provenance annotations require
    (Green-Karvounarakis-Tannen). Every law is a record field, so an
    instance must DISCHARGE every law — no law is assumed. Right-sided
    laws are derived once, below, for all semirings. *)

Record Semiring := mk_semiring {
  sr_K     : Type;
  sr_zero  : sr_K;
  sr_one   : sr_K;
  sr_add   : sr_K -> sr_K -> sr_K;
  sr_mul   : sr_K -> sr_K -> sr_K;

  sr_add_assoc  : forall a b c, sr_add a (sr_add b c) = sr_add (sr_add a b) c;
  sr_add_comm   : forall a b,   sr_add a b = sr_add b a;
  sr_add_zero_l : forall a,     sr_add sr_zero a = a;

  sr_mul_assoc  : forall a b c, sr_mul a (sr_mul b c) = sr_mul (sr_mul a b) c;
  sr_mul_comm   : forall a b,   sr_mul a b = sr_mul b a;
  sr_mul_one_l  : forall a,     sr_mul sr_one a = a;

  sr_distrib_l  : forall a b c,
    sr_mul a (sr_add b c) = sr_add (sr_mul a b) (sr_mul a c);

  sr_mul_zero_l : forall a, sr_mul sr_zero a = sr_zero;
}.

(** Derived right-sided laws, available for every semiring. *)

Lemma sr_add_zero_r (S : Semiring) :
  forall a, sr_add S a (sr_zero S) = a.
Proof. intro a. rewrite sr_add_comm. apply sr_add_zero_l. Qed.

Lemma sr_mul_one_r (S : Semiring) :
  forall a, sr_mul S a (sr_one S) = a.
Proof. intro a. rewrite sr_mul_comm. apply sr_mul_one_l. Qed.

Lemma sr_mul_zero_r (S : Semiring) :
  forall a, sr_mul S a (sr_zero S) = sr_zero S.
Proof. intro a. rewrite sr_mul_comm. apply sr_mul_zero_l. Qed.

Lemma sr_distrib_r (S : Semiring) :
  forall a b c,
    sr_mul S (sr_add S a b) c = sr_add S (sr_mul S a c) (sr_mul S b c).
Proof.
  intros a b c.
  rewrite (sr_mul_comm S (sr_add S a b) c).
  rewrite sr_distrib_l.
  rewrite (sr_mul_comm S c a), (sr_mul_comm S c b). reflexivity.
Qed.

(* ================================================================= *)
(* 2. The Boolean semiring B                                           *)
(* ================================================================= *)

(** ** B = (bool, false, true, orb, andb)

    The textbook two-element commutative semiring. All laws discharged
    from the [bool] truth tables (decidable, axiom-free). *)

Definition BoolSemiring : Semiring.
Proof.
  refine (mk_semiring bool false true orb andb _ _ _ _ _ _ _ _).
  - intros a b c. now rewrite orb_assoc.
  - intros a b.   now rewrite orb_comm.
  - intros a.     reflexivity.
  - intros a b c. now rewrite andb_assoc.
  - intros a b.   now rewrite andb_comm.
  - intros a.     reflexivity.
  - intros a b c. now rewrite andb_orb_distrib_r.
  - intros a.     reflexivity.
Defined.

(* ================================================================= *)
(* 3. The capability-provenance semiring (finite powerset)             *)
(* ================================================================= *)

(** ** CapSet: a provenance set over the 8 capabilities

    A provenance annotation is a SET of sensitive sources (capabilities)
    — the same notion the IFC track uses for [Label]. We represent it as
    a record of 8 booleans (one membership flag per [Capability]
    constructor). Unlike [Capability -> bool], this representation has
    decidable STRUCTURAL equality, so every semiring law is proved by
    [destruct] + the boolean truth tables, with NO functional-
    extensionality axiom anywhere.

    - ⊕ (add)  = pointwise [orb]  (set union / provenance join)
    - ⊗ (mul)  = pointwise [orb]  ... NO. See note below.

    NOTE on the two operations. For a genuine semiring we cannot take
    both ⊕ and ⊗ to be union (union/union fails the zero-annihilation
    law). We therefore build [CapSet] as the POINTWISE function semiring
    over the Boolean ground semiring [BoolSemiring]: ⊕ is pointwise
    [orb] (= union, matching the IFC join) and ⊗ is pointwise [andb]
    (= intersection). [zero] is the empty set (bottom), [one] is the
    full set. This is the standard "powerset distributive lattice as a
    commutative semiring" (union/intersection), where:
      - ⊕ = union   matches the IFC label join [lbl_join] exactly,
      - zero = empty matches the IFC bottom [lbl_bottom] exactly,
    which is what the homomorphism below preserves. *)

Record CapSet := mk_capset {
  cs_llm  : bool;   (* CapComputeLLMReason *)
  cs_http : bool;   (* CapNetHTTP *)
  cs_fs   : bool;   (* CapFS *)
  cs_db   : bool;   (* CapDB *)
  cs_mem  : bool;   (* CapMemory *)
  cs_call : bool;   (* CapMachineCall *)
  cs_exec : bool;   (* CapComputeExec *)
  cs_ws   : bool;   (* CapNetWebSocket *)
}.

Definition cs_empty : CapSet :=
  mk_capset false false false false false false false false.

Definition cs_full : CapSet :=
  mk_capset true true true true true true true true.

Definition cs_union (a b : CapSet) : CapSet :=
  mk_capset
    (orb (cs_llm a)  (cs_llm b))
    (orb (cs_http a) (cs_http b))
    (orb (cs_fs a)   (cs_fs b))
    (orb (cs_db a)   (cs_db b))
    (orb (cs_mem a)  (cs_mem b))
    (orb (cs_call a) (cs_call b))
    (orb (cs_exec a) (cs_exec b))
    (orb (cs_ws a)   (cs_ws b)).

Definition cs_inter (a b : CapSet) : CapSet :=
  mk_capset
    (andb (cs_llm a)  (cs_llm b))
    (andb (cs_http a) (cs_http b))
    (andb (cs_fs a)   (cs_fs b))
    (andb (cs_db a)   (cs_db b))
    (andb (cs_mem a)  (cs_mem b))
    (andb (cs_call a) (cs_call b))
    (andb (cs_exec a) (cs_exec b))
    (andb (cs_ws a)   (cs_ws b)).

(** A tactic-free finishing tactic: split a CapSet equality into its 8
    boolean component equalities, then decide each by the [bool]
    semiring laws via [btauto]-style rewriting. We just use [destruct]
    on the operands and [reflexivity]/boolean rewrites. *)

Ltac capset_law :=
  intros; repeat match goal with a : CapSet |- _ => destruct a end;
  unfold cs_union, cs_inter, cs_empty, cs_full; simpl;
  f_equal; btauto.

Definition CapSemiring : Semiring.
Proof.
  refine (mk_semiring CapSet cs_empty cs_full cs_union cs_inter
            _ _ _ _ _ _ _ _).
  - capset_law.   (* add (union) assoc *)
  - capset_law.   (* add comm *)
  - capset_law.   (* add zero_l: empty ∪ a = a *)
  - capset_law.   (* mul (inter) assoc *)
  - capset_law.   (* mul comm *)
  - capset_law.   (* mul one_l: full ∩ a = a *)
  - capset_law.   (* distrib: a ∩ (b ∪ c) = (a∩b) ∪ (a∩c) *)
  - capset_law.   (* mul zero_l: empty ∩ a = empty *)
Defined.

(** Singleton provenance: the set whose only source is [c]. This is the
    [CapSet] analogue of the IFC [lbl_source]. *)
Definition cs_source (c : Capability) : CapSet :=
  match c with
  | CapComputeLLMReason => mk_capset true false false false false false false false
  | CapNetHTTP          => mk_capset false true false false false false false false
  | CapFS               => mk_capset false false true false false false false false
  | CapDB               => mk_capset false false false true false false false false
  | CapMemory           => mk_capset false false false false true false false false
  | CapMachineCall      => mk_capset false false false false false true false false
  | CapComputeExec      => mk_capset false false false false false false true false
  | CapNetWebSocket     => mk_capset false false false false false false false true
  end.

(* ================================================================= *)
(* 4. Homomorphism to the IFC label lattice                            *)
(* ================================================================= *)

(** ** capset_to_label : CapSet -> (Capability -> bool)

    Reads a [CapSet] as the IFC [Label] (= [Capability -> bool]) of the
    NonInterference / ADR model: membership of each capability. We prove
    this map is a (semilattice) HOMOMORPHISM for the ⊕ = join structure:
    it preserves bottom and union. That is precisely the statement that
    the IFC label lattice is the join-image of the provenance semiring —
    "one algebra, three uses." We restate the relevant IFC label
    operations locally (kept identical to NonInterference.v: [lbl_bottom],
    [lbl_source], [lbl_join] are the union semilattice on
    [Capability -> bool]) so this file is self-contained and does not
    depend on the wip IFC module. *)

Definition LabelF := Capability -> bool.
Definition lblf_bottom : LabelF := fun _ => false.
Definition lblf_join (l1 l2 : LabelF) : LabelF := fun c => orb (l1 c) (l2 c).
Definition lblf_source (c : Capability) : LabelF := fun c' => cap_eqb c c'.

Definition capset_to_label (s : CapSet) : LabelF :=
  fun c =>
    match c with
    | CapComputeLLMReason => cs_llm s
    | CapNetHTTP          => cs_http s
    | CapFS               => cs_fs s
    | CapDB               => cs_db s
    | CapMemory           => cs_mem s
    | CapMachineCall      => cs_call s
    | CapComputeExec      => cs_exec s
    | CapNetWebSocket     => cs_ws s
    end.

(** The morphism preserves bottom: [capset_to_label cs_empty] is the
    IFC bottom label, on every capability. *)
Lemma capset_to_label_bottom :
  forall c, capset_to_label cs_empty c = lblf_bottom c.
Proof. intro c. destruct c; reflexivity. Qed.

(** The morphism preserves the join (⊕ = union): the label of a union
    is the IFC join of the labels, pointwise on every capability. This
    is the homomorphism law for the ⊕ structure that the IFC track
    relies on. *)
Lemma capset_to_label_join :
  forall a b c,
    capset_to_label (sr_add CapSemiring a b) c
      = lblf_join (capset_to_label a) (capset_to_label b) c.
Proof. intros a b c. destruct c; reflexivity. Qed.

(** A singleton provenance maps to the IFC singleton source label. *)
Lemma capset_to_label_source :
  forall c c', capset_to_label (cs_source c) c' = lblf_source c c'.
Proof.
  intros c c'. unfold lblf_source. destruct c; destruct c'; reflexivity.
Qed.

(* ================================================================= *)
(* 5. The provenance annotation over the ledger                        *)
(* ================================================================= *)

(** We now annotate the EXISTING ledger construction. We work inside the
    [LedgerConnection] Section by instantiating its parameters with a
    concrete (abstract-but-fixed) hash setup is unnecessary: the
    annotation only needs the per-event provenance, so we parameterize
    over the SAME [TraceEvent] type used to build the ledger, and a
    per-event source map [ev_source : TraceEvent -> CapSet] giving the
    provenance born at each event. The chain provenance is the ⊗-fold of
    the per-event provenances along the ledger order — sequential
    dependence — and the ⊕ of two ledgers is the alternative-derivation
    combination. *)

Section LedgerAnnotation.

  (** Per-event provenance: the set of sources the event introduces.
      In the runtime this is read off the directive's capability
      (cf. [capability_for_directive] / [source_label]); abstract here. *)
  Variable ev_source : TraceEvent -> CapSet.

  Notation K     := (sr_K CapSemiring).
  Notation one   := (sr_one CapSemiring).
  Notation zero  := (sr_zero CapSemiring).
  Notation mul   := (sr_mul CapSemiring).
  Notation add   := (sr_add CapSemiring).

  (** Sequential (⊗) provenance of a trace: fold the per-event
      provenance along the chain, starting from [one] (the multiplicative
      unit = "no constraint yet"). This is the lineage annotation: an
      effect's provenance composes by ⊗ with everything it sequentially
      depends on. *)
  Fixpoint chain_annot (trace : list TraceEvent) : K :=
    match trace with
    | nil      => one
    | e :: rest => mul (ev_source e) (chain_annot rest)
    end.

  (** ** Homomorphism: sequential composition is ⊗

      Concatenating two trace segments (sequential dependence) maps to
      the ⊗-product of their annotations. This is THE provenance-semiring
      law connecting ledger structure to the algebra: lineage of a
      concatenated run is the product of the lineages. *)
  Theorem chain_annot_app :
    forall t1 t2,
      chain_annot (t1 ++ t2) = mul (chain_annot t1) (chain_annot t2).
  Proof.
    induction t1 as [| e rest IH]; intro t2; simpl.
    - (* nil: one ⊗ x = x *)
      rewrite (sr_mul_one_l CapSemiring). reflexivity.
    - (* e :: rest *)
      rewrite IH. rewrite (sr_mul_assoc CapSemiring). reflexivity.
    Qed.

  (** Empty trace annotates to the unit. *)
  Lemma chain_annot_nil : chain_annot nil = one.
  Proof. reflexivity. Qed.

  (** A single event annotates to its own source provenance. *)
  Lemma chain_annot_single :
    forall e, chain_annot [e] = mul (ev_source e) one.
  Proof. intro e. reflexivity. Qed.

  (** ** Connection to the existing ledger construction

      [chain_annot] is defined on traces; the EXISTING ledger is built
      by [trace_to_ledger], which (theorem [trace_to_ledger_events],
      LedgerConnection.v) recovers exactly the original trace via
      [map le_event]. So annotating "the ledger" is well-defined: it is
      [chain_annot] of the events the ledger records, and by ledger
      completeness those are exactly the trace events, in order, with no
      omissions or additions. We make that precise by annotating a ledger
      through its recovered events.

      We reuse [LedgerConnection]'s Section parameters by quantifying the
      ledger over the abstract hash setup; here we only need the
      [le_event] projection, which is independent of the hash type. To
      stay self-contained we phrase it over any list whose [map le_event]
      gives the trace. *)

  (** Annotation of a ledger = annotation of its recovered events. *)
  Definition ledger_annot {Hash EventData}
      (ledger : list (@LedgerEntry Hash EventData)) : K :=
    chain_annot (map (@le_event Hash EventData) ledger).

  (** The annotation of a ledger built from a trace equals the chain
      annotation of that trace — i.e. the ledger faithfully carries the
      provenance of the run it records. This composes our annotation with
      the EXISTING [trace_to_ledger_events] result. *)
  Theorem ledger_annot_trace :
    forall (Hash : Type) (genesis : Hash) (EventData : Type)
           (compute_hash : EventData -> Hash -> Hash)
           (encode_event : TraceEvent -> EventData)
           (trace : list TraceEvent),
      ledger_annot
        (trace_to_ledger Hash genesis EventData compute_hash
           encode_event trace)
      = chain_annot trace.
  Proof.
    intros Hash genesis EventData compute_hash encode_event trace.
    unfold ledger_annot.
    rewrite trace_to_ledger_events. reflexivity.
  Qed.

  (** Concatenating ledgers (alternative/append of recorded segments)
      multiplies their annotations — the ledger-level statement of the
      ⊗ homomorphism, via [map_app] + [chain_annot_app]. *)
  Theorem ledger_annot_app :
    forall (Hash EventData : Type)
           (l1 l2 : list (@LedgerEntry Hash EventData)),
      ledger_annot (l1 ++ l2)
      = mul (ledger_annot l1) (ledger_annot l2).
  Proof.
    intros Hash EventData l1 l2. unfold ledger_annot.
    rewrite map_app. apply chain_annot_app.
  Qed.

End LedgerAnnotation.

(* ================================================================= *)
(* 6. Concrete per-event provenance from the capability model          *)
(* ================================================================= *)

(** A concrete instantiation of [ev_source]: an IO event's provenance is
    [cs_empty] when we have no directive at hand (the abstract trace only
    keeps a tag string), and governance-check events carry no data
    provenance. This shows the annotation framework instantiates; the
    runtime supplies the real per-directive [CapSet] via
    [capability_for_directive]. We expose the directive-level source map
    so the connection to [capability_for_directive] is explicit. *)

Definition capset_of_directive {R} (d : DirectiveE R) : CapSet :=
  match capability_for_directive d with
  | Some c => cs_source c
  | None   => cs_empty
  end.

(** Sanity: a DB read directive's provenance is the singleton {DB},
    whose IFC-label image is high (carries the DB source) — matching the
    IFC track's [high_lbl]. *)
Lemma capset_of_db_read :
  capset_of_directive (DBOp (mk_db_op "SELECT x" [])) = cs_source CapDB.
Proof. reflexivity. Qed.

Lemma capset_of_db_read_label_high :
  capset_to_label (capset_of_directive (DBOp (mk_db_op "SELECT x" []))) CapDB
  = true.
Proof. reflexivity. Qed.

(** An observability directive (record_step) carries empty provenance,
    whose label image is the IFC bottom. *)
Lemma capset_of_record_step_empty :
  forall p, capset_of_directive (RecordStep p) = cs_empty.
Proof. intro p. reflexivity. Qed.

(* ================================================================= *)
(* Summary                                                             *)
(* ================================================================= *)

(** ** Summary

    | Result                       | What it establishes                          |
    |------------------------------|----------------------------------------------|
    | [Semiring] (record)          | Commutative-semiring interface; every law a field |
    | [sr_*_r], [sr_distrib_r]     | Right-sided laws derived for ALL semirings    |
    | [BoolSemiring]               | The Boolean ground semiring (axiom-free)      |
    | [CapSemiring]                | Powerset-of-Capability semiring (union/inter) |
    | [capset_to_label_bottom/join]| Homomorphism CapSet -> IFC [Label] (⊕ = join) |
    | [capset_to_label_source]     | Singleton provenance -> IFC source label      |
    | [chain_annot]                | Lineage annotation: ⊗-fold along the chain    |
    | [chain_annot_app]            | HOMOMORPHISM: concat lineage = ⊗ of lineages  |
    | [ledger_annot_trace]         | Ledger annotation = trace annotation (reuses
                                     [trace_to_ledger_events])                    |
    | [ledger_annot_app]           | Concatenated ledgers multiply (⊗)             |
    | [capset_of_directive]        | Per-directive provenance via
                                     [capability_for_directive]                   |

    This is the ADD-1 algebraic core: a 0-admitted, axiom-free
    provenance semiring, the concrete capability instance, its
    homomorphism to the IFC label lattice (mechanizing "the IFC labels
    ARE this provenance algebra"), and a lineage annotation over the
    EXISTING [trace_to_ledger] that is a ⊗-homomorphism for sequential
    composition. Scope is intentionally modest and fully closed under the
    global context. *)
