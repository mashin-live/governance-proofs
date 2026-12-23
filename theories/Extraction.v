(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * Extraction: OCaml Code Extraction for Governance Kernel

    Extracts the computational content from the Coq formalization
    to OCaml, producing a verified governance kernel that can run
    as an Erlang NIF in the production BEAM runtime.

    What gets extracted:
    - TrustSpec: capability_allowed, trust_at_least, cap_eqb,
      capability_for_directive, is_observability, cap_in_list
    - InterpreterSpec: interp_directive, interp_directives,
      InterpreterState, StepResult, DenialReason
    - EffectAlgebra: CapSet operations (cap_empty, cap_singleton,
      cap_union, cap_full, directive_in_caps)
    - CapabilityComposition: trust_max, trust_min, allowed_cap_set,
      trust_le (as bool via trust_at_least)
    - Directives: DirectiveE, all param records, directive_tag

    What does NOT get extracted (purely propositional):
    - Safety.v: gov_safe (Prop, coinductive)
    - GovernanceAlgebra.v: GovernanceAlgebra record (proof bundle)
    - MonoidalCategory.v: coherence proofs
    - CoterminousBoundary.v: boundary existence proof
    - Category.v, Functor.v, Completeness.v: category axioms

    The extracted code is the governance DECISION engine.
    Theorems proved in Coq guarantee properties of this code:
    - capability_allowed is monotone in trust level
    - interp_directive correctly checks capabilities
    - cap_union is idempotent, commutative, associative

    Dependencies: all prior modules (for consistent extraction) *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import InterpreterSpec.
From MashinGov Require Import EffectAlgebra.
From MashinGov Require Import CapabilityComposition.
(* Parametric capability model: the mechanism, vocabulary as data.
   Required (not imported) to avoid clashes with TrustSpec; referenced by
   qualified name in the extraction list below. *)
From MashinGov Require TrustSpecParam.

(* Parametric resource-radius model (GAP-1214): host/path scoping as part of
   the proved allow-decision. Same Require-not-Import treatment. *)
From MashinGov Require ResourceRadius.

(* The multi-approval quorum decision (GAP-1579): duplicate rejection, role
   allowlist, threshold, proved over an abstract id type and instantiated on
   strings (the qs_ functions). Same Require-not-Import treatment. *)
From MashinGov Require Quorum.

(* The budget admission decision (GAP-6534, lane L127): spend + reserve <= limit,
   composition by min, warn vs halt, over nat. Same Require-not-Import treatment. *)
From MashinGov Require BudgetAdmission.

(* The guardrail verdict (GAP-6534, governance-decisions-proved:1): given the
   detectors' findings, each rule's disposition and the in-order first-halt fold.
   Same Require-not-Import treatment. *)
From MashinGov Require GuardrailVerdict.

(* The information-flow gate's decision (GAP-7178, IFC v1): may labelled data reach this
   channel. Same Require-not-Import treatment. *)
From MashinGov Require FlowDecision.


(* The one verdict (kernel-sole-decider:1, step 1, lane L2690): every governed chain's stage
   inputs and the kernel's own family verdicts combined into one Allow or Deny, refusing on any
   objection and on any required stage absent. Same Require-not-Import treatment. *)
From MashinGov Require GovernanceDecide.

(* The decision slip (lane L2230, proof-scope-governance-carrying-layer:1 (c)): the kernel's
   allow issues a directive-scoped slip, and an effect is performed only on a slip the kernel
   verifies for exactly that directive. Same Require-not-Import treatment. Since lane L2690 the
   slip is issued only from GovernanceDecide.decide's Allow (DecisionSlip.issue_decided). *)
From MashinGov Require DecisionSlip.

(* The run checker (GAP-7821, lane L1005): the laws of the engine's step sequencing over a
   run's own record, and [valid_run], proved sound and complete against them. Same
   Require-not-Import treatment. *)
From MashinGov Require RunSequencing.

(* The run checker over an index of the record (GAP-7821, lane L1035): [valid_run_indexed],
   proved equal to [valid_run] on every plan and record ([valid_run_indexed_eq]). The function
   the NIF and both kore_kernel_cli entry points call. Same Require-not-Import treatment. *)
From MashinGov Require RunSequencingIndexed.

(* Egress and rate admission (GAP-6534 item 3, lane L211): may an outbound request reach
   this host (the host wall: allow and deny patterns, deny wins, link-local never), and may it
   go now (the tightest rate over the window count). Same Require-not-Import treatment. *)
From MashinGov Require EgressAdmission.

(* Tier 2 (GAP-6534, lane L142): the trust a called machine runs at (TrustCap), and the
   promotion decisions (PromotionGate: FormalVerificationEvolution instantiated at string
   actors). Same Require-not-Import treatment. *)
From MashinGov Require TrustCap.
From MashinGov Require PromotionGate.

(* The computer-fork vocabulary (computer-fork:12 (a), lane L986): its tag lists are
   extracted to their own module so the runtime twin can be held to them. Same
   Require-not-Import treatment. *)
From MashinGov Require ForkVocab.

(* Authority withdrawal (GAP-5202, lane L1012): the withdrawal vocabulary's tag lists and the
   TABLE of the proved decision (every input, its verdict) are extracted to their own module,
   so the runtime decides with the graph of [wd_decide] and its vocabulary twin is held to the
   tags. Same Require-not-Import treatment. *)
From MashinGov Require WithdrawalVocab.

(* Standing goals (standing-goals:1 to :8 (a), lane L1106): the goal vocabulary's tag lists and
   the TABLES of its three proved decisions (run admission, the self-modification wall, approval
   by class) are extracted to their own module, so the runtime decides with their graphs. Same
   Require-not-Import treatment. *)
From MashinGov Require GoalVocab.

(* The canonical runtime vocabulary instantiated on the parametric mechanism.
   Extracting these concrete (parameter-free) functions gives the OCaml kernel a
   string-based, hierarchy-aware governance decision engine that matches
   MashinCore.Lang.Capabilities (and the Kore Elixir fallback) exactly -- the
   GAP-506 replacement for the old fixed 8-capability enum. *)
From MashinGov Require RuntimeVocab.

(* The S2 WIDENED runtime step (GAP provable-core S3): the reference decision
   [wide_step] and its fold [wide_interp] over the 12-constructor [RuntimeEffect]
   surface, from MaintainCharterWidened.v. These are the PROVEN fold the S3 bridge
   extracts so the differential oracle is the extracted fold itself, not a
   hand-written OCaml twin. Require-not-Import: referenced by qualified name below.
   The definitions are computational and ITree-free (ITree only touches the
   propositional conjunct-B theorems), so the extracted closure carries no ITree
   dependency. They are Section-discharged over the abstract [Hash] + [compute_hash],
   extracting exactly like InterpreterSpec.interp_directives (compute_hash as the
   first argument, 'hash polymorphic), instantiated with SHA-384 in the CLI. *)
From MashinGov Require MaintainCharterWidened.

Require Coq.extraction.Extraction.
Require Coq.extraction.ExtrOcamlBasic.
Require Coq.extraction.ExtrOcamlString.
Require Coq.extraction.ExtrOcamlNatInt.

(* ================================================================= *)
(* Type Mappings                                                      *)
(* ================================================================= *)

(** Map Coq types to efficient OCaml representations.

    - nat -> int64 (on EVERY target; see "One realizer for nat" below, GAP-6605)
    - bool -> bool (via ExtrOcamlBasic)
    - string -> char list (via ExtrOcamlString)
    - list -> list (native)
    - option -> option (native)
    - unit -> unit (native)

    ExtrOcamlNatInt is still Required, and deliberately so: its realizers for the nat
    operations this file does NOT re-map below are OCaml [int] operations, which do not
    typecheck against [int64]. So a decision that starts using a new nat operation fails to
    BUILD, loudly, instead of extracting it as peano recursion (O(n) in a timestamp) or
    silently on a narrower type. *)

(* ================================================================= *)
(* Extraction Configuration                                           *)
(* ================================================================= *)

(** Inline small helper functions for performance. *)
Extraction Inline cap_eqb.
Extraction Inline cap_in_list.
Extraction Inline is_observability.
Extraction Inline directive_tag.

(** Do NOT inline these; they are the public API. *)

(* ================================================================= *)
(* Phase E1: TrustSpec Pure Functions                                  *)
(* ================================================================= *)

(** These are the primary extraction targets. All are pure functions
    with no Section parameters, no axioms, and no Prop components.
    They compute governance decisions directly. *)

(* ================================================================= *)
(* Phase E2: InterpreterSpec (Functor over Hash)                       *)
(* ================================================================= *)

(** InterpreterSpec.v uses Section variables:
      Variable Hash : Type.
      Variable genesis_hash : Hash.
      Variable compute_hash : string -> Hash -> Hash.

    These extract as an OCaml functor:
      module type HashSig = sig
        type t
        val genesis : t
        val compute : char list -> t -> t
      end

      module MakeInterpreter (H : HashSig) = struct
        type interpreter_state = { ... }
        let interp_directive = ...
      end

    The functor is instantiated with a concrete SHA-384 module
    in hash_sha256.ml (not extracted; hand-written OCaml). The proof is
    parametric over any collision-resistant HashSig; the ledger chain uses
    SHA-384 for stronger long-lived collision resistance (GAP-619). *)

(* ================================================================= *)
(* Phase E3: Capability Algebra                                        *)
(* ================================================================= *)

(** CapSet operations from EffectAlgebra.v.
    CapSet = Capability -> bool is a function type in OCaml.
    cap_empty, cap_singleton, cap_union, cap_full are all
    pure functions. *)

(** allowed_cap_set from CapabilityComposition.v.
    Converts trust level + declared caps to a CapSet.
    Pure function, no Section parameters. *)

(* ================================================================= *)
(* Extraction Directives                                               *)
(* ================================================================= *)

(** Extract everything into a single OCaml file.
    The file will contain:
    - Data types (Capability, TrustLevel, DirectiveE, etc.)
    - Pure functions (capability_allowed, trust_at_least, etc.)
    - InterpreterSpec as a functor
    - CapSet operations *)

(** Set the extraction language. *)
Set Extraction AccessOpaque.

(** ONE REALIZER FOR [nat], FOR THE WHOLE KERNEL: OCaml [int64] (GAP-6575, GAP-6605).

    Every [nat] the kernel decides over is a number from the world, not a small index: a
    budget amount (a token count, a byte count, micro-USD under kernel-money-unit:1), a
    record-clock timestamp in epoch MILLISECONDS (about 1.8e12 today) and a freshness window
    in the same unit, a sensor sequence number that is monotonic for the life of a
    registration, a quorum threshold and the count it is compared with. ExtrOcamlNatInt
    realizes [nat] as OCaml [int], whose width is the TARGET's: 63-bit in the native NIF and
    CLI, 31-bit under wasm_of_ocaml. So the WASI kernel (kore_kernel_cli.wasi.wasm) answered
    ERR for every budget at or past 2^30 (GAP-6575, about 1,073 USD) and for every real sense
    envelope (GAP-6605: an epoch-ms [received_at] is past 2^30), while the native kernel
    decided both; and the NIF, handing a 64-bit Erlang integer to a 63-bit [int] with
    [Val_long], turned a [received_at] of 2^62 into a negative number and answered [stale] for
    a fresh envelope. The same proof had three domains.

    GAP-6575 first re-mapped [nat] for the budget decision alone, by a separate extraction
    command. That left the sense admission, the quorum and the vocabulary on [int], i.e. one
    rule per module and a width that depended on which module a number happened to live in.
    The kernel now has ONE rule: [nat] is [int64] (boxed, 64-bit on every target,
    wasm_of_ocaml included), for every module this file extracts. The NIF, the native CLI and
    the WASI artifact run the same extracted code over the same type, so no two of them can
    differ in domain, and no future decision can be extracted narrow by default.

    Soundness of the realizer: [nat] on [0, 2^63) maps to non-negative [int64] exactly; [<=?]
    to a signed compare and [=?] to [Int64.equal] (exact for non-negative values); [Nat.min]
    to the smaller by that compare; [S] to [Int64.succ] and [+] to [Int64.add], exact while
    the result stays below 2^63. That is the realizer's one assumption, and the boundary
    discharges it before the kernel runs: every wire (kore_wire.ml, the C NIF, the Elixir
    mirror in MashinCore.Kore) refuses a value outside [0, 2^63) and refuses inputs whose sums
    the decision computes could pass [Int64.max_int] ([spent + reserve] for a budget;
    [received_at + window] and [source_time + window] for a sense), answering ERR / :error,
    which no caller reads as an admission. The values the kernel builds itself are bounded far
    below that: a trust value is 0..5, a list length is a count of entries in memory.

    Every spelling of each operation the extracted decisions reach is re-mapped (both the
    Init.Nat constants and the PeanoNat ones ExtrOcamlNatInt realizes as polymorphic
    [(<=)] / [(+)]), and inlined, so no stray [Nat.ml] module appears and no operation is
    extracted as peano recursion over a timestamp. *)
Extract Inductive nat => "int64" [ "0L" "Int64.succ" ]
  "(fun fO fS n -> if Int64.equal n 0L then fO () else fS (Int64.pred n))".
Extract Inlined Constant Coq.Init.Nat.leb => "(fun a b -> Int64.compare a b <= 0)".
Extract Inlined Constant Coq.Arith.PeanoNat.Nat.leb => "(fun a b -> Int64.compare a b <= 0)".
Extract Inlined Constant Coq.Init.Nat.eqb => "Int64.equal".
Extract Inlined Constant Coq.Arith.PeanoNat.Nat.eqb => "Int64.equal".
Extract Inlined Constant Coq.Init.Nat.add => "Int64.add".
Extract Inlined Constant Coq.Arith.PeanoNat.Nat.add => "Int64.add".
Extract Inlined Constant Coq.Arith.PeanoNat.Nat.min =>
  "(fun a b -> if Int64.compare a b <= 0 then a else b)".

(** Write the extracted .ml/.mli to extracted/, the ONE directory the dune library
    and the C/NIF build read (c_src/Makefile E := .../extracted).

    This path is resolved against coqc's WORKING DIRECTORY, so it must not start
    with "../". It used to, on the belief that coqc runs from theories/ "per
    extract.sh"; extract.sh no longer exists and coq_makefile runs coqc from the
    proof root, so "../extracted" wrote to coq/extracted/ -- a SECOND committed
    copy of a derived artifact, which promptly diverged from the consumed one
    (GAP-1342 / GAP-1866). The bare name lands in the consumed directory from the
    proof root and cannot silently write outside the proofs.

    Newer Coq defaults the output to the .v's directory (theories/), which would
    leave the build reading stale cached files, so the setting stays explicit.

    coq_extraction_parity_test.exs enforces both halves: no duplicate directory,
    and no "../" in this path. *)
Set Extraction Output Directory "extracted".

(** Extract data types. *)

(* --- Directives data model --- *)
Extract Inductive bool => "bool" ["true" "false"].
Extract Inductive option => "option" ["Some" "None"].
Extract Inductive list => "list" ["[]" "(::)"].
Extract Inductive prod => "( * )" ["(,)"].
Extract Inductive unit => "unit" ["()"].
Extract Inductive sumbool => "bool" ["true" "false"].

(* --- Capability and TrustLevel as OCaml variants --- *)

(** We want clean OCaml variant types, not nested matches.
    The default extraction handles Inductive types well. *)

(* ================================================================= *)
(* The Extraction Commands                                             *)
(* ================================================================= *)

(** Separate extraction for each phase, all to the same directory. *)

(** Phase E1: TrustSpec core functions *)
Separate Extraction
  (* Types *)
  Capability
  TrustLevel
  cap_eqb
  cap_eqb_refl

  (* Directive -> Capability mapping *)
  capability_for_directive
  is_observability
  directive_tag

  (* Trust ordering *)
  trust_value
  trust_at_least

  (* Capability check *)
  cap_in_list
  untrusted_caps
  tested_caps
  capability_allowed

  (* InterpreterSpec types and functions *)
  InterpreterState
  DenialReason
  StepResult
  init_state
  interp_directive
  AnyDirective
  interp_any_directive
  interp_directives

  (* CapSet operations *)
  CapSet
  cap_empty
  cap_singleton
  cap_union
  cap_full
  cap_subseteq

  (* CapabilityComposition *)
  trust_le
  trust_max
  trust_min
  allowed_cap_set

  (* Directive data types for completeness *)
  HttpMethod
  FileOperation
  MemoryOperation
  WebSocketOperation
  GovernanceStage
  DirectiveE
  LLMCallParams
  LLMResponse
  HTTPRequestParams
  HTTPResponse
  FileOpParams
  FileResult
  CallMachineParams
  CallMachineResult
  MemoryOpParams
  MemoryResult
  DBOpParams
  DBResult
  ExecOpParams
  ExecResult
  RecordStepParams
  BroadcastParams
  EmitEventParams
  GraphQLRequestParams
  WebSocketOpParams
  WebSocketResult
  MCPCallParams

  (* GOVERNED PERCEPTION (step 5a, 2026-10-05): the inbound vocabulary. The
     sense envelope (the admission request), the sensor registration scope,
     the refusal reasons, the admission decision type, the catch-up policy
     and the six recorded outcome kinds with their ledger tags. These are
     the types the runtime's ingress (plan step 1c) DERIVES from; the
     Elixir side never hand-lists them (coq_extraction_parity_test). *)
  SenseClass
  sense_class_tag
  sense_class_eqb
  SenseRefusal
  sense_refusal_tag
  SenseEnvelope
  SensorScope
  AdmissionDecision
  CatchUpPolicy
  catch_up_policy_tag
  SenseEventKind
  sense_event_tag
  SenseEvent
  admission_request_tag

  (* Parametric capability model (vocabulary as data): the proved,
     extensible mechanism. Extracts as generic OCaml functions taking the
     vocabulary (eqb / subsumes / baseline sets) as arguments. This is the
     reference the token-based C kernel and the Elixir fallback must match. *)
  TrustSpecParam.cap_member
  TrustSpecParam.capability_allowed
  TrustSpecParam.cap_granted
  TrustSpecParam.capability_allowed_h
  TrustSpecParam.directive_allowed

  (* Parametric resource-radius model (GAP-1214): the proved radius
     mechanism, resource vocabulary as data. Generic OCaml functions
     taking the covering relation as an argument. *)
  ResourceRadius.radius_allows
  ResourceRadius.within_radius
  ResourceRadius.effective_radius_allows
  ResourceRadius.composed_radius_allows
  ResourceRadius.capability_allowed_r
  ResourceRadius.capability_allowed_rc

  (* Canonical runtime vocabulary as concrete (parameter-free) decision
     functions + its hierarchy data. The C/NIF kernel calls these. *)
  RuntimeVocab.RuntimeVocab.edges
  RuntimeVocab.RuntimeVocab.subsumes
  RuntimeVocab.RuntimeVocab.untrusted_caps
  RuntimeVocab.RuntimeVocab.tested_caps
  RuntimeVocab.RuntimeVocab.rv_cap_granted
  RuntimeVocab.RuntimeVocab.rv_capability_allowed
  RuntimeVocab.RuntimeVocab.rv_cap_effective
  RuntimeVocab.RuntimeVocab.rv_required_cap
  (* The kernel is total over directive tags (kore-unknown-directive-fail-closed:1): the
     three-way verdict (requires / no capability / unknown) and the non-effect family it is
     decided from. The NIF, the CLIs and the WASI artifact answer through rv_tag_verdict, and
     MashinCore.Kore.non_effect_directives/0 is read from rv_non_effect_tags in this output. *)
  RuntimeVocab.RuntimeVocab.rv_non_effect_tags
  RuntimeVocab.RuntimeVocab.rv_tag_verdict
  RuntimeVocab.RuntimeVocab.rv_directive_allowed

  (* Radius decision on the string vocabulary (GAP-1214). rv_radius_allowed
     is the full cloud gate: capability AND (declared radius INTERSECT
     tenant ceiling). The C/NIF kernel and the Kore Elixir fallback must
     stay byte-equivalent to these (the parity gate is the referee). *)
  RuntimeVocab.RuntimeVocab.res_covers
  RuntimeVocab.RuntimeVocab.rv_radius_allows
  RuntimeVocab.RuntimeVocab.rv_within_radius
  RuntimeVocab.RuntimeVocab.rv_effective_radius_allows
  RuntimeVocab.RuntimeVocab.rv_composed_radius_allows
  RuntimeVocab.RuntimeVocab.rv_radius_allowed

  (* Governed perception (step 5a): the sense kind vocabulary with classes
     (the model's authority for what the kernel admits), the subscriber-side
     grant on the `sense.<kind>` verb, THE DELIVERY DECISION
     rv_sense_delivery_allowed (GAP-6369: the admission's organization
     against the subscriber's, and the grant; total, never delivers across
     the boundary, never widens the grant), and THE ADMISSION DECISION
     rv_admit_sense (total, default-deny, no amplification: proved in
     RuntimeVocab.v) with the boolean spec rv_admit_checks it is proven
     equivalent to. The ingress code (1c) and the bus call these through
     the seam and the Elixir mirror must stay byte-equivalent. *)
  RuntimeVocab.RuntimeVocab.sense_kinds
  RuntimeVocab.RuntimeVocab.sense_class_of
  RuntimeVocab.RuntimeVocab.sense_known
  RuntimeVocab.RuntimeVocab.rv_app_kind
  RuntimeVocab.RuntimeVocab.rv_kind_class
  RuntimeVocab.RuntimeVocab.rv_sense_verb
  RuntimeVocab.RuntimeVocab.rv_sense_subscription_allowed
  RuntimeVocab.RuntimeVocab.rv_sense_delivery_allowed
  RuntimeVocab.RuntimeVocab.rv_find_sensor
  RuntimeVocab.RuntimeVocab.rv_in_scope
  RuntimeVocab.RuntimeVocab.rv_fresh
  RuntimeVocab.RuntimeVocab.rv_seen
  RuntimeVocab.RuntimeVocab.rv_admit_sense
  RuntimeVocab.RuntimeVocab.rv_admit_checks
  (* Proof obligation 5 of ADR 2026-10-23 (GAP-7643, ruling
     kit-perception-widening-regrant:1): the kernel folds the vocabulary-change
     LOG itself (rv_vocabulary_of: first install, upgrade, grant, removal; the
     widening is decided here, never read from a host label) and decides
     admission and the subscription grant over it. The string door, the NIF
     and the WASI kernel call rv_admit_sense_vlog. *)
  RuntimeVocab.RuntimeVocab.rv_apply_vocab
  RuntimeVocab.RuntimeVocab.rv_vocabulary_of
  RuntimeVocab.RuntimeVocab.rv_vocab_classes
  RuntimeVocab.RuntimeVocab.rv_vocab_log_classes
  RuntimeVocab.RuntimeVocab.rv_admit_sense_vlog
  RuntimeVocab.RuntimeVocab.rv_sense_subscription_allowed_vlog

  (* Multi-approval quorum decision (GAP-1579): the string-instantiated,
     parameter-free decision functions the Kore NIF calls. qs_admit_approval
     answers "may this approval count" (duplicate first, then allowlist);
     satisfied_count answers "is the quorum satisfied" over the accumulated
     COUNT (satisfied_count_eq proves the count is the same decision as the
     list); qs_matched_role names the authority a receipt records. The
     Elixir fallback (MashinCore.Kernel.Quorum) must stay byte-equivalent --
     the kore.ex parity self-check is the referee. *)
  Quorum.refusal
  Quorum.verdict
  Quorum.satisfied_count
  Quorum.qs_role_allowed
  Quorum.qs_matched_role
  Quorum.qs_admit_approval
  Quorum.qs_accumulate
  Quorum.qs_satisfied
  Quorum.qs_run_gate
  (* The run-ask requester rule (GAP-7193, approval-policy-plane:4 (b)): may this answerer's
     person answer an ask this requester's person raised. Proved in Quorum.v
     (qs_requester_never_self_approves, qs_not_requester_refuses_only_the_requester). The
     Elixir fallback (MashinCore.Kore.ask_not_requester_fallback/2) must stay equivalent. *)
  Quorum.qs_not_requester

  (* The budget admission decision (GAP-6534): one function for every budget the runtime
     enforces (reservation form for tokens, pre-check form, reserve = 1, for money cost;
     budget-kernel-admission-form:1) and the min-composition of limits. Proved in
     BudgetAdmission.v: budget_admit_iff, budget_deny_only_halt, budget_denied_stays_denied,
     budget_reserve_monotone, budget_effective_limit_narrows, budget_no_overdraft,
     budget_overshoot_bounded, budget_run_monotone. The Elixir fallback
     (MashinCore.Kore.budget_admit_fallback/4) must stay equivalent; the exam is the referee.
     GAP-6575 extracted it by a separate command with its own nat realizer; since GAP-6605 the
     whole kernel has that realizer, so it is back in this list. *)
  BudgetAdmission.OnExceed
  BudgetAdmission.BVerdict
  BudgetAdmission.budget_admit
  BudgetAdmission.effective_limit


  (* The guardrail verdict (GAP-6534): the per-rule disposition (finding x
     on_violation x rail) and the in-order first-halt fold. The detectors and the
     redaction transform stay outside. Reached by the guard_verdict NIF and the
     kore_kernel_cli guard_verdict verb; the Elixir mirror in kore.ex must stay
     byte-equivalent (the parity exam is the referee). *)
  GuardrailVerdict.disposition
  GuardrailVerdict.verdict_from
  GuardrailVerdict.guard_verdict

  (* The flow decision (GAP-7178): labelled data, the channel it would leave on, the hold.
     Reached by the flow_decide NIF through Flow_wire; Governance.Flow.decide/5 is the
     Elixir mirror the parity exam holds to it. *)
  FlowDecision.FVerdict
  FlowDecision.find_channel
  FlowDecision.is_internal
  FlowDecision.low_channel
  FlowDecision.flow_decide


  (* The one verdict (lane L2690): the kernel's required stages per chain and decide. Reached by
     decide_nif and issue_decided_nif through Decide_wire; the Elixir mirror is the parity
     exam's other side only, it decides nothing. *)
  GovernanceDecide.Objection
  GovernanceDecide.Refusal
  GovernanceDecide.Verdict
  GovernanceDecide.required_stages
  GovernanceDecide.inputs_for
  GovernanceDecide.decide

  (* The decision slip (lane L2230): issue only from the kernel's combined Allow over the stage
     inputs and the recorded allow read from the chain (lane L2690), verify for exactly the
     presented directive. Reached by issue_decided_nif / verify_slip_nif through Slip_wire;
     there is NO Elixir mirror, a slip is judged only here. *)
  DecisionSlip.SlipVerdict
  DecisionSlip.issue_decided
  DecisionSlip.verify
  (* Lane L2884: what the door presents, an absent slip included, is judged here too. *)
  DecisionSlip.verify_presented

  (* The run checker (GAP-7821): plan, record, laws, verdict, the kind vocabulary the
     population gate reads, and valid_run itself. Reached by the valid_run NIF and the
     kore_kernel_cli / kore_kernel_cli_wasi valid_run verb through Run_wire, the one decoder. *)
  RunSequencing.KindClass
  RunSequencing.PStep
  RunSequencing.Plan
  RunSequencing.Ev
  RunSequencing.Rec
  RunSequencing.Law
  RunSequencing.Verdict
  RunSequencing.step_kind_names
  RunSequencing.kind_class
  RunSequencing.valid_run

  (* The indexed run checker (GAP-7821, lane L1035), proved equal to valid_run. Run_wire calls
     it; valid_run stays extracted as the reference the equivalence is stated against. *)
  RunSequencingIndexed.valid_run_indexed

  (* Egress and rate admission (GAP-6534 item 3): the host wall's decision over the
     declared patterns and the classified host(s), and the rate decision over the window
     count. Reached by the egress_admit / rate_admit NIFs and kore_kernel_cli verbs through
     Egress_wire; the Elixir mirror in kore.ex must stay byte-equivalent (the parity exam is
     the referee). *)
  EgressAdmission.HostClass
  EgressAdmission.Pattern
  EgressAdmission.EVerdict
  EgressAdmission.egress_admit
  EgressAdmission.RVerdict
  EgressAdmission.rate_admit

  (* The trust cap (GAP-6534 T2.2): which side of one cap stands (level, ceiling, the
     Untrusted floor for an unknown ceiling, or refuse for an unknown level). Reached by the
     trust_cap NIF and the kore_kernel_cli trust_cap verb. *)
  TrustCap.trust_cap

  (* The promotion decisions (GAP-6534 T2.4): who approves in the pipeline
     (pg_resolve_approver, proved equal to FormalVerificationEvolution.approval_granted) and
     whether the structural gate admits a version (pg_admit). Reached by the
     promotion_approver / promotion_admit NIFs and kore_kernel_cli verbs. *)
  PromotionGate.pg_resolve_approver
  PromotionGate.pg_admit

  (* The computer-fork vocabulary (computer-fork:12 (a), lane L986): the tag lists only,
     to extracted/ForkVocab.ml, a module no NIF or WASI library links. MashinCore.Kore.
     ExtractedVocab decodes them and the Kore parity exam holds the runtime twin to them
     by name. The admission decision (RuntimeVocab.rv_fork_admit) is NOT extracted here:
     it joins the kernel with the runtime build step computer-fork:12 gates. *)
  ForkVocab.fork_effect_mode_tags
  ForkVocab.fork_perception_mode_tags
  ForkVocab.fork_lineage_tag
  ForkVocab.fork_verdict_tags
  (* computer-fork:13 (a), GAP-7967: the live classes of a sealed fork (the model call),
     decoded by ExtractedVocab as the family sealed_live_class. *)
  ForkVocab.fork_sealed_live_tags

  (* Authority withdrawal (GAP-5202, lane L1012): the tag lists and the decision table, to
     extracted/WithdrawalVocab.ml, a module no NIF or WASI library links. MashinCore.Kore.
     ExtractedVocab decodes them; MashinCore.Governance.Withdrawal decides with the table, and
     the Kore parity exam holds the runtime's vocabulary twin to the tags by name. *)
  WithdrawalVocab.withdrawal_request_kind_tags
  WithdrawalVocab.withdrawal_standing_tags
  WithdrawalVocab.withdrawal_grant_state_tags
  WithdrawalVocab.withdrawal_verdict_tags
  WithdrawalVocab.withdrawal_record_tag
  WithdrawalVocab.withdrawal_decision_table
  (* Lane L2853 (kernel-sole-decider:1, worklist step 1): the decision itself, not only its
     table. [wd_row] (each row evaluates [wd_decide]) and the enumerations its input is drawn
     from reach the kernel NIF through Vocab_wire, so the withdrawal verdict is the extracted
     function's answer, computed in the kernel library. [withdrawal_decision_table_is_the_decision]
     is the proof that the rows are the table; no new proof. The enumerations, not [all_inputs]:
     [all_inputs] is a flat_map, which would grow the shared extracted List module the WASI kernel
     and the CLI also build from. *)
  WithdrawalVocab.all_request_kinds
  WithdrawalVocab.all_standings
  WithdrawalVocab.all_grant_states
  WithdrawalVocab.wd_row

  (* Standing goals (lane L1106): the tag lists and the three decision tables, to
     extracted/GoalVocab.ml, a module no NIF or WASI library links. MashinCore.Kore.ExtractedVocab
     decodes them; MashinCore.Governance.StandingGoal decides with the tables. *)
  GoalVocab.goal_status_tags
  GoalVocab.goal_role_tags
  GoalVocab.goal_named_tags
  GoalVocab.goal_run_verdict_tags
  GoalVocab.goal_act_tags
  GoalVocab.goal_principal_tags
  GoalVocab.goal_served_tags
  GoalVocab.goal_act_verdict_tags
  GoalVocab.goal_rule_tags
  GoalVocab.goal_declared_tags
  GoalVocab.goal_gate_verdict_tags
  GoalVocab.goal_record_tag
  GoalVocab.goal_run_decision_table
  GoalVocab.goal_act_decision_table
  GoalVocab.goal_gate_decision_table
  GoalVocab.goal_attendance_tags
  GoalVocab.goal_unattended_grant_tags
  GoalVocab.goal_wake_verdict_tags
  GoalVocab.goal_wake_decision_table
  GoalVocab.goal_registered_tags
  GoalVocab.goal_agency_tags
  GoalVocab.goal_inherited_tags
  GoalVocab.goal_role_decision_table
  (* Lane L2853 (kernel-sole-decider:1, worklist step 1): the five decisions themselves. Each
     family's input enumerations and row function (the row evaluates gr_decide, ga_decide,
     gg_decide, gr_role or gw_decide) reach the kernel NIF through Vocab_wire, so a goal verdict
     is the extracted function's answer, computed in the kernel library. The
     *_decision_table_is_the_decision theorems prove the rows are the tables; no new proof. *)
  GoalVocab.all_roles
  GoalVocab.all_named
  GoalVocab.run_row
  GoalVocab.all_acts
  GoalVocab.all_principals
  GoalVocab.all_served
  GoalVocab.act_row
  GoalVocab.all_rules
  GoalVocab.all_declared
  GoalVocab.gate_row
  GoalVocab.all_registered
  GoalVocab.all_agencies
  GoalVocab.all_attendances
  GoalVocab.all_inherited
  GoalVocab.role_row
  GoalVocab.all_ugrants
  GoalVocab.wake_row

  (* The S2 widened step + fold (provable-core S3). The widened effect surface,
     its decision state + result, and the reference decision [wide_step] and fold
     [wide_interp]. Extracting these lets the kore CLI differential run the PROVEN
     fold (not the hand-written interp_directives_rv twin) against the compiled
     runtime decision path. *)
  MaintainCharterWidened.RuntimeEffect
  MaintainCharterWidened.ApprovalState
  MaintainCharterWidened.ResumeKind
  MaintainCharterWidened.WDenial
  MaintainCharterWidened.WState
  MaintainCharterWidened.WStepResult
  MaintainCharterWidened.advance
  MaintainCharterWidened.wide_step
  MaintainCharterWidened.wide_interp
.
