(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * Directives: The Directive Event Type

    Formalizes Definition 2 (Directive) from the paper as an ITrees
    event type. Each directive variant declares an intended effect
    and specifies the type of result it expects.

    In the paper:
      D = LLMCall(...) | HTTPRequest(...) | FileOp(...) | ...

    In ITrees:
      An event type [E : Type -> Type] maps each event to its
      response type. [DirectiveE R] means "a directive that,
      when handled, produces a value of type R." *)

From MashinGov Require Import Prelude.

(** ** Directive Parameters

    Each directive carries structured parameters describing
    the intended effect. We abstract these as records. *)

(** LLM inference request *)
Record LLMCallParams := mk_llm_call {
  llm_model   : string;
  llm_system  : string;
  llm_user    : string;
}.

(** HTTP request *)
Inductive HttpMethod := GET | POST | PUT | DELETE | PATCH.

Record HTTPRequestParams := mk_http_request {
  http_method  : HttpMethod;
  http_url     : string;
  http_body    : option string;
}.

(** File operation *)
Inductive FileOperation := FileRead | FileWrite | FileDelete.

Record FileOpParams := mk_file_op {
  file_operation : FileOperation;
  file_path      : string;
  file_content   : option string;
}.

(** Machine call (invoke another machine) *)
Record CallMachineParams := mk_call_machine {
  callee_machine : string;
  callee_inputs  : list (string * string);
}.

(** Memory operation (semantic storage) *)
Inductive MemoryOperation := MemStore | MemRecall | MemForget.

Record MemoryOpParams := mk_memory_op {
  mem_operation : MemoryOperation;
  mem_key       : string;
  mem_value     : option string;
}.

(** Database operation *)
Record DBOpParams := mk_db_op {
  db_query  : string;
  db_params : list string;
}.

(** Shell execution *)
Record ExecOpParams := mk_exec_op {
  exec_command : string;
  exec_args    : list string;
}.

(** Step recording *)
Record RecordStepParams := mk_record_step {
  record_run_id   : string;
  record_name     : string;
  record_output   : string;
}.

(** Broadcast event *)
Record BroadcastParams := mk_broadcast {
  broadcast_event : string;
}.

(** Emit event *)
Record EmitEventParams := mk_emit_event {
  emit_type    : string;
  emit_payload : string;
}.

(** GraphQL request *)
Record GraphQLRequestParams := mk_graphql_request {
  graphql_url   : string;
  graphql_query : string;
  graphql_vars  : list (string * string);
}.

(** WebSocket operation *)
Inductive WebSocketOperation := WSConnect | WSSend | WSClose.

Record WebSocketOpParams := mk_websocket_op {
  ws_operation : WebSocketOperation;
  ws_url       : string;
  ws_payload   : option string;
}.

Record WebSocketResult := mk_websocket_result {
  ws_result_data : option string;
}.

(** MCP (Model Context Protocol) call *)
Record MCPCallParams := mk_mcp_call {
  mcp_server : string;
  mcp_tool   : string;
  mcp_args   : list (string * string);
}.

(** ** The Directive Event Type

    This is the signature functor F from the paper (Definition 4.3).
    Each constructor maps a directive to its response type.

    In the paper's notation:
      F(X) = Sum_{d in D} Params(d) x X

    In Coq/ITrees, we use a GADT-style definition where the
    index type specifies the response. *)

(** Abstract result types for each directive kind *)
Record LLMResponse := mk_llm_response {
  llm_response_text : string;
}.

Record HTTPResponse := mk_http_response {
  http_status : nat;
  http_response_body : string;
}.

Record FileResult := mk_file_result {
  file_result_data : option string;
}.

Record CallMachineResult := mk_call_machine_result {
  call_result_data : string;
}.

Record MemoryResult := mk_memory_result {
  mem_result_data : option string;
}.

Record DBResult := mk_db_result {
  db_rows : list (list string);
}.

Record ExecResult := mk_exec_result {
  exec_exit_code : nat;
  exec_stdout    : string;
}.

(** The directive event type. Each variant specifies its
    parameter type and its response type. *)
Inductive DirectiveE : Type -> Type :=
  | LLMCall       : LLMCallParams       -> DirectiveE LLMResponse
  | LLMCallStream : LLMCallParams       -> DirectiveE LLMResponse
  | HTTPRequest   : HTTPRequestParams    -> DirectiveE HTTPResponse
  | FileOp        : FileOpParams         -> DirectiveE FileResult
  | CallMachine   : CallMachineParams    -> DirectiveE CallMachineResult
  | MemoryOp      : MemoryOpParams       -> DirectiveE MemoryResult
  | DBOp          : DBOpParams           -> DirectiveE DBResult
  | ExecOp        : ExecOpParams         -> DirectiveE ExecResult
  | RecordStep    : RecordStepParams     -> DirectiveE unit
  | Broadcast     : BroadcastParams      -> DirectiveE unit
  | EmitEvent     : EmitEventParams      -> DirectiveE unit
  | GraphQLRequest : GraphQLRequestParams -> DirectiveE HTTPResponse
  | WebSocketOp   : WebSocketOpParams    -> DirectiveE WebSocketResult
  | MCPCall       : MCPCallParams        -> DirectiveE CallMachineResult.

(** ** Executor Programs

    An executor's output is an interaction tree over [DirectiveE].
    This is the free monad [Free(F, Result)] from the paper
    (Definition 4.4).

    - [Ret v] is [Pure(v)] in the paper: a pure value.
    - [Vis (d, k)] is [Op(d, params, k)]: a directive with
      a continuation. *)

Definition executor_program (R : Type) : Type := itree DirectiveE R.

(** ** Effect Events

    The target of interpretation. These represent actual I/O
    operations that the interpreter performs. We model them
    abstractly since our proofs are about the governance
    structure, not the I/O implementation. *)

Inductive IOE : Type -> Type :=
  | PerformIO : forall (R : Type), string -> IOE R.

(** ** Governance Events

    Events emitted by the governance pipeline itself:
    trust checks, permission checks, provenance recording, etc.
    These are the governance stages from Definition 3 in the paper. *)

Inductive GovernanceStage :=
  | TrustCheck
  | PermissionCheck
  | PhaseValidation
  | PreHooks
  | Guardrails
  | ProvenanceRecord
  | EventBroadcast.

Inductive GovE : Type -> Type :=
  | GovCheck : GovernanceStage -> GovE bool.

(** The combined event type for governed execution:
    governance checks + actual I/O. *)
Definition GovIOE := GovE +' IOE.

(** ** Directive Classification

    Helper to classify directives. The paper distinguishes
    directives that require governance (effect-producing) from
    those that are metadata-only. *)

Definition directive_tag {R : Type} (d : DirectiveE R) : string :=
  match d with
  | LLMCall _       => "llm_call"
  | LLMCallStream _ => "llm_call_stream"
  | HTTPRequest _   => "http_request"
  | FileOp _        => "file_op"
  | CallMachine _   => "call_machine"
  | MemoryOp _      => "memory_op"
  | DBOp _          => "db_op"
  | ExecOp _        => "exec_command"
  | RecordStep _    => "record_step"
  | Broadcast _     => "broadcast"
  | EmitEvent _     => "emit_event"
  | GraphQLRequest _ => "graphql_request"
  | WebSocketOp _   => "websocket_op"
  | MCPCall _       => "mcp_call"
  end.

(* ================================================================= *)
(* Perception: the inbound mirror of a directive (step 5a, 2026-10-05) *)
(* ================================================================= *)

(** ** Senses: the admission request and the recorded outcome kinds

    docs/architecture/2026-10-05_ADR_GOVERNED_PERCEPTION.md (accepted
    2026-10-05) and docs/specs/2026-10-05_SENSOR_API_CONTRACT.md. A sense
    is the MIRROR of an effect: an inbound request, typed from one
    vocabulary, decided at ingress by a kernel decision, and recorded in
    the same chain as effects. This block adds the vocabulary the model
    needs and nothing that the runtime has not been ruled to carry.

    WHY THE SHAPE IS WHAT IT IS (decided by what the completeness fold
    needs, not guessed in Elixir; plan step 5a.2):

    The completeness fold is [LedgerConnection.trace_to_ledger] -- the hash
    chain built over a [list TraceEvent] -- and its completeness lemma says
    every event IN the trace has a ledger entry carrying it. So the twin
    theorem [perception_completeness] (step 5b) needs every sense outcome
    to BE a trace event, one event per outcome, carrying in the event
    itself everything the row must hold: the kind, the sensor, the
    sequence number and the outcome with its reason / subscriber / grant /
    lateness. The outcome is therefore an INDUCTIVE ([SenseEventKind]) with
    exactly the kinds the ADR names, so that "silent" is not representable
    and totality is a destruct. Concretely:

    - [SenseAdmitted received_at late] and [SenseRefused reason] are the
      two INGRESS rows: one envelope, exactly one of them (the admission
      decision is total, [RuntimeVocab.rv_admit_sense_total]). The admitted
      row carries the record's clock at arrival (the sense's time for every
      downstream purpose, contract section 3). Refusal is a RECORDED row
      with its reason, never silence (Invariant 9).

    - [SenseSubscribed subscriber granted] is the SUBSCRIPTION row: the
      grant decision the bus takes when a machine subscribes to a kind
      (ADR decision 4 / runtime row "EventBus: at subscription: kernel
      grant check for granted kinds (recorded)"), carrying the kernel's
      answer [RuntimeVocab.rv_sense_subscription_allowed]. Added in step 5b
      (2026-10-05): the verifier's second cardinality ("every delivery of a
      granted kind has a preceding grant decision") is a statement about a
      ROW that precedes the delivery, so the decision must be a row of its
      own; folding it into the delivery row would make the cardinality
      trivially true and prove nothing. The row's identity is the kind
      (sensor and seq are not applicable and are recorded empty / 0).

    - late is a FLAG on the admission row, not a kind of its own, because
      the verifier's first cardinality ("every delivered sense has an
      ingress decision") counts ONE ingress row per envelope; a second row
      per late envelope would break that count. Lateness against the kind's
      latency grade is decided at the same instant from the same inputs as
      admission (received_at vs source_time), so it belongs to that row.

    - [SenseDelivered subscriber granted] is the DELIVERY row: one per
      (admitted sense, subscription), carrying the kernel's grant decision
      so that "a granted kind is not delivered to a machine that does not
      name it and the refusal is recorded" is a row with granted = false,
      not an absence (contract section 13).

    - [SenseLate], [SenseSkipped], [SenseCoalesced] are the CATCH-UP rows:
      one per (sense that arrived while the subscriber could not run,
      subscription), chosen by the subscription's [CatchUpPolicy]:
      run_on_wake delivers each in order ([SenseLate] -- it IS a delivery,
      so it carries the grant decision like [SenseDelivered]); coalesce
      delivers the latest ([SenseLate]) and records each replaced
      individual as [SenseCoalesced into_seq] naming what replaced it;
      skip records [SenseSkipped] for each. This is the second half of the
      contract's lateness ("arrived after a subscription's wake"), which is
      subscription-relative and so cannot sit on the per-envelope admission
      row -- that is why BOTH a flag and a kind exist, and they mean
      different things.

      A [SenseLate subscriber false] row is a late sense that was NOT
      consumed by that row. The fold writes it when the identity was never
      admitted or the subscriber never granted; the runtime ALSO writes it
      when a delivered sense reached a subscriber that could not run (paused,
      released, the server paused: GAP-6370, ruled 2026-10-06), with the
      reason the row's own field. "Held because the consumer could not run"
      IS "arrived while the subscriber could not run", so the hold reuses
      this kind rather than adding an eighth: the sense stays pending and the
      wake writes its [SenseLate subscriber true] when it is consumed
      ([PerceptionMediation.late_ungranted_not_consumed] pins that the
      held row is not a consumption).

    The admission REQUEST carries what the host sees before it trusts
    anything: the envelope fields the contract names (kind, class, sensor
    identity and computer, seq, source_time) plus the signature-verified
    bit as an INPUT (Ed25519 verification is abstracted exactly as
    StandingAuthenticity.v abstracts it). Time is a [nat] tick of the
    record's clock; the model needs only ordering and distance. *)

(** The two sensitivity classes of the vocabulary (contract section 4):
    [Ambient] kinds carry no personal content by construction and need
    only a subscription; [Granted] kinds carry personal content and may be
    received only by a machine whose document names the kind. *)
Inductive SenseClass := Ambient | Granted.

Definition sense_class_tag (c : SenseClass) : string :=
  match c with
  | Ambient => "ambient"
  | Granted => "granted"
  end.

Definition sense_class_eqb (a b : SenseClass) : bool :=
  match a, b with
  | Ambient, Ambient => true
  | Granted, Granted => true
  | _, _ => false
  end.

(** The refusal reasons the contract names (sections 5b, 7 and 10a), in
    the order the host decides them. [bad_envelope] is a transport-shape
    refusal decided before an envelope exists and is not an admission
    decision; it is not here. This set is the AUTHORITY for the contract's
    closed list, and every reason in it is reachable: a reason whose path
    does not exist is not added here and not promised there. *)
Inductive SenseRefusal :=
  | UnregisteredSensor   (* no registration for sensor.id *)
  | BadSignature         (* the signature did not verify against the registered key *)
  | SensorRevoked        (* the registration is revoked (named to avoid the SessionCloseReason constructor) *)
  | ScopeViolation       (* kind outside the sensor's emit scope, wrong computer, or another organization *)
  | UnknownKind          (* kind not in the vocabulary *)
  | ClassMismatch        (* envelope class differs from the vocabulary's class *)
  | Stale                (* source_time outside the freshness window around received_at *)
  | Duplicate.           (* (sensor, seq) already accepted *)

Definition sense_refusal_tag (r : SenseRefusal) : string :=
  match r with
  | UnregisteredSensor => "unregistered_sensor"
  | BadSignature       => "bad_signature"
  | SensorRevoked      => "revoked"
  | ScopeViolation     => "scope_violation"
  | UnknownKind        => "unknown_kind"
  | ClassMismatch      => "class_mismatch"
  | Stale              => "stale"
  | Duplicate          => "duplicate"
  end.

(** The admission request: the sense envelope as the kernel sees it.
    [env_tenant] is the ADMISSION's organization (the door's: the tenant the
    admission row is written under, GAP-6369), not a wire field the sensor
    signs; a cell with no organization admits under "". *)
Record SenseEnvelope := mk_sense_envelope {
  env_kind         : string;      (* the kind string on the wire, e.g. "power.battery" *)
  env_class        : SenseClass;  (* the class the sensor claimed *)
  env_sensor       : string;      (* sensor.id *)
  env_computer     : string;      (* sensor.computer *)
  env_tenant       : string;      (* the organization the admission is taken under *)
  env_seq          : nat;         (* monotonic per registration *)
  env_source_time  : nat;         (* the sensor's clock, never the record's time *)
  env_sig_verified : bool;        (* the signature verified against the registered key (input) *)
}.

(** A sensor's registration as the kernel consults it (contract section
    5b): bound to ONE computer, to ONE organization (the one the pairing was
    approved under, GAP-6369; "" when the registration names none) and to a
    declared set of emittable kinds; revocation is state on the
    registration. *)
Record SensorScope := mk_sensor_scope {
  ss_sensor   : string;
  ss_computer : string;
  ss_tenant   : string;
  ss_kinds    : list string;
  ss_revoked  : bool;
}.

(** The admission decision: admit, or refuse with exactly one reason. *)
Inductive AdmissionDecision :=
  | Admit
  | Refuse (reason : SenseRefusal).

(** The catch-up policy a subscription declares (ADR decision 6; default
    [RunOnWake]). *)
Inductive CatchUpPolicy := RunOnWake | Coalesce | Skip.

Definition catch_up_policy_tag (p : CatchUpPolicy) : string :=
  match p with
  | RunOnWake => "run_on_wake"
  | Coalesce  => "coalesce"
  | Skip      => "skip"
  end.

(** The seven recorded outcome kinds (see the block comment above for why
    each is a kind and what it carries). *)
Inductive SenseEventKind :=
  | SenseAdmitted  (received_at : nat) (late : bool)
  | SenseRefused   (reason : SenseRefusal)
  | SenseSubscribed (subscriber : string) (granted : bool)
  | SenseDelivered (subscriber : string) (granted : bool)
  | SenseLate      (subscriber : string) (granted : bool)
  | SenseSkipped   (subscriber : string)
  | SenseCoalesced (subscriber : string) (into_seq : nat).

(** The ledger tag of each kind: the identity a row is keyed on (never
    prose; a refusal's reason rides as a second field, below). *)
Definition sense_event_tag (k : SenseEventKind) : string :=
  match k with
  | SenseAdmitted _ _  => "sense_admitted"
  | SenseRefused _     => "sense_refused"
  | SenseSubscribed _ _ => "sense_subscribed"
  | SenseDelivered _ _ => "sense_delivered"
  | SenseLate _ _      => "sense_late"
  | SenseSkipped _     => "sense_skipped"
  | SenseCoalesced _ _ => "sense_coalesced"
  end.

(** The recorded sense event: the identity of the sense (kind, sensor,
    seq) and its outcome. This is what [TraceSemantics.TE_Sense] carries
    into the trace and what the fold hashes. *)
Record SenseEvent := mk_sense_event {
  se_kind    : string;
  se_sensor  : string;
  se_seq     : nat;
  se_outcome : SenseEventKind;
}.

(** The admission request's directive tag -- the inbound twin of the
    effect tags in [directive_tag]. It names a KERNEL decision
    ([RuntimeVocab.rv_admit_sense]), not a capability exercise:
    [RuntimeVocab.rv_required_cap "sense_admit" = None] BY NAME, exactly as
    the suspension directive [await_op] is None by name. *)
Definition admission_request_tag : string := "sense_admit".

(** TOTALITY of the outcome vocabulary: every recorded sense outcome is one
    of the seven kinds. An eighth constructor makes this fail, which is the
    point -- the kinds cannot grow silently; growing them is a ruling. *)
Theorem sense_event_kind_total :
  forall k : SenseEventKind,
    (exists ra late, k = SenseAdmitted ra late) \/
    (exists r, k = SenseRefused r) \/
    (exists s g, k = SenseSubscribed s g) \/
    (exists s g, k = SenseDelivered s g) \/
    (exists s g, k = SenseLate s g) \/
    (exists s, k = SenseSkipped s) \/
    (exists s n, k = SenseCoalesced s n).
Proof.
  destruct k.
  - left. eexists. eexists. reflexivity.
  - right. left. eexists. reflexivity.
  - right. right. left. eexists. eexists. reflexivity.
  - right. right. right. left. eexists. eexists. reflexivity.
  - right. right. right. right. left. eexists. eexists. reflexivity.
  - right. right. right. right. right. left. eexists. reflexivity.
  - right. right. right. right. right. right. eexists. eexists. reflexivity.
Qed.

(** The seven tags are DISTINCT across kinds, so a row's tag names exactly one
    outcome kind. *)
Theorem sense_event_tags_distinct_kinds :
  forall k1 k2 : SenseEventKind,
    sense_event_tag k1 = sense_event_tag k2 ->
    match k1, k2 with
    | SenseAdmitted _ _, SenseAdmitted _ _ => True
    | SenseRefused _, SenseRefused _ => True
    | SenseSubscribed _ _, SenseSubscribed _ _ => True
    | SenseDelivered _ _, SenseDelivered _ _ => True
    | SenseLate _ _, SenseLate _ _ => True
    | SenseSkipped _, SenseSkipped _ => True
    | SenseCoalesced _ _, SenseCoalesced _ _ => True
    | _, _ => False
    end.
Proof.
  destruct k1; destruct k2; simpl; intros H; try exact I; discriminate H.
Qed.

(** The eight refusal reasons have DISTINCT tags, so a refused row names
    exactly one reason. *)
Theorem sense_refusal_tags_distinct :
  forall r1 r2 : SenseRefusal,
    sense_refusal_tag r1 = sense_refusal_tag r2 -> r1 = r2.
Proof. destruct r1; destruct r2; simpl; congruence. Qed.

(** The admission request's tag collides with no effect directive's tag:
    an inbound request is never mistaken for an outbound one. *)
Theorem admission_tag_is_not_a_directive_tag :
  forall R (d : DirectiveE R), directive_tag d <> admission_request_tag.
Proof. intros R d. destruct d; simpl; discriminate. Qed.

(* ================================================================= *)
(* Computer fork: the directive-level vocabulary (computer-fork:12 (a)) *)
(* ================================================================= *)

(** Founder ruling [computer-fork:12] (a), 2026-10-25: the effect mode and the fork
    lineage enter the kernel's vocabulary before any runtime code. The modes, the
    lineage event and the verdicts are declared in ForkVocab.v; this region is where they
    meet the directive vocabulary. *)
From MashinGov Require Import ForkVocab.

(** The withheld-by-mode row (D4, [computer-fork:5]): a sealed fork that reaches an
    effect it has no answer for records the directive it would have sent, IN FULL,
    with the mode that withheld it. It is the directive itself, not a summary. *)
Inductive WithheldDirective :=
  | mk_withheld : forall R, DirectiveE R -> EffectMode -> WithheldDirective.

Definition withheld_tag (w : WithheldDirective) : string :=
  match w with mk_withheld _ d _ => directive_tag d end.

Definition withheld_mode (w : WithheldDirective) : EffectMode :=
  match w with mk_withheld _ _ m => m end.

(** The row is keyed on the withheld directive's own tag: what it would have sent. *)
Theorem withheld_row_names_the_directive :
  forall R (d : DirectiveE R) m,
    withheld_tag (mk_withheld R d m) = directive_tag d
    /\ withheld_mode (mk_withheld R d m) = m.
Proof. intros. split; reflexivity. Qed.

(** The lineage event is not a directive: no effect directive's tag is the lineage
    tag, so a lineage row is never mistaken for an effect (and the effect kernel
    answers it unknown: [RuntimeVocab.rv_fork_lineage_tag_unknown]). *)
Theorem fork_lineage_tag_is_not_a_directive_tag :
  forall R (d : DirectiveE R), directive_tag d <> fork_lineage_tag.
Proof. intros R d. destruct d; simpl; discriminate. Qed.

Theorem fork_lineage_tag_is_not_admission_tag :
  fork_lineage_tag <> admission_request_tag.
Proof. discriminate. Qed.

(** No fork verdict's tag collides with a directive tag. *)
Theorem fork_verdict_tag_is_not_a_directive_tag :
  forall R (d : DirectiveE R) v, directive_tag d <> fork_verdict_tag v.
Proof. intros R d v. destruct d; destruct v; simpl; discriminate. Qed.

(* ================================================================= *)
(* Authority withdrawal: the directive-level vocabulary (GAP-5202)     *)
(* ================================================================= *)

(** The withdrawal half of Law V. A withdrawal request (revoke, recall, appeal to restore or to
    confirm) is a DECISION the kernel takes and records, never an effect: its row is keyed on
    [withdrawal_record_tag], which no directive carries. The vocabulary and the decision are in
    WithdrawalVocab.v and the theorems in AuthorityWithdrawal.v. *)
From MashinGov Require Import WithdrawalVocab.

(** The withdrawal row is not a directive: no effect directive's tag is its tag, so a withdrawal
    is never mistaken for an effect (and the effect kernel answers it unknown:
    [RuntimeVocab.rv_withdrawal_record_tag_unknown]). *)
Theorem withdrawal_record_tag_is_not_a_directive_tag :
  forall R (d : DirectiveE R), directive_tag d <> withdrawal_record_tag.
Proof. intros R d. destruct d; simpl; discriminate. Qed.

Theorem withdrawal_record_tag_is_not_admission_tag :
  withdrawal_record_tag <> admission_request_tag.
Proof. discriminate. Qed.

(** No withdrawal verdict's tag collides with a directive tag. *)
Theorem withdrawal_verdict_tag_is_not_a_directive_tag :
  forall R (d : DirectiveE R) v, directive_tag d <> verdict_tag v.
Proof. intros R d v. destruct d; destruct v; simpl; discriminate. Qed.
