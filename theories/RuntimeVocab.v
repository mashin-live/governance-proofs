(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file. *)

(** * RuntimeVocab: the FULL runtime capability vocabulary as an instance.

    The old fixed kernel knew 8 capabilities. The runtime governs ~15+,
    including ones with no formal counterpart: memory.read / memory.write /
    memory.search, mcp, event.publish, shell, call.spawn, and the
    hierarchy (network > network.http > network.http.get).

    Here the vocabulary is DATA -- strings, with a hierarchy edge table.
    We instantiate the parametric core and recover concrete governance
    results for capabilities the old kernel could not even represent,
    with NO new proofs of the mechanism. This is the extensibility claim,
    realized: new capabilities ride the general theorems. *)

From MashinGov Require Import TrustSpecParam.
From MashinGov Require Import ResourceRadius.
From MashinGov Require Import Governance.
(* Perception (step 5a): the sense envelope, the refusal reasons and the
   admission decision type live in Directives.v; the DECISION over them is
   instantiated here, on the concrete string vocabulary, as an extraction target. *)
From MashinGov Require Import Directives.
(* Computer fork (computer-fork:12 (a), 2026-10-25): the effect mode is an INPUT of the
   admission decision below ([rv_fork_admit]). *)
From MashinGov Require Import ForkVocab.
(* Authority withdrawal (GAP-5202): the withdrawal decision on the string vocabulary
   ([rv_withdrawal_verdict]). *)
From MashinGov Require WithdrawalVocab.
From Coq Require Import String List.
Import ListNotations.
Open Scope string_scope.

Module RuntimeVocab.

  (** The hierarchy: a parent subsumes its children. Pure data.
      MUST match MashinCore.Lang.Capabilities.edges/0 in the runtime
      (apps/mashin_core/lib/mashin_core/lang/capabilities.ex). CHANGE BOTH. *)
  Definition edges : list (string * string) :=
    [ ("memory", "memory.read");
      ("memory", "memory.write");
      ("memory", "memory.search");
      ("network", "network.http");
      ("network", "network.websocket");
      ("network.http", "network.http.get");
      ("network.http", "network.http.post");
      ("filesystem", "filesystem.read");
      ("filesystem", "filesystem.write");
      ("database", "database.read");
      ("database", "database.write");
      ("event", "event.publish");
      ("call", "call.spawn");
      (* governance-meta: operations on the governance / evolution / platform itself *)
      ("governance", "governance.evolution");
      ("governance", "governance.config");
      ("governance", "governance.forms");
      ("governance", "governance.approval");
      ("governance", "governance.platform");
      (* GAP-1189: "reach the platform AS KODA" vs "as a direct user" is an
         opposed pair, restored in the runtime table 2026-07-29. Same edges
         here or the vocabulary and the proof diverge (capabilities_test). *)
      ("governance.platform", "governance.platform.koda");
      ("governance.platform", "governance.platform.direct");
      (* THE PER-FAMILY PLATFORM TOKENS (founder ruling [platform-control-gate:1] (A1),
         2026-10-12; GAP-7447). governance.platform.koda -> .<family> -> .<family>.read|write,
         one family per platform action handler, the read/write split per action. The live
         interpreter derives the leaf from the action a step calls (the call/<target>
         precedent), while rv_required_cap below keeps the PARENT governance.platform.koda,
         which subsumes every leaf, so no theorem about platform_op is restated. Auxiliary
         documentation only -- subsumes is the mechanism. Mirrors
         MashinCore.Lang.Capabilities.edges/0, which DERIVES these rows from
         MashinCore.Runtime.PlatformFamilies; capabilities_test gates the two sets both ways.
         CHANGE BOTH. *)
      ("governance.platform.koda", "governance.platform.koda.agency");
      ("governance.platform.koda.agency", "governance.platform.koda.agency.read");
      ("governance.platform.koda", "governance.platform.koda.alerts");
      ("governance.platform.koda.alerts", "governance.platform.koda.alerts.read");
      ("governance.platform.koda.alerts", "governance.platform.koda.alerts.write");
      ("governance.platform.koda", "governance.platform.koda.archives");
      ("governance.platform.koda.archives", "governance.platform.koda.archives.read");
      ("governance.platform.koda.archives", "governance.platform.koda.archives.write");
      ("governance.platform.koda", "governance.platform.koda.authoring");
      ("governance.platform.koda.authoring", "governance.platform.koda.authoring.read");
      ("governance.platform.koda.authoring", "governance.platform.koda.authoring.write");
      ("governance.platform.koda", "governance.platform.koda.books");
      ("governance.platform.koda.books", "governance.platform.koda.books.read");
      ("governance.platform.koda.books", "governance.platform.koda.books.write");
      ("governance.platform.koda", "governance.platform.koda.bug_report");
      ("governance.platform.koda.bug_report", "governance.platform.koda.bug_report.read");
      ("governance.platform.koda.bug_report", "governance.platform.koda.bug_report.write");
      ("governance.platform.koda", "governance.platform.koda.builds");
      ("governance.platform.koda.builds", "governance.platform.koda.builds.read");
      ("governance.platform.koda", "governance.platform.koda.compile");
      ("governance.platform.koda.compile", "governance.platform.koda.compile.read");
      ("governance.platform.koda.compile", "governance.platform.koda.compile.write");
      ("governance.platform.koda", "governance.platform.koda.credentials");
      ("governance.platform.koda.credentials", "governance.platform.koda.credentials.read");
      ("governance.platform.koda.credentials", "governance.platform.koda.credentials.write");
      ("governance.platform.koda", "governance.platform.koda.deployments");
      ("governance.platform.koda.deployments", "governance.platform.koda.deployments.read");
      ("governance.platform.koda.deployments", "governance.platform.koda.deployments.write");
      ("governance.platform.koda", "governance.platform.koda.diagnostics");
      ("governance.platform.koda.diagnostics", "governance.platform.koda.diagnostics.read");
      ("governance.platform.koda", "governance.platform.koda.documents");
      ("governance.platform.koda.documents", "governance.platform.koda.documents.read");
      ("governance.platform.koda", "governance.platform.koda.evolution");
      ("governance.platform.koda.evolution", "governance.platform.koda.evolution.read");
      ("governance.platform.koda.evolution", "governance.platform.koda.evolution.write");
      ("governance.platform.koda", "governance.platform.koda.flow_policy");
      ("governance.platform.koda.flow_policy", "governance.platform.koda.flow_policy.read");
      ("governance.platform.koda.flow_policy", "governance.platform.koda.flow_policy.write");
      ("governance.platform.koda", "governance.platform.koda.forks");
      ("governance.platform.koda.forks", "governance.platform.koda.forks.write");
      ("governance.platform.koda", "governance.platform.koda.forms");
      ("governance.platform.koda.forms", "governance.platform.koda.forms.read");
      ("governance.platform.koda.forms", "governance.platform.koda.forms.write");
      ("governance.platform.koda", "governance.platform.koda.founding_invite");
      ("governance.platform.koda.founding_invite", "governance.platform.koda.founding_invite.write");
      ("governance.platform.koda", "governance.platform.koda.goals");
      ("governance.platform.koda.goals", "governance.platform.koda.goals.read");
      ("governance.platform.koda.goals", "governance.platform.koda.goals.write");
      ("governance.platform.koda", "governance.platform.koda.guardrails");
      ("governance.platform.koda.guardrails", "governance.platform.koda.guardrails.read");
      ("governance.platform.koda.guardrails", "governance.platform.koda.guardrails.write");
      ("governance.platform.koda", "governance.platform.koda.improvement");
      ("governance.platform.koda.improvement", "governance.platform.koda.improvement.read");
      ("governance.platform.koda.improvement", "governance.platform.koda.improvement.write");
      ("governance.platform.koda", "governance.platform.koda.insights");
      ("governance.platform.koda.insights", "governance.platform.koda.insights.read");
      ("governance.platform.koda.insights", "governance.platform.koda.insights.write");
      ("governance.platform.koda", "governance.platform.koda.machine_trust");
      ("governance.platform.koda.machine_trust", "governance.platform.koda.machine_trust.read");
      ("governance.platform.koda.machine_trust", "governance.platform.koda.machine_trust.write");
      ("governance.platform.koda", "governance.platform.koda.machines");
      ("governance.platform.koda.machines", "governance.platform.koda.machines.read");
      ("governance.platform.koda.machines", "governance.platform.koda.machines.write");
      ("governance.platform.koda", "governance.platform.koda.memory");
      ("governance.platform.koda.memory", "governance.platform.koda.memory.read");
      ("governance.platform.koda.memory", "governance.platform.koda.memory.write");
      ("governance.platform.koda", "governance.platform.koda.migration_replay");
      ("governance.platform.koda.migration_replay", "governance.platform.koda.migration_replay.read");
      ("governance.platform.koda.migration_replay", "governance.platform.koda.migration_replay.write");
      ("governance.platform.koda", "governance.platform.koda.onboarding");
      ("governance.platform.koda.onboarding", "governance.platform.koda.onboarding.read");
      ("governance.platform.koda.onboarding", "governance.platform.koda.onboarding.write");
      ("governance.platform.koda", "governance.platform.koda.org_memory");
      ("governance.platform.koda.org_memory", "governance.platform.koda.org_memory.read");
      ("governance.platform.koda.org_memory", "governance.platform.koda.org_memory.write");
      ("governance.platform.koda", "governance.platform.koda.projects");
      ("governance.platform.koda.projects", "governance.platform.koda.projects.read");
      ("governance.platform.koda.projects", "governance.platform.koda.projects.write");
      ("governance.platform.koda", "governance.platform.koda.prompts");
      ("governance.platform.koda.prompts", "governance.platform.koda.prompts.read");
      ("governance.platform.koda.prompts", "governance.platform.koda.prompts.write");
      ("governance.platform.koda", "governance.platform.koda.registry");
      ("governance.platform.koda.registry", "governance.platform.koda.registry.read");
      ("governance.platform.koda.registry", "governance.platform.koda.registry.write");
      ("governance.platform.koda", "governance.platform.koda.runs");
      ("governance.platform.koda.runs", "governance.platform.koda.runs.read");
      ("governance.platform.koda.runs", "governance.platform.koda.runs.write");
      ("governance.platform.koda", "governance.platform.koda.schedules");
      ("governance.platform.koda.schedules", "governance.platform.koda.schedules.read");
      ("governance.platform.koda.schedules", "governance.platform.koda.schedules.write");
      ("governance.platform.koda", "governance.platform.koda.signals");
      ("governance.platform.koda.signals", "governance.platform.koda.signals.read");
      ("governance.platform.koda.signals", "governance.platform.koda.signals.write");
      ("governance.platform.koda", "governance.platform.koda.storage");
      ("governance.platform.koda.storage", "governance.platform.koda.storage.read");
      ("governance.platform.koda.storage", "governance.platform.koda.storage.write");
      ("governance.platform.koda", "governance.platform.koda.testing");
      ("governance.platform.koda.testing", "governance.platform.koda.testing.read");
      ("governance.platform.koda.testing", "governance.platform.koda.testing.write");
      ("governance.platform.koda", "governance.platform.koda.users");
      ("governance.platform.koda.users", "governance.platform.koda.users.read");
      ("governance.platform.koda.users", "governance.platform.koda.users.write");
      ("governance.platform.koda", "governance.platform.koda.webhooks");
      ("governance.platform.koda.webhooks", "governance.platform.koda.webhooks.read");
      ("governance.platform.koda.webhooks", "governance.platform.koda.webhooks.write");
      ("governance", "governance.introspection");
      (* retention-redaction-store-access:1 (founder ruling 2026-09-26, B2): EDITING the
         behavioral record (the destructive retention redaction) is its own write-side authority,
         symmetric with governance.introspection pulling record READS off governance.platform.koda.
         Same edge here or the vocabulary and the proof diverge (capabilities_test). *)
      ("governance", "governance.retention");
      (* metaprogramming-capability:1 (founder ruling 2026-08-31, GAP-2350): authoring-and-running
         a new machine is its own capability, symmetric with governance.introspection above. *)
      ("governance", "governance.metaprogramming");
      ("governance", "governance.tenant");
      ("governance", "governance.bypass");
      (* credential handling (the needs > credential mechanism's capability face) *)
      ("credential", "credential.read");
      ("credential", "credential.raw");
      ("credential", "credential.write");
      (* economics: economics.<resource> = UNBOUNDED use of that resource;
         denying it (not allowed to economics.rate) asserts the resource is bounded. *)
      ("economics", "economics.rate");
      ("economics", "economics.compute");
      ("economics", "economics.depth");
      ("economics", "economics.cost");
      (* durable atomic state service (@mashin/actions/state/*, GAP-1078). state.read = get,
         state.write = every mutation. Mirrors MashinCore.Lang.Capabilities.edges/0. CHANGE BOTH. *)
      ("state", "state.read");
      ("state", "state.write");
      (* governed sessions (docs/architecture/2026-08-20_ADR_GOVERNED_SESSIONS.md), Phase B.
         session.<class> per session type (mock = Phase A/B test driver, browser = Phase C);
         session.<class>.read / .act per the ADR's consent-class split. Auxiliary documentation
         only -- subsumes below is the real mechanism and needs no change for this addition.
         Mirrors MashinCore.Lang.Capabilities.edges/0. CHANGE BOTH. *)
      ("session", "session.mock");
      ("session", "session.browser");
      ("session.mock", "session.mock.read");
      ("session.mock", "session.mock.act");
      ("session.browser", "session.browser.read");
      ("session.browser", "session.browser.act");
      (* Browser IDENTITY, founder ruling [governed-sessions-browser-identity:1]
         (2026-09-09): anonymous browsing and the operator's logged-in profile are
         DIFFERENT permissions, so they get different names. Bare "session.browser"
         is the managed logged-in profile ([governed-sessions:2] ruled managed-only),
         and the anonymous pooled context is a distinct child. Direction matters and
         subsumption already gives it: holding the profile subsumes the anonymous
         context (strictly weaker), while a grant written for anonymous rendering can
         never reach the profile, which is the escalation the ruling forbids. *)
      ("session.browser", "session.browser.anonymous");
      ("session.browser.anonymous", "session.browser.anonymous.read");
      ("session.browser.anonymous", "session.browser.anonymous.act");
      (* The `lsp` session class (GAP-4305, [persistent-process-primitive:1], 2026-10-22): a
         language server the machine holds for a session's life. A new class is a token under
         session.*, no grammar (ADR sec. 10). Mirrors MashinCore.Lang.Capabilities.edges/0.
         CHANGE BOTH. *)
      ("session", "session.lsp");
      ("session.lsp", "session.lsp.read");
      ("session.lsp", "session.lsp.act");
      (* GOVERNED PERCEPTION (docs/architecture/2026-10-05_ADR_GOVERNED_PERCEPTION.md,
         accepted 2026-10-05; step 5a of the plan). A read is a grant: `sense.<kind>` is a
         CAPABILITY VERB in the existing <capability-constraint>, zero new productions. The
         kinds come from the DECLARED vocabulary [sense_kinds] below (the contract's section
         4 initial kinds, each with its sensitivity class); [sense_kinds_have_verbs] proves
         every declared kind has its verb edge here, so the two lists cannot drift. The
         tree is sense -> sense.<group> -> sense.<group>.<leaf>, so `allowed to sense.power`
         grants every power kind and `allowed to sense` grants all perception, by the same
         prefix subsumption as every effect capability. Resource-radius constraints apply
         to these verbs exactly as to effects ([rv_sense_radius_*] below). Auxiliary
         documentation only -- subsumes is the mechanism. Mirrors
         MashinCore.Lang.Capabilities.edges/0. CHANGE BOTH. *)
      ("sense", "sense.os");
      ("sense.os", "sense.os.crash");
      ("sense.os", "sense.os.unit");
      ("sense.os", "sense.os.update");
      ("sense.os", "sense.os.journal");
      (* sense-kind-fs-change:1 (GAP-6378): the file watch, GRANTED. *)
      ("sense", "sense.fs");
      ("sense.fs", "sense.fs.change");
      ("sense", "sense.power");
      ("sense.power", "sense.power.battery");
      ("sense.power", "sense.power.source");
      ("sense.power", "sense.power.thermal");
      ("sense", "sense.net");
      ("sense.net", "sense.net.link");
      ("sense.net", "sense.net.bluetooth");
      ("sense", "sense.window");
      ("sense.window", "sense.window.focus");
      ("sense.window", "sense.window.open");
      ("sense.window", "sense.window.close");
      ("sense", "sense.workspace");
      ("sense.workspace", "sense.workspace.change");
      ("sense", "sense.device");
      ("sense.device", "sense.device.lid");
      ("sense.device", "sense.device.dock");
      ("sense.device", "sense.device.nfc");
      ("sense", "sense.place");
      ("sense.place", "sense.place.enter");
      ("sense.place", "sense.place.leave");
      ("sense.place", "sense.place.position");
      ("sense", "sense.clipboard");
      ("sense.clipboard", "sense.clipboard.text");
      ("sense", "sense.screen");
      ("sense.screen", "sense.screen.image");
      ("sense.screen", "sense.screen.text");
      ("sense", "sense.camera");
      ("sense.camera", "sense.camera.frame");
      ("sense", "sense.audio");
      ("sense.audio", "sense.audio.clip");
      ("sense", "sense.mail");
      ("sense.mail", "sense.mail.received");
      ("sense.mail", "sense.mail.body");
      (* GAP-7295 (2026-10-18): a conversation channel's inbound message (Telegram, Slack,
         Teams), admitted as a sense attributed to its sender. *)
      ("sense", "sense.conversation");
      ("sense.conversation", "sense.conversation.message");
      (* THE COMPUTER FORK FAMILY (founder ruling [computer-fork:15] (a), 2026-10-27, GAP-7967):
         a platform capability family computer.fork with one edge per effect mode, granted like
         any other and never implied. No root of this table sits above it, so no other grant in
         the table reaches a fork edge ([rv_fork_live_edge_never_implied]); holding the sealed
         edge never reaches the sandboxed or live one; and a grant that reaches the live edge is
         never admitted for an unattended agent ([rv_unattended_agent_never_holds_live_fork]).
         Mirrors MashinCore.Lang.Capabilities.edges/0. CHANGE BOTH. *)
      ("computer.fork", "computer.fork.sealed");
      ("computer.fork", "computer.fork.sandboxed");
      ("computer.fork", "computer.fork.live") ].

  (** subsumes p c : p grants c iff they are equal or c is in p's subtree,
      determined by DOTTED (core/device tree) or SLASHED (namespaced caps)
      prefix. This is the canonical hierarchy semantics and MUST match
      MashinCore.Lang.Capabilities.subsumes?/2 in the runtime (which is exactly
      `p == c or starts_with(c, p<>".") or starts_with(c, p<>"/")`).

      Prefix subsumption (not the [edges] adjacency) is the source of truth: it
      reaches arbitrary depth (e.g. "network" subsumes "network.http.get", two
      levels down) and covers OPEN subtrees that no finite edge list can encode
      (device.<name>, namespaced @org/x/y). [edges] is retained below as
      auxiliary documentation of the well-known builtin tree, not as the
      subsumption mechanism. CHANGE BOTH this and Capabilities.subsumes? together. *)
  Definition subsumes (p c : string) : bool :=
    orb (String.eqb p c)
        (orb (String.prefix (String.append p ".") c)
             (String.prefix (String.append p "/") c)).

  Definition untrusted_caps : list string := [ "model" ].
  Definition tested_caps : list string :=
    [ "model"; "shell"; "memory"; "call" ].

  (** Declaring "memory" grants "memory.write" -- a capability the old
      8-cap kernel could not represent -- recovered from the general
      [parent_grants_child] with no bespoke proof. *)
  Theorem memory_grants_write :
    cap_granted string subsumes "memory.write" [ "memory" ] = true.
  Proof.
    apply (parent_grants_child string subsumes "memory" "memory.write" [ "memory" ]).
    - apply in_eq.
    - reflexivity.
  Qed.

  (** Declaring "memory" also grants "memory.read" and "memory.search". *)
  Theorem memory_grants_read :
    cap_granted string subsumes "memory.read" [ "memory" ] = true.
  Proof.
    apply (parent_grants_child string subsumes "memory" "memory.read" [ "memory" ]).
    - apply in_eq.
    - reflexivity.
  Qed.

  (** "mcp" (also absent from the old kernel) is denied at Untrusted,
      from the general [untrusted_blocks_ungranted]. *)
  Theorem untrusted_blocks_mcp :
    forall declared,
      capability_allowed_h string subsumes untrusted_caps tested_caps
        Untrusted "mcp" declared = false.
  Proof.
    intros declared.
    apply (untrusted_blocks_ungranted string subsumes untrusted_caps tested_caps).
    reflexivity.
  Qed.

  (** "event.publish" is denied at Untrusted as well. *)
  Theorem untrusted_blocks_event_publish :
    forall declared,
      capability_allowed_h string subsumes untrusted_caps tested_caps
        Untrusted "event.publish" declared = false.
  Proof.
    intros declared.
    apply (untrusted_blocks_ungranted string subsumes untrusted_caps tested_caps).
    reflexivity.
  Qed.

  (** Declaring "network.http" grants "network.http.get" but NOT
      "network.websocket" -- the carve-out across the hierarchy. *)
  Theorem http_grants_get :
    cap_granted string subsumes "network.http.get" [ "network.http" ] = true.
  Proof.
    apply (parent_grants_child string subsumes "network.http" "network.http.get"
             [ "network.http" ]).
    - apply in_eq.
    - reflexivity.
  Qed.

  Theorem http_does_not_grant_websocket :
    cap_granted string subsumes "network.websocket" [ "network.http" ] = false.
  Proof. reflexivity. Qed.

  (** ** Extended dimensions ride the same general theorems.

      The governance-meta, credential, and economics roots added to [edges] are
      governed by exactly the parametric results above -- no new mechanism. *)

  (** Declaring "governance" grants "governance.evolution" (propose/crystallize). *)
  Theorem governance_grants_evolution :
    cap_granted string subsumes "governance.evolution" [ "governance" ] = true.
  Proof.
    apply (parent_grants_child string subsumes "governance" "governance.evolution"
             [ "governance" ]).
    - apply in_eq.
    - reflexivity.
  Qed.

  (** Declaring "credential" grants "credential.raw" (raw secret access). *)
  Theorem credential_grants_raw :
    cap_granted string subsumes "credential.raw" [ "credential" ] = true.
  Proof.
    apply (parent_grants_child string subsumes "credential" "credential.raw"
             [ "credential" ]).
    - apply in_eq.
    - reflexivity.
  Qed.

  (** Declaring "economics" grants "economics.rate" (unbounded rate). *)
  Theorem economics_grants_rate :
    cap_granted string subsumes "economics.rate" [ "economics" ] = true.
  Proof.
    apply (parent_grants_child string subsumes "economics" "economics.rate"
             [ "economics" ]).
    - apply in_eq.
    - reflexivity.
  Qed.

  (** A sibling carve-out: "governance.bypass" is NOT granted by declaring
      "governance.evolution" -- one governance-meta child never implies another. *)
  Theorem evolution_does_not_grant_bypass :
    cap_granted string subsumes "governance.bypass" [ "governance.evolution" ] = false.
  Proof. reflexivity. Qed.

  (** "governance.bypass" is denied at the Untrusted tier (no ambient escape). *)
  Theorem untrusted_blocks_bypass :
    forall declared,
      capability_allowed_h string subsumes untrusted_caps tested_caps
        Untrusted "governance.bypass" declared = false.
  Proof.
    intros declared.
    apply (untrusted_blocks_ungranted string subsumes untrusted_caps tested_caps).
    reflexivity.
  Qed.

  (** ** Concrete, fully-instantiated decision engine (the extraction target).

      These take NO parameters: the parametric mechanism above, specialized to
      the canonical string vocabulary. Extracting THESE yields a concrete OCaml
      governance kernel that operates on capability strings + the [edges]
      hierarchy -- exactly what MashinCore.Lang.Capabilities (and the Kore Elixir
      fallback) compute. The C/NIF bridge calls these instead of the old
      fixed-enum [TrustSpec.capability_allowed]. *)

  (** A declared set grants [cap] if some declared element subsumes it. *)
  Definition rv_cap_granted (cap : string) (declared : list string) : bool :=
    cap_granted string subsumes cap declared.

  (** The trust-tiered, hierarchy-aware capability gate (the baseline check;
      the deny carve-out is applied by [rv_cap_effective]). *)
  Definition rv_capability_allowed
    (tl : TrustLevel) (cap : string) (declared : list string) : bool :=
    capability_allowed_h string subsumes untrusted_caps tested_caps tl cap declared.

  (** Effective grant: granted by [allowed] AND not carved out by [denied]
      (a denied parent denies its whole subtree). Deny overrides grant. *)
  Definition rv_cap_effective
    (cap : string) (allowed denied : list string) : bool :=
    cap_effective string subsumes cap allowed denied.

  (** Directive tag -> the canonical capability it requires. [None] means only
      "no capability-bearing edge": it is answered both for the named non-effect
      family and for a tag the kernel does not know, and [rv_tag_verdict] below is
      what tells those apart (kore-unknown-directive-fail-closed:1). No decision
      may read [None] here as an allow. MUST match
      MashinCore.Kore @directive_capabilities / @tag_map (apps/mashin_core/
      lib/mashin_core/kore.ex). CHANGE BOTH. The tag is the post-mapping tag
      (reason_call/exec_op already normalized to llm_call/exec_command). *)
  Definition rv_required_cap (tag : string) : option string :=
    if String.eqb tag "llm_call" then Some "model"
    else if String.eqb tag "llm_call_stream" then Some "model"
    else if String.eqb tag "http_request" then Some "network.http"
    else if String.eqb tag "graphql_request" then Some "network.http"
    else if String.eqb tag "file_op" then Some "filesystem"
    else if String.eqb tag "call_machine" then Some "call"
    else if String.eqb tag "memory_op" then Some "memory"
    else if String.eqb tag "db_op" then Some "database"
    else if String.eqb tag "exec_command" then Some "shell"
    else if String.eqb tag "websocket_op" then Some "network.websocket"
    else if String.eqb tag "mcp_call" then Some "mcp"
    else if String.eqb tag "publish_event" then Some "event.publish"
    (* state_op is the formal (parent) mapping; the live interpreter derives the finer
       state.read / state.write from the op, exactly as http_request -> network.http here and
       -> network.http.get/post live. Mirrors MashinCore.Kore @directive_capabilities. *)
    else if String.eqb tag "state_op" then Some "state"
    (* GOVERNED SESSIONS, the third named formal directive family (founder ruling
       [governed-sessions-directive-family:1], promoted 2026-09-09 with the Phase A shape
       freeze: docs/architecture/2026-09-09_DESIGN_REVIEW_SESSION_DIRECTIVE_SHAPES.md).
       Formal (parent) mapping on the state_op precedent: the live interpreter refines
       "session" into session.<class>[.read|.act] from the class and the op, exactly as
       http_request -> network.http here refines to network.http.get live. Mirrors
       MashinCore.Kore @directive_capabilities. CHANGE BOTH. *)
    else if String.eqb tag "session_open" then Some "session"
    else if String.eqb tag "session_op" then Some "session"
    else if String.eqb tag "session_close" then Some "session"
    (* THE PLATFORM AUTHORITY FAMILY + THE SSH DOOR, promoted 2026-09-13 (founder ruling
       a founder ruling, 2026-09-09, GAP-4305; executed with the Kore edit in
       the same commit -- CHANGE BOTH). Two groups, one promotion:

       - ssh_op is the fifth I/O primitive's own directive door. Its capability is the live
         table's "network" (the primary of the two surfaces the executor touches; the local
         key-file side is recorded in the live table's comment, not silently modelled).

       - the platform authority family: the irreducible authorities over the platform ITSELF
         rather than the outside world. A machine reading its own record (trajectory_read ->
         "governance.introspection"), a machine authoring machines (machine_author ->
         "governance.metaprogramming"), and the platform-operation trio (platform_op,
         host_diagnostics, crypto_op -> "governance.platform.koda").

       ssh_op, trajectory_read, machine_author and crypto_op carry the EXACT live token: the
       live table answers a CONSTANT for each. platform_op and host_diagnostics are, since
       founder ruling [platform-control-gate:1] (A1) (2026-10-12, GAP-7447), the formal PARENT
       on the state_op / session_* precedent: the live interpreter refines
       "governance.platform.koda" into governance.platform.koda.<family>.read|write from the
       platform action the step calls (the per-family edges above), and the parent subsumes
       every leaf, so this mapping and its theorem [rv_platform_op_requires_platform_koda]
       stand unchanged. For the "governance.platform.koda" trio the CHILD of
       governance.platform is still deliberate (GAP-1189: a machine declaring the restored child
       token is not granted the parent, so requiring the parent would deny every legitimate
       holder). Mirrors MashinCore.Kore @directive_capabilities. *)
    else if String.eqb tag "ssh_op" then Some "network"
    else if String.eqb tag "trajectory_read" then Some "governance.introspection"
    else if String.eqb tag "machine_author" then Some "governance.metaprogramming"
    else if String.eqb tag "platform_op" then Some "governance.platform.koda"
    else if String.eqb tag "host_diagnostics" then Some "governance.platform.koda"
    else if String.eqb tag "crypto_op" then Some "governance.platform.koda"
    (* THE MEMORY FAMILY'S DISTINCT FORMS, promoted 2026-10-18 (founder ruling
       [memory-directive-collapse-vs-distinct-forms:1], 2026-09-27, superseding GAP-4305's
       COLLAPSE disposition). remember / recall / search mint their own directive forms on
       purpose, and each requires the EXACT child token the live interpreter answers: write,
       read and search are distinct grants (the edges above make "memory" their parent), so a
       read grant never reaches a write. Mirrors MashinCore.Kore @directive_capabilities.
       CHANGE BOTH. *)
    else if String.eqb tag "memory_store" then Some "memory.write"
    else if String.eqb tag "memory_retrieve" then Some "memory.read"
    else if String.eqb tag "memory_search" then Some "memory.search"
    (* RETENTION REDACTION, promoted 2026-09-26 (founder ruling
       [retention-redaction-store-access:1], B2; seam ruled by [retention-redaction-seam:1] = B).
       Editing the behavioral record (the destructive retention redaction that tombstones a
       run's/step's payload) is a governed native effect with its OWN dedicated write-side
       authority "governance.retention" -- symmetric with trajectory_read -> governance.introspection
       for record READS, and deliberately NOT the shared "governance.platform.koda" (B1), so "who
       may DESTROY the record" stays a distinct grant. Carries the EXACT live token (no
       operation-derived refinement), like the platform authority family above. Mirrors
       MashinCore.Kore @directive_capabilities. CHANGE BOTH. *)
    else if String.eqb tag "record_redact" then Some "governance.retention"
    (* await_op, the named NON-EFFECT suspension directive (same ruling, same commit).
       Suspension exercises no capability -- the resuming interaction is governed at the
       surface that resumes it -- so the formal answer is None BY NAME rather than by
       fall-through, and [rv_await_op_requires_no_capability] below pins it. Mirrors
       MashinCore.Kore @suspension_directives (:await_op -> nil). *)
    else if String.eqb tag "await_op" then None
    (* sense_admit, the INBOUND admission request (governed perception, step 5a). It is a
       KERNEL decision over the sensor registry and the vocabulary ([rv_admit_sense] below),
       not a capability a MACHINE exercises -- the subscriber's read grant is decided
       separately, on the `sense.<kind>` verb, by the same gate as every effect. So the
       formal answer is None BY NAME, exactly as await_op, and
       [rv_sense_admit_requires_no_capability] pins it. Mirrors MashinCore.Kore's
       non-effect directive lists once 1c lands (CHANGE BOTH). *)
    else if String.eqb tag Directives.admission_request_tag then None
    else None.

  (** ** The kernel is TOTAL over directive tags (founder ruling
      [kore-unknown-directive-fail-closed:1], option B, 2026-10-17).

      [rv_required_cap] answers [None] for two different things: a directive that
      legitimately needs no capability, and a tag the kernel has never been told
      about. Treating both as "no capability required" was fail-OPEN for the
      second: any embedding that asked the kernel about a tag it did not know got
      an allow. The kernel now names the NON-EFFECT family itself, so it can tell
      the two apart on its own, in every embedding, with no wrapper.

      The non-effect family: the three observability directives (they record, they
      exercise nothing), the suspension directive [await_op] (the resuming
      interaction is governed where it resumes), and the inbound admission request
      [Directives.admission_request_tag] (decided by [rv_admit_sense], not by a
      capability). [MashinCore.Kore.non_effect_directives/0] is DERIVED from this
      list in the extraction; it is not a second hand list. *)
  Definition rv_non_effect_tags : list string :=
    [ "record_step"; "broadcast"; "emit_event"; "await_op";
      Directives.admission_request_tag ].

  (** The three-way answer: a known tag that requires a capability, a known tag
      that requires none, or a tag the kernel does not know. *)
  Inductive TagVerdict :=
    | TagRequires (cap : string)
    | TagNoCapability
    | TagUnknown.

  Definition rv_is_non_effect_tag (tag : string) : bool :=
    existsb (String.eqb tag) rv_non_effect_tags.

  Definition rv_tag_verdict (tag : string) : TagVerdict :=
    match rv_required_cap tag with
    | Some cap => TagRequires cap
    | None => if rv_is_non_effect_tag tag then TagNoCapability else TagUnknown
    end.

  (** Full directive gate: a directive is allowed iff it is a known non-effect
      directive, or the capability it needs is granted at the trust level. A tag
      the kernel does not know is DENIED, at every trust level (System included):
      totality, not a trust question. Mirrors [Kore.interp_directive]'s decision
      (the hash is threaded in OCaml). *)
  Definition rv_directive_allowed
    (tl : TrustLevel) (tag : string) (declared : list string) : bool :=
    match rv_tag_verdict tag with
    | TagRequires cap => rv_capability_allowed tl cap declared
    | TagNoCapability => true
    | TagUnknown => false
    end.

  (** A capability-bearing tag is known, and requires exactly that capability. *)
  Theorem rv_tag_verdict_required :
    forall tag cap, rv_required_cap tag = Some cap -> rv_tag_verdict tag = TagRequires cap.
  Proof. intros tag cap H. unfold rv_tag_verdict. rewrite H. reflexivity. Qed.

  (** Every member of the non-effect family is known and requires no capability:
      none of them is also capability-bearing (the two families are disjoint). *)
  Theorem rv_non_effect_tags_need_no_capability :
    forall tag, In tag rv_non_effect_tags -> rv_tag_verdict tag = TagNoCapability.
  Proof.
    intros tag Hin. simpl in Hin.
    repeat (destruct Hin as [<- | Hin]; [reflexivity |]). destruct Hin.
  Qed.

  (** The unknown verdict is exactly "no capability-bearing edge AND not in the
      non-effect family". *)
  Theorem rv_tag_unknown_iff :
    forall tag,
      rv_tag_verdict tag = TagUnknown <->
      (rv_required_cap tag = None /\ rv_is_non_effect_tag tag = false).
  Proof.
    intros tag. unfold rv_tag_verdict. split.
    - destruct (rv_required_cap tag) as [cap|]; [discriminate |].
      destruct (rv_is_non_effect_tag tag); [discriminate | auto].
    - intros [Hn Hf]. rewrite Hn, Hf. reflexivity.
  Qed.

  (** FAIL-CLOSED ON THE UNKNOWN: a tag the kernel does not know is denied at
      every trust level and for every declared set. *)
  Theorem rv_unknown_tag_denied :
    forall tl tag declared,
      rv_tag_verdict tag = TagUnknown -> rv_directive_allowed tl tag declared = false.
  Proof. intros tl tag declared H. unfold rv_directive_allowed. rewrite H. reflexivity. Qed.

  (** The gate is total and three-way: every tag is exactly one of the three. *)
  Theorem rv_tag_verdict_total :
    forall tag,
      (exists cap, rv_tag_verdict tag = TagRequires cap) \/
      rv_tag_verdict tag = TagNoCapability \/
      rv_tag_verdict tag = TagUnknown.
  Proof.
    intros tag. destruct (rv_tag_verdict tag) as [cap| |].
    - left. eexists. reflexivity.
    - right. left. reflexivity.
    - right. right. reflexivity.
  Qed.

  (** Even the System trust level, which every capability check allows, does not
      admit an unknown tag: the decision no longer "falls through" to allow. *)
  Theorem rv_system_denies_unknown_tag :
    forall declared, rv_directive_allowed System "no_such_directive" declared = false.
  Proof. intros declared. reflexivity. Qed.

  (** The two halves of the old [None], separated, on concrete tags. *)
  Theorem rv_await_op_is_known_non_effect :
    rv_tag_verdict "await_op" = TagNoCapability.
  Proof. reflexivity. Qed.

  Theorem rv_record_step_is_known_non_effect :
    rv_tag_verdict "record_step" = TagNoCapability.
  Proof. reflexivity. Qed.

  Theorem rv_unmapped_tag_is_unknown :
    rv_tag_verdict "reason_call" = TagUnknown.
  Proof. reflexivity. Qed.

  (* The concrete functions inherit every parametric theorem by instantiation;
     a couple pinned here as a sanity check that the specialization computes. *)

  Theorem rv_system_allows_all :
    forall cap declared, rv_capability_allowed System cap declared = true.
  Proof. intros; reflexivity. Qed.

  Theorem rv_untrusted_blocks_network_http :
    forall declared, rv_capability_allowed Untrusted "network.http" declared = false.
  Proof. intros; reflexivity. Qed.

  Theorem rv_parent_grants_child :
    rv_cap_granted "network.http.get" [ "network.http" ] = true.
  Proof. reflexivity. Qed.

  Theorem rv_deny_overrides_grant :
    rv_cap_effective "network.http.get" [ "network" ] [ "network" ] = false.
  Proof. reflexivity. Qed.

  (** The three session tags require the "session" root, and (because subsumption
      is prefix-based) a narrower grant does NOT reach them: naming the class is
      the grant. These pin the promotion the way the four above pin the rest. *)
  Theorem rv_session_open_requires_session :
    rv_required_cap "session_open" = Some "session".
  Proof. reflexivity. Qed.

  Theorem rv_session_op_requires_session :
    rv_required_cap "session_op" = Some "session".
  Proof. reflexivity. Qed.

  Theorem rv_session_close_requires_session :
    rv_required_cap "session_close" = Some "session".
  Proof. reflexivity. Qed.

  (** A class grant does NOT satisfy the ROOT the formal table names: "session"
      is not subsumed by "session.browser". This is grant-what-you-name in the
      direction that matters, and it is why the live interpreter refines the tag
      into session.<class>[.read|.act] before asking rather than after. *)
  Theorem rv_class_grant_does_not_grant_session_root :
    rv_cap_granted "session" [ "session.browser" ] = false.
  Proof. reflexivity. Qed.

  (** ** Browser identity (founder ruling [governed-sessions-browser-identity:1]).

      Anonymous browsing and the operator's logged-in profile are DIFFERENT
      permissions. Bare "session.browser" is the managed profile
      ([governed-sessions:2], managed-only); the anonymous pooled context is a
      distinct child token. Both directions are proved, and the second is the
      one the ruling exists to guarantee. *)

  Theorem rv_profile_grants_anonymous :
    rv_cap_granted "session.browser.anonymous.read" [ "session.browser" ] = true.
  Proof. reflexivity. Qed.

  Theorem rv_anonymous_does_not_grant_profile :
    rv_cap_granted "session.browser.read" [ "session.browser.anonymous" ] = false.
  Proof. reflexivity. Qed.

  (** ** The platform authority family + the ssh door + the named suspension
      (founder ruling a founder ruling, GAP-4305, executed 2026-09-13).

      The powers this family governs are exactly the ones worth proving: a machine
      reading its own record, and a machine writing machines. Each pin makes the
      promotion mechanical, the way the session pins above do. *)

  Theorem rv_ssh_op_requires_network :
    rv_required_cap "ssh_op" = Some "network".
  Proof. reflexivity. Qed.

  Theorem rv_trajectory_read_requires_introspection :
    rv_required_cap "trajectory_read" = Some "governance.introspection".
  Proof. reflexivity. Qed.

  Theorem rv_machine_author_requires_metaprogramming :
    rv_required_cap "machine_author" = Some "governance.metaprogramming".
  Proof. reflexivity. Qed.

  Theorem rv_platform_op_requires_platform_koda :
    rv_required_cap "platform_op" = Some "governance.platform.koda".
  Proof. reflexivity. Qed.

  Theorem rv_host_diagnostics_requires_platform_koda :
    rv_required_cap "host_diagnostics" = Some "governance.platform.koda".
  Proof. reflexivity. Qed.

  Theorem rv_crypto_op_requires_platform_koda :
    rv_required_cap "crypto_op" = Some "governance.platform.koda".
  Proof. reflexivity. Qed.

  (** ** The per-family platform token (founder ruling [platform-control-gate:1] (A1),
      2026-10-12, GAP-7447). The live interpreter requires
      governance.platform.koda.<family>.read|write for a platform action; these pins hold the
      four facts that refinement rests on, on one family (every family has the same shape):
      the formal parent still grants every leaf, a read token never reaches a write, a family
      token never reaches a sibling family, a leaf never grants the parent, and a carved-out
      write leaves the read granted. *)
  Theorem rv_platform_koda_grants_family_write :
    rv_cap_granted "governance.platform.koda.projects.write" [ "governance.platform.koda" ] = true.
  Proof. reflexivity. Qed.

  Theorem rv_platform_family_read_does_not_grant_write :
    rv_cap_granted "governance.platform.koda.projects.write"
      [ "governance.platform.koda.projects.read" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_platform_family_does_not_grant_sibling :
    rv_cap_granted "governance.platform.koda.projects.write"
      [ "governance.platform.koda.runs.read" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_platform_family_leaf_does_not_grant_parent :
    rv_cap_granted "governance.platform.koda"
      [ "governance.platform.koda.projects.write" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_platform_write_carve_out_denies_write :
    rv_cap_effective "governance.platform.koda.projects.write"
      [ "governance.platform.koda" ] [ "governance.platform.koda.projects.write" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_platform_write_carve_out_keeps_read :
    rv_cap_effective "governance.platform.koda.projects.read"
      [ "governance.platform.koda" ] [ "governance.platform.koda.projects.write" ] = true.
  Proof. reflexivity. Qed.

  (** Retention redaction — editing the behavioral record — needs its own dedicated authority,
      not the shared platform.koda (retention-redaction-store-access:1, B2). *)
  Theorem rv_record_redact_requires_retention :
    rv_required_cap "record_redact" = Some "governance.retention".
  Proof. reflexivity. Qed.

  (** ** The memory family's distinct forms
      (founder ruling [memory-directive-collapse-vs-distinct-forms:1], GAP-4305, 2026-10-18). *)

  Theorem rv_memory_store_requires_memory_write :
    rv_required_cap "memory_store" = Some "memory.write".
  Proof. reflexivity. Qed.

  Theorem rv_memory_retrieve_requires_memory_read :
    rv_required_cap "memory_retrieve" = Some "memory.read".
  Proof. reflexivity. Qed.

  Theorem rv_memory_search_requires_memory_search :
    rv_required_cap "memory_search" = Some "memory.search".
  Proof. reflexivity. Qed.

  (** A read grant never reaches a write, and a write grant never reaches a read: the
      reason the forms stay distinct, pinned in both directions. *)
  Theorem rv_memory_read_does_not_grant_write :
    rv_cap_granted "memory.write" [ "memory.read" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_memory_write_does_not_grant_read :
    rv_cap_granted "memory.read" [ "memory.write" ] = false.
  Proof. reflexivity. Qed.

  (** The parent "memory" grant covers the family (parent grants child). *)
  Theorem rv_memory_grants_memory_search :
    rv_cap_granted "memory.search" [ "memory" ] = true.
  Proof. reflexivity. Qed.

  (** Suspension is not a capability exercise, BY NAME rather than by fall-through. *)
  Theorem rv_await_op_requires_no_capability :
    rv_required_cap "await_op" = None.
  Proof. reflexivity. Qed.

  (** The two dangerous authorities do not grant each other: reading the record
      never grants authoring machines, and authoring never grants reading. Sibling
      exclusion under "governance", pinned in both directions. *)
  Theorem rv_introspection_does_not_grant_metaprogramming :
    rv_cap_granted "governance.metaprogramming" [ "governance.introspection" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_metaprogramming_does_not_grant_introspection :
    rv_cap_granted "governance.introspection" [ "governance.metaprogramming" ] = false.
  Proof. reflexivity. Qed.

  (** The parent "governance" grant covers the family (parent grants child). *)
  Theorem rv_governance_grants_introspection :
    rv_cap_granted "governance.introspection" [ "governance" ] = true.
  Proof. reflexivity. Qed.

  (** Retention (editing the record) and introspection (reading it) are siblings under
      "governance": neither grants the other. Reading the record never grants the authority to
      DESTROY it, and holding the destroy authority never grants the read. Pinned both ways. *)
  Theorem rv_introspection_does_not_grant_retention :
    rv_cap_granted "governance.retention" [ "governance.introspection" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_retention_does_not_grant_introspection :
    rv_cap_granted "governance.introspection" [ "governance.retention" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_retention_does_not_grant_platform_koda :
    rv_cap_granted "governance.platform.koda" [ "governance.retention" ] = false.
  Proof. reflexivity. Qed.

  (** The parent "governance" grant covers retention too (parent grants child). *)
  Theorem rv_governance_grants_retention :
    rv_cap_granted "governance.retention" [ "governance" ] = true.
  Proof. reflexivity. Qed.

  (** No low tier reaches the destroy authority from its baseline, whatever it declares. *)
  Theorem rv_untrusted_blocks_record_redact :
    forall declared,
      rv_capability_allowed Untrusted "governance.retention" declared = false.
  Proof. intros; reflexivity. Qed.

  (** And no baseline carries the authorities: an untrusted or tested machine does
      not reach the record or the authoring door from its trust tier's baseline set,
      whatever it declares -- these tiers ignore declarations entirely. *)
  Theorem rv_untrusted_blocks_trajectory_read :
    forall declared,
      rv_capability_allowed Untrusted "governance.introspection" declared = false.
  Proof. intros; reflexivity. Qed.

  Theorem rv_tested_baseline_blocks_machine_author :
    forall declared,
      rv_capability_allowed Tested "governance.metaprogramming" declared = false.
  Proof. intros; reflexivity. Qed.

  (** ** The session CLOSE-REASON vocabulary, FROZEN AT FOUR.

      Founder ruling [governed-sessions-close-reason:1] (2026-09-09): "keep the
      four close reasons; run_end covers park (the park fact is already on the
      run's own record). The enum Rocq carries is frozen at four."

      The four partition by WHO closed the handle: the machine ([Explicit]), the
      runtime at an execution boundary ([RunEnd] -- ExecEnd, park, checkpoint,
      await, with the boundary kind recorded as event DETAIL), governance
      ([Revoked]), and the world ([Error] -- driver death, host crash).

      This is the only enum the directive freeze hands to the formal side, so it
      is the only place a fifth member could ever be added, and adding one is a
      ruling, not an edit. MUST match the [close_reason] constraint on
      MashinCore.Resource.Cell.SessionHandle and [Executors.Session.reason_atom/1]
      (apps/mashin_core/lib/mashin_core/resources/session_handle.ex,
      apps/mashin_core/lib/mashin_core/executors/session.ex). CHANGE BOTH. *)
  Inductive SessionCloseReason : Type :=
    | Explicit   (* the machine closed it *)
    | RunEnd     (* the runtime closed it at an execution boundary *)
    | Revoked    (* governance closed it *)
    | Error.     (* the world closed it: the driver died *)

  Definition close_reason_tag (r : SessionCloseReason) : string :=
    match r with
    | Explicit => "explicit"
    | RunEnd   => "run_end"
    | Revoked  => "revoked"
    | Error    => "error"
    end.

  (** TOTALITY: every close reason is one of the four. A fifth constructor makes
      this proof fail, which is the point -- the enum cannot grow silently. *)
  Theorem close_reason_total :
    forall r : SessionCloseReason,
      r = Explicit \/ r = RunEnd \/ r = Revoked \/ r = Error.
  Proof. destruct r; auto. Qed.

  (** The four tags are DISTINCT, so a receipt naming one names exactly one
      closing actor. *)
  Theorem close_reason_tags_distinct :
    forall r1 r2 : SessionCloseReason,
      close_reason_tag r1 = close_reason_tag r2 -> r1 = r2.
  Proof. destruct r1; destruct r2; simpl; congruence. Qed.

  (** PARK lands in [RunEnd], by the frozen park rule: a handle is a live host
      process no checkpoint can serialize, so a suspension boundary closes it
      exactly as ExecEnd does and resume re-opens against the same session
      resource. Stated as a definition rather than left implicit so the
      boundary-kind-is-detail decision is carried by the formal side too. *)
  Inductive RuntimeBoundary : Type := ExecEndB | ParkB | CheckpointB | AwaitB.

  Definition boundary_close_reason (_ : RuntimeBoundary) : SessionCloseReason := RunEnd.

  Theorem every_boundary_closes_as_run_end :
    forall b : RuntimeBoundary, boundary_close_reason b = RunEnd.
  Proof. destruct b; reflexivity. Qed.

  (** ** Resource radius on the string vocabulary (GAP-1214).

      The parametric radius model ([ResourceRadius]) instantiated on
      resource STRINGS (hosts, host/path, filesystem paths). The covering
      relation is exact-match-or-slash-prefix -- the `to` (exact resource)
      and `under` (everything under a root) constraint-clause semantics.
      MUST match the Kore Elixir fallback's `res_covers?/2`
      (apps/mashin_core/lib/mashin_core/kore.ex: `p == r or
      starts_with(r, p <> "/")`). CHANGE BOTH.

      Wildcard patterns (`*.example.com`, `/etc/*`) are the step-permissions
      layer (MashinCore.Permissions.Constraints), NOT the kernel radius: the
      kernel decides canonical, normalized resource strings. *)
  Definition res_covers (p r : string) : bool :=
    orb (String.eqb p r) (String.prefix (String.append p "/") r).

  (** The concrete covering relation satisfies the instance obligations. *)
  Lemma res_covers_refl : forall r, res_covers r r = true.
  Proof.
    intros r. unfold res_covers. rewrite String.eqb_refl. reflexivity.
  Qed.

  (** A radius (list of resource entries) allows [r] if some entry covers it. *)
  Definition rv_radius_allows (radius : list string) (r : string) : bool :=
    radius_allows string res_covers radius r.

  (** Optional radius: [None] = no radius declared (unconstrained). *)
  Definition rv_within_radius (radius : option (list string)) (r : string) : bool :=
    within_radius string res_covers radius r.

  (** Effective radius on cloud: declared INTERSECT tenant ceiling (Q4). *)
  Definition rv_effective_radius_allows
    (declared ceiling : option (list string)) (r : string) : bool :=
    effective_radius_allows string res_covers declared ceiling r.

  (** Includes composition: intersection over every contributor (Q7). *)
  Definition rv_composed_radius_allows
    (contribs : list (option (list string))) (r : string) : bool :=
    composed_radius_allows string res_covers contribs r.

  (** THE radius-aware allow-decision (the extraction target alongside
      [rv_capability_allowed]): trust-tiered hierarchy-aware capability
      gate AND effective-radius membership for the directive's resource
      argument ([None] = directive carries no resource). This is the
      full cloud decision of capability-resource-dimension:1. *)
  Definition rv_radius_allowed
    (tl : TrustLevel) (cap : string) (declared : list string)
    (declared_radius ceiling : option (list string))
    (res : option string) : bool :=
    capability_allowed_rc string res_covers string subsumes
      untrusted_caps tested_caps tl cap declared declared_radius ceiling res.

  (* The concrete functions inherit every parametric radius theorem by
     instantiation; sanity checks pinned here prove the specialization
     computes on real host/path shapes. *)

  (** A listed host is within its radius; so is a path under it. *)
  Theorem rv_radius_allows_listed_host :
    rv_within_radius (Some [ "api.example.com" ]) "api.example.com" = true.
  Proof. reflexivity. Qed.

  Theorem rv_radius_allows_path_under_host :
    rv_within_radius (Some [ "api.example.com" ]) "api.example.com/users/1" = true.
  Proof. reflexivity. Qed.

  (** A sibling host is NOT within the radius -- and neither is a host
      that merely shares a suffix (no wildcard semantics in the kernel). *)
  Theorem rv_radius_blocks_other_host :
    rv_within_radius (Some [ "api.example.com" ]) "evil.example.com" = false.
  Proof. reflexivity. Qed.

  (** Filesystem shape: `under "/data"` reaches files below it, not /etc. *)
  Theorem rv_radius_allows_path_under_root :
    rv_within_radius (Some [ "/data" ]) "/data/reports/q3.csv" = true.
  Proof. reflexivity. Qed.

  Theorem rv_radius_blocks_outside_root :
    rv_within_radius (Some [ "/data" ]) "/etc/shadow" = false.
  Proof. reflexivity. Qed.

  (** No radius declared = unconstrained (posture rules live upstairs). *)
  Theorem rv_no_radius_unconstrained :
    rv_within_radius None "anything" = true.
  Proof. reflexivity. Qed.

  (** Ceiling intersection computes: declared allows the host, but the
      tenant ceiling does not -> not effective (GAP-1214's exact scenario:
      declaration is not consent on cloud). *)
  Theorem rv_ceiling_blocks_undeclared_by_tenant :
    rv_effective_radius_allows
      (Some [ "api.example.com"; "internal.example.com" ])
      (Some [ "api.example.com" ])
      "internal.example.com" = false.
  Proof. reflexivity. Qed.

  Theorem rv_ceiling_intersection_allows :
    rv_effective_radius_allows
      (Some [ "api.example.com"; "internal.example.com" ])
      (Some [ "api.example.com" ])
      "api.example.com/v2/users" = true.
  Proof. reflexivity. Qed.

  (** Includes narrowing computes: the composition reaches only what
      EVERY contributor allows. *)
  Theorem rv_composed_narrows :
    rv_composed_radius_allows
      [ Some [ "/data" ]; Some [ "/data/reports" ] ]
      "/data/reports/q3.csv" = true.
  Proof. reflexivity. Qed.

  Theorem rv_composed_blocks_widening :
    rv_composed_radius_allows
      [ Some [ "/data" ]; Some [ "/data/reports" ] ]
      "/data/other.csv" = false.
  Proof. reflexivity. Qed.

  (** The full gate: granted capability + in-radius resource = allowed;
      out-of-radius resource = denied; trust still gates underneath. *)
  Theorem rv_radius_allowed_in_radius :
    rv_radius_allowed Evaluated "network.http" [ "network" ]
      (Some [ "api.example.com" ]) None (Some "api.example.com") = true.
  Proof. reflexivity. Qed.

  Theorem rv_radius_allowed_out_of_radius :
    rv_radius_allowed Evaluated "network.http" [ "network" ]
      (Some [ "api.example.com" ]) None (Some "evil.com") = false.
  Proof. reflexivity. Qed.

  Theorem rv_radius_allowed_trust_still_gates :
    rv_radius_allowed Untrusted "network.http" [ "network" ]
      (Some [ "api.example.com" ]) None (Some "api.example.com") = false.
  Proof. reflexivity. Qed.

  Theorem rv_radius_allowed_no_resource_is_plain_gate :
    forall tl cap declared radius ceiling,
      rv_radius_allowed tl cap declared radius ceiling None
        = rv_capability_allowed tl cap declared.
  Proof.
    intros. unfold rv_radius_allowed, capability_allowed_rc,
      rv_capability_allowed. apply Bool.andb_true_r.
  Qed.

  (* ================================================================= *)
  (* GOVERNED PERCEPTION: the sense vocabulary and the admission        *)
  (* decision (step 5a, 2026-10-05). The inbound mirror of the effect   *)
  (* decision engine above.                                             *)
  (* ================================================================= *)

  (** ** The sense kind vocabulary, with sensitivity classes.

      docs/specs/2026-10-05_SENSOR_API_CONTRACT.md section 4, the initial
      kinds. THIS LIST IS THE MODEL'S AUTHORITY for the kinds the kernel
      admits (plan step 1a registers the same population in
      specs/populations.yaml with payload schema, latency grade and
      retention class; the kernel needs only the kind and its class). A
      kind not in this list is refused [UnknownKind]; a kind whose class on
      the wire differs from the class here is refused [ClassMismatch]; the
      class a row RECORDS is this list's, never the envelope's (contract
      section 3).

      Classes (founder ruling sensing-model:1, 2026-10-05: an ambient kind
      NEVER carries personal content, by construction). The contract labels
      window.*, device.* ambient and place.*, capture.*, mail.* granted, and
      leaves os.*, power.*, net.* unlabelled. Decided here: os.crash, os.unit,
      os.update, power.*, net.* are ambient (machine state, no person in it);
      os.journal is GRANTED, because a journald line is free text from any
      service and can carry a username or a path, so "no personal content by
      construction" cannot be promised for it. Listed under "Morning review"
      in the plan; flip the one entry if ruled otherwise -- every consumer
      derives from this list, so nothing else moves.

      The same vocabulary is registered in the Elixir authority
      MashinCore.SenseKinds (population sense-kinds; plan step 1a), from
      which Lang.Capabilities DERIVES the sense.* verb subtree. This list
      and that authority are gated against each other BOTH WAYS, kind and
      class, by capabilities_test (names the member that moved). Adding a
      kind: register it in sense_kinds.ex AND add it here with its verb
      edge above. CHANGE BOTH. *)
  Definition sense_kinds : list (string * SenseClass) :=
    [ ("os.crash", Ambient);
      ("os.unit", Ambient);
      ("os.update", Ambient);
      ("os.journal", Granted);
      ("fs.change", Granted);
      ("power.battery", Ambient);
      ("power.source", Ambient);
      ("power.thermal", Ambient);
      ("net.link", Ambient);
      ("net.bluetooth", Ambient);
      ("window.focus", Ambient);
      ("window.open", Ambient);
      ("window.close", Ambient);
      ("workspace.change", Ambient);
      ("device.lid", Ambient);
      ("device.dock", Ambient);
      ("device.nfc", Ambient);
      ("place.enter", Granted);
      ("place.leave", Granted);
      ("place.position", Granted);
      ("clipboard.text", Granted);
      ("screen.image", Granted);
      ("screen.text", Granted);
      ("camera.frame", Granted);
      ("audio.clip", Granted);
      ("mail.received", Granted);
      ("mail.body", Granted);
      (* GAP-7295: free text a person typed, so granted by construction. *)
      ("conversation.message", Granted) ].

  (** The class of a kind, from the vocabulary; [None] = unknown kind. *)
  Definition sense_class_of (kind : string) : option SenseClass :=
    match find (fun kc => String.eqb (fst kc) kind) sense_kinds with
    | Some kc => Some (snd kc)
    | None => None
    end.

  Definition sense_known (kind : string) : bool :=
    match sense_class_of kind with Some _ => true | None => false end.

  (** ** Kit-declared kinds (ADR 2026-10-23, founder ruling
      kit-declared-sense-kinds:1; GAP-7623).

      The [app] namespace is RESERVED for the kinds a kit declares in its
      krate manifest. A kit cannot reach [sense_kinds] above (it is the
      platform's closed list), so the run-time vocabulary is an INPUT to
      every perception decision, exactly as the sensor registry and the
      accepted pairs are: [declared] is the (kind, class) list the host
      holds for the kits installed at the moment of the decision.

      The platform list is consulted FIRST and a declaration is read only
      for an [app.]-prefixed kind, so a declaration can never re-class a
      platform kind and can never make a kind outside [app.] known
      ([rv_kind_class_platform_unshadowed], [rv_kind_class_declared_only_app]).
      With nothing declared the vocabulary is exactly the platform's
      ([rv_kind_class_nil]), so every decision below is the one it was
      before kits could declare. *)
  Definition rv_app_kind (kind : string) : bool := String.prefix "app." kind.

  Definition rv_kind_class (declared : list (string * SenseClass)) (kind : string)
    : option SenseClass :=
    match sense_class_of kind with
    | Some c => Some c
    | None =>
        if rv_app_kind kind then
          match find (fun kc => String.eqb (fst kc) kind) declared with
          | Some kc => Some (snd kc)
          | None => None
          end
        else None
    end.

  (** No platform kind is in the reserved namespace (by computation): a
      platform kind added under [app.] fails the build. *)
  Theorem rv_platform_kinds_not_app :
    forallb (fun kc => negb (rv_app_kind (fst kc))) sense_kinds = true.
  Proof. reflexivity. Qed.

  (** A declaration never shadows a platform kind. *)
  Theorem rv_kind_class_platform_unshadowed :
    forall declared kind c,
      sense_class_of kind = Some c -> rv_kind_class declared kind = Some c.
  Proof. intros declared kind c H. unfold rv_kind_class. rewrite H. reflexivity. Qed.

  (** A kind is known only as a platform kind, or as an [app.] kind the
      declared vocabulary names with exactly that class. *)
  Theorem rv_kind_class_declared_only_app :
    forall declared kind c,
      rv_kind_class declared kind = Some c ->
      sense_class_of kind = Some c \/ (rv_app_kind kind = true /\ In (kind, c) declared).
  Proof.
    intros declared kind c H. unfold rv_kind_class in H.
    destruct (sense_class_of kind) as [c0|] eqn:Hp.
    - left. exact H.
    - right. destruct (rv_app_kind kind) eqn:Ha; [| discriminate H].
      destruct (find (fun kc => String.eqb (fst kc) kind) declared) as [[k c1]|] eqn:Hf;
        [| discriminate H].
      injection H as Hc. subst c1.
      apply find_some in Hf. destruct Hf as [Hin Heq]. cbn in Heq.
      apply String.eqb_eq in Heq. subst k. split; [reflexivity | exact Hin].
  Qed.

  (** With nothing declared the vocabulary is the platform's. *)
  Theorem rv_kind_class_nil :
    forall kind, rv_kind_class [] kind = sense_class_of kind.
  Proof.
    intros kind. unfold rv_kind_class.
    destruct (sense_class_of kind); [reflexivity |].
    destruct (rv_app_kind kind); reflexivity.
  Qed.

  (** A declaration outside [app.] is inert. *)
  Theorem rv_kind_class_ignores_non_app :
    forall declared kind,
      rv_app_kind kind = false -> rv_kind_class declared kind = sense_class_of kind.
  Proof.
    intros declared kind Ha. unfold rv_kind_class.
    destruct (sense_class_of kind); [reflexivity | rewrite Ha; reflexivity].
  Qed.

  (** The capability VERB of a kind: the token a machine names in
      `allowed to sense.<kind>` / `denied sense.<kind>` /
      `requires approval for sense.<kind>`. *)
  Definition rv_sense_verb (kind : string) : string :=
    String.append "sense." kind.

  (** Boolean no-duplicates over a string list (first components). *)
  Fixpoint nodup_strb (l : list string) : bool :=
    match l with
    | nil => true
    | x :: rest => andb (negb (existsb (fun y => String.eqb x y) rest)) (nodup_strb rest)
    end.

  (** THE VOCABULARY IS WELL-FORMED: no kind is declared twice, so
      [sense_class_of] is a function of the kind. By computation; a
      duplicate entry fails the build. *)
  Theorem sense_kinds_nodup : nodup_strb (map fst sense_kinds) = true.
  Proof. reflexivity. Qed.

  (** EVERY DECLARED KIND HAS ITS VERB EDGE in [edges], and every sense verb
      edge names a declared kind: the two lists cannot drift. By computation;
      adding a kind without its edge (or an edge without its kind) fails the
      build, which is the point. *)
  Theorem sense_kinds_have_verbs :
    forallb (fun kc => existsb (fun pc => String.eqb (snd pc) (rv_sense_verb (fst kc))) edges)
            sense_kinds = true.
  Proof. reflexivity. Qed.

  Theorem sense_verb_leaves_are_kinds :
    forallb (fun pc =>
               orb (negb (String.prefix "sense." (snd pc)))
                   (orb (existsb (fun kc => String.eqb (snd pc) (rv_sense_verb (fst kc))) sense_kinds)
                        (existsb (fun qc => String.eqb (fst qc) (snd pc)) edges)))
            edges = true.
  Proof. reflexivity. Qed.

  (** ** The subscriber-side grant (ADR decision 4; contract section 9).

      Ingress authorizes the SENDER; the grant decides the RECEIVER. An
      [Ambient] kind needs only the subscription (but an explicit
      `denied sense.<kind>` still carves it out: deny overrides, as
      everywhere); a [Granted] kind needs the machine's document to name it,
      decided by the SAME effective-capability gate every effect uses
      ([rv_cap_effective] on the verb). An unknown kind is never deliverable
      (default deny). *)
  Definition rv_sense_subscription_allowed
    (declared : list (string * SenseClass))
    (kind : string) (allowed denied : list string) : bool :=
    match rv_kind_class declared kind with
    | None => false
    | Some Ambient => negb (cap_denied string subsumes (rv_sense_verb kind) denied)
    | Some Granted => rv_cap_effective (rv_sense_verb kind) allowed denied
    end.

  (** ** The delivery decision (GAP-6369, ruled 2026-10-06).

      A sense is an ORGANIZATION-scoped fact: its sensor was paired under
      one organization and the admission row carries that tenant, so the
      population a sense may reach is that organization's subscribers, as a
      run-lifecycle event is delivered on its organization's topic and
      nowhere else. The bus decides each (admitted sense, subscription) with
      THIS function: the admission's tenant against the subscriber's, and
      the grant the subscription holds. A mismatch is a recorded refusal
      (the row's granted bit is this answer), never silence; a match never
      widens the grant. Nil is one tenant: a cell with no organization
      admits under "" and its subscribers subscribe under "". *)
  Definition rv_sense_delivery_allowed
    (env_tenant sub_tenant : string) (granted : bool) : bool :=
    andb (String.eqb env_tenant sub_tenant) granted.

  (** Total: the decision is one of two answers, no third path. *)
  Theorem rv_sense_delivery_allowed_total :
    forall env_tenant sub_tenant granted,
      rv_sense_delivery_allowed env_tenant sub_tenant granted = true \/
      rv_sense_delivery_allowed env_tenant sub_tenant granted = false.
  Proof.
    intros. destruct (rv_sense_delivery_allowed env_tenant sub_tenant granted); auto.
  Qed.

  (** NON-AMPLIFICATION, the tenant half: another organization's subscriber
      is never delivered to, whatever its grant says. *)
  Theorem rv_sense_delivery_mismatch_never_delivers :
    forall env_tenant sub_tenant granted,
      env_tenant <> sub_tenant ->
      rv_sense_delivery_allowed env_tenant sub_tenant granted = false.
  Proof.
    intros env_tenant sub_tenant granted Hne. unfold rv_sense_delivery_allowed.
    destruct (String.eqb env_tenant sub_tenant) eqn:E.
    - apply String.eqb_eq in E. contradiction.
    - reflexivity.
  Qed.

  (** NON-AMPLIFICATION, the grant half: a delivery is never granted beyond
      the subscription's grant, and never across a tenant boundary. *)
  Theorem rv_sense_delivery_allowed_no_amplification :
    forall env_tenant sub_tenant granted,
      rv_sense_delivery_allowed env_tenant sub_tenant granted = true ->
      granted = true /\ env_tenant = sub_tenant.
  Proof.
    intros env_tenant sub_tenant granted H. unfold rv_sense_delivery_allowed in H.
    apply Bool.andb_true_iff in H. destruct H as [He Hg].
    apply String.eqb_eq in He. auto.
  Qed.

  (** Within one organization the decision IS the grant: the tenant check
      neither narrows nor widens what the subscription decided. *)
  Theorem rv_sense_delivery_match_is_grant :
    forall tenant granted,
      rv_sense_delivery_allowed tenant tenant granted = granted.
  Proof.
    intros tenant granted. unfold rv_sense_delivery_allowed.
    rewrite String.eqb_refl. reflexivity.
  Qed.

  (** Witnesses, so no case is dead vocabulary. *)
  Theorem rv_sense_delivery_witnesses :
    rv_sense_delivery_allowed "org_a" "org_a" true = true
    /\ rv_sense_delivery_allowed "org_a" "org_b" true = false
    /\ rv_sense_delivery_allowed "org_a" "org_a" false = false
    /\ rv_sense_delivery_allowed "" "" true = true
    /\ rv_sense_delivery_allowed "org_a" "" true = false.
  Proof. repeat split; reflexivity. Qed.

  (** ** The admission decision: a KERNEL decision at ingress.

      The ADR's finding: ingress today is Elixir policy, recorded but not
      kernel-decided; perception is "proven-governed" only when the kernel
      takes the decision. This is that decision, over exactly the inputs
      the contract names (sections 5b, 6, 7, 10), in the order the host
      checks them (ADR "Runtime changes", Governance.Ingress row):

        1. the sensor is registered                 else [UnregisteredSensor]
        2. the signature verified (input bit)       else [BadSignature]
        3. the registration is not revoked          else [SensorRevoked]
        4. the envelope is within the sensor's emit scope
           (bound computer AND the pairing's organization
            AND an emittable kind)                   else [ScopeViolation]
        5. the kind is in the vocabulary            else [UnknownKind]
        6. the wire class is the vocabulary's class else [ClassMismatch]
        7. source_time is within the freshness window of received_at
                                                    else [Stale]
        8. (sensor, seq) was not already accepted   else [Duplicate]
        9. ADMIT.

      Registration precedes signature because verification needs the
      registered key; revocation precedes scope because a revoked key
      refuses EVERY later envelope whatever it claims (contract 5b);
      duplicate is last so a replayed envelope that also fails an earlier
      check is refused for the earlier, more serious reason.

      Inputs: the registry (one [SensorScope] per registered sensor), the
      record's clock at arrival, the kind's freshness window (in the same
      ticks), the accepted (sensor, seq) pairs, and the envelope. The
      signature bit is an INPUT: Ed25519 is abstracted exactly as
      StandingAuthenticity.v abstracts it; SensorAuthenticity.v (step 5b)
      carries the unforgeability side. *)

  Definition rv_find_sensor (registry : list SensorScope) (id : string)
    : option SensorScope :=
    find (fun s => String.eqb (ss_sensor s) id) registry.

  (** Within scope: the bound computer, the organization the pairing was
      approved under (GAP-6369: a sensor paired by one organization cannot
      speak on another's door; a registration naming none, "", speaks only
      on a door naming none) and an emittable kind. *)
  Definition rv_in_scope (s : SensorScope) (env : SenseEnvelope) : bool :=
    andb (String.eqb (ss_computer s) (env_computer env))
         (andb (String.eqb (ss_tenant s) (env_tenant env))
               (existsb (fun k => String.eqb k (env_kind env)) (ss_kinds s))).

  (** |received_at - source_time| <= window, stated without subtraction. *)
  Definition rv_fresh (received_at source_time window : nat) : bool :=
    andb (Nat.leb source_time (received_at + window))
         (Nat.leb received_at (source_time + window)).

  Definition rv_seen (seen : list (string * nat)) (sensor : string) (seq : nat) : bool :=
    existsb (fun p => andb (String.eqb (fst p) sensor) (Nat.eqb (snd p) seq)) seen.

  Definition rv_admit_sense
    (declared : list (string * SenseClass))
    (registry : list SensorScope) (received_at window : nat)
    (seen : list (string * nat)) (env : SenseEnvelope) : AdmissionDecision :=
    match rv_find_sensor registry (env_sensor env) with
    | None => Refuse UnregisteredSensor
    | Some s =>
        if negb (env_sig_verified env) then Refuse BadSignature
        else if ss_revoked s then Refuse SensorRevoked
        else if negb (rv_in_scope s env) then Refuse ScopeViolation
        else match rv_kind_class declared (env_kind env) with
             | None => Refuse UnknownKind
             | Some c =>
                 if negb (sense_class_eqb c (env_class env)) then Refuse ClassMismatch
                 else if negb (rv_fresh received_at (env_source_time env) window) then Refuse Stale
                 else if rv_seen seen (env_sensor env) (env_seq env) then Refuse Duplicate
                 else Admit
             end
    end.

  (** The admit CASE, as one boolean: every check passes. This is the
      specification the decision is proven against. *)
  Definition rv_admit_checks
    (declared : list (string * SenseClass))
    (registry : list SensorScope) (received_at window : nat)
    (seen : list (string * nat)) (env : SenseEnvelope) : bool :=
    match rv_find_sensor registry (env_sensor env) with
    | None => false
    | Some s =>
        andb (env_sig_verified env)
        (andb (negb (ss_revoked s))
        (andb (rv_in_scope s env)
        (andb (match rv_kind_class declared (env_kind env) with
               | Some c => sense_class_eqb c (env_class env)
               | None => false
               end)
        (andb (rv_fresh received_at (env_source_time env) window)
              (negb (rv_seen seen (env_sensor env) (env_seq env)))))))
    end.

  (* --- TOTALITY --- *)

  (** (B1 for perception) Every admission request is DECIDED: admit or
      refuse with a reason, no stuck third path. Total by construction
      (every match is exhaustive). *)
  Theorem rv_admit_sense_total :
    forall declared registry received_at window seen env,
      rv_admit_sense declared registry received_at window seen env = Admit \/
      exists r, rv_admit_sense declared registry received_at window seen env = Refuse r.
  Proof.
    intros. destruct (rv_admit_sense declared registry received_at window seen env) as [| r].
    - left. reflexivity.
    - right. exists r. reflexivity.
  Qed.

  (* --- THE CHARACTERIZATION: admit iff every check passes --- *)

  Theorem rv_admit_sense_admit_iff :
    forall declared registry received_at window seen env,
      rv_admit_sense declared registry received_at window seen env = Admit <->
      rv_admit_checks declared registry received_at window seen env = true.
  Proof.
    intros declared registry received_at window seen env.
    unfold rv_admit_sense, rv_admit_checks.
    destruct (rv_find_sensor registry (env_sensor env)) as [s|].
    - destruct (env_sig_verified env); simpl.
      + destruct (ss_revoked s); simpl.
        * split; intros H; discriminate H.
        * destruct (rv_in_scope s env); simpl.
          -- destruct (rv_kind_class declared (env_kind env)) as [c|].
             ++ destruct (sense_class_eqb c (env_class env)); simpl.
                ** destruct (rv_fresh received_at (env_source_time env) window); simpl.
                   --- destruct (rv_seen seen (env_sensor env) (env_seq env)); simpl.
                       +++ split; intros H; discriminate H.
                       +++ split; intros _; reflexivity.
                   --- split; intros H; discriminate H.
                ** split; intros H; discriminate H.
             ++ split; intros H; discriminate H.
          -- split; intros H; discriminate H.
      + split; intros H; discriminate H.
    - split; intros H; discriminate H.
  Qed.

  (* --- DEFAULT DENY --- *)

  (** (B2 for perception) An envelope matching no admit case is REFUSED:
      if any check fails, the decision is a refusal with a reason. There is
      no input on which the kernel admits by omission. *)
  Theorem rv_admit_sense_default_deny :
    forall declared registry received_at window seen env,
      rv_admit_checks declared registry received_at window seen env = false ->
      exists r, rv_admit_sense declared registry received_at window seen env = Refuse r.
  Proof.
    intros declared registry received_at window seen env Hfail.
    destruct (rv_admit_sense_total declared registry received_at window seen env) as [Had | Hrefuse].
    - apply rv_admit_sense_admit_iff in Had. rewrite Had in Hfail. discriminate Hfail.
    - exact Hrefuse.
  Qed.

  (** Refusal is exactly the complement of admission: a refused envelope
      failed some check. (Together with [rv_admit_sense_default_deny], the
      decision IS the specification.) *)
  Theorem rv_admit_sense_refuse_iff :
    forall declared registry received_at window seen env,
      (exists r, rv_admit_sense declared registry received_at window seen env = Refuse r) <->
      rv_admit_checks declared registry received_at window seen env = false.
  Proof.
    intros declared registry received_at window seen env. split.
    - intros [r Hr].
      destruct (rv_admit_checks declared registry received_at window seen env) eqn:Hc.
      + apply rv_admit_sense_admit_iff in Hc. rewrite Hc in Hr. discriminate Hr.
      + reflexivity.
    - apply rv_admit_sense_default_deny.
  Qed.

  (* --- NO AMPLIFICATION --- *)

  (** An ADMITTED sense claims nothing beyond what was registered and
      declared: its sensor is registered and not revoked, its signature
      verified, its computer is the registration's bound computer, its kind
      is in the registration's emit scope AND in the vocabulary, its
      organization is the one the pairing was approved under, and the
      class the row records (the vocabulary's) is the class on the wire. So
      a sensor cannot mint a kind it was not registered for, speak for
      another computer or another organization, or relabel a granted kind
      as ambient -- the emit-side mirror of grant-what-you-name. *)
  Theorem rv_admit_sense_no_amplification :
    forall declared registry received_at window seen env,
      rv_admit_sense declared registry received_at window seen env = Admit ->
      exists s,
        rv_find_sensor registry (env_sensor env) = Some s
        /\ ss_revoked s = false
        /\ env_sig_verified env = true
        /\ ss_computer s = env_computer env
        /\ ss_tenant s = env_tenant env
        /\ In (env_kind env) (ss_kinds s)
        /\ rv_kind_class declared (env_kind env) = Some (env_class env)
        /\ rv_fresh received_at (env_source_time env) window = true
        /\ rv_seen seen (env_sensor env) (env_seq env) = false.
  Proof.
    intros declared registry received_at window seen env Had.
    apply rv_admit_sense_admit_iff in Had.
    unfold rv_admit_checks in Had.
    destruct (rv_find_sensor registry (env_sensor env)) as [s|] eqn:Hfind;
      [| discriminate Had].
    exists s.
    apply Bool.andb_true_iff in Had. destruct Had as [Hver Had].
    apply Bool.andb_true_iff in Had. destruct Had as [Hrev Had].
    apply Bool.andb_true_iff in Had. destruct Had as [Hscope Had].
    apply Bool.andb_true_iff in Had. destruct Had as [Hclass Had].
    apply Bool.andb_true_iff in Had. destruct Had as [Hfresh Hseen].
    unfold rv_in_scope in Hscope.
    apply Bool.andb_true_iff in Hscope. destruct Hscope as [Hcomp Hscope].
    apply Bool.andb_true_iff in Hscope. destruct Hscope as [Hten Hkind].
    apply String.eqb_eq in Hcomp. apply String.eqb_eq in Hten.
    apply existsb_exists in Hkind. destruct Hkind as [k [Hin Hk]].
    apply String.eqb_eq in Hk. subst k.
    repeat split; try assumption.
    - apply Bool.negb_true_iff in Hrev. exact Hrev.
    - destruct (rv_kind_class declared (env_kind env)) as [c|]; [| discriminate Hclass].
      destruct c; destruct (env_class env); simpl in Hclass; try discriminate Hclass;
        reflexivity.
    - apply Bool.negb_true_iff in Hseen. exact Hseen.
  Qed.

  (** A revoked registration refuses every later envelope, whatever it
      claims (contract 5b), once the sensor is known and its signature
      verifies. *)
  Theorem rv_revoked_refuses :
    forall declared registry received_at window seen env s,
      rv_find_sensor registry (env_sensor env) = Some s ->
      env_sig_verified env = true ->
      ss_revoked s = true ->
      rv_admit_sense declared registry received_at window seen env = Refuse SensorRevoked.
  Proof.
    intros declared registry received_at window seen env s Hfind Hver Hrev.
    unfold rv_admit_sense. rewrite Hfind, Hver, Hrev. reflexivity.
  Qed.

  (** An unregistered sensor is refused before anything else is looked at:
      a push with no registered key is never a sense (contract section 5). *)
  Theorem rv_unregistered_refuses :
    forall declared registry received_at window seen env,
      rv_find_sensor registry (env_sensor env) = None ->
      rv_admit_sense declared registry received_at window seen env = Refuse UnregisteredSensor.
  Proof.
    intros declared registry received_at window seen env Hnone.
    unfold rv_admit_sense. rewrite Hnone. reflexivity.
  Qed.

  (** An unverified signature is refused before scope, kind or freshness
      are consulted: the host verifies before anything else (contract 6). *)
  Theorem rv_bad_signature_refuses :
    forall declared registry received_at window seen env s,
      rv_find_sensor registry (env_sensor env) = Some s ->
      env_sig_verified env = false ->
      rv_admit_sense declared registry received_at window seen env = Refuse BadSignature.
  Proof.
    intros declared registry received_at window seen env s Hfind Hver.
    unfold rv_admit_sense. rewrite Hfind, Hver. reflexivity.
  Qed.

  (** EVERY REFUSAL REASON IS REACHABLE: for each of the eight reasons there
      is an input the kernel refuses with exactly that reason, so no reason
      is dead vocabulary (the fault-injection discipline, applied to the
      enum: a constructor nothing can produce would be a row nothing can
      write). Witnesses by computation. *)
  Definition rv_witness_scope : SensorScope :=
    mk_sensor_scope "snsr_1" "cell_1" "org_1" [ "power.battery"; "clipboard.text" ] false.

  Definition rv_witness_env : SenseEnvelope :=
    mk_sense_envelope "power.battery" Ambient "snsr_1" "cell_1" "org_1" 1 100 true.

  Theorem rv_witness_admits :
    rv_admit_sense [] [ rv_witness_scope ] 100 5 [] rv_witness_env = Admit.
  Proof. reflexivity. Qed.

  Theorem rv_refusal_reasons_all_reachable :
    forall r : SenseRefusal,
      exists registry received_at window seen env,
        rv_admit_sense [] registry received_at window seen env = Refuse r.
  Proof.
    intros r. destruct r.
    - (* UnregisteredSensor: empty registry *)
      exists [], 100, 5, [], rv_witness_env. reflexivity.
    - (* BadSignature *)
      exists [ rv_witness_scope ], 100, 5, [],
        (mk_sense_envelope "power.battery" Ambient "snsr_1" "cell_1" "org_1" 1 100 false).
      reflexivity.
    - (* Revoked *)
      exists [ mk_sensor_scope "snsr_1" "cell_1" "org_1" [ "power.battery" ] true ], 100, 5, [],
        rv_witness_env. reflexivity.
    - (* ScopeViolation: a kind outside the emit scope *)
      exists [ rv_witness_scope ], 100, 5, [],
        (mk_sense_envelope "os.crash" Ambient "snsr_1" "cell_1" "org_1" 1 100 true).
      reflexivity.
    - (* UnknownKind: in scope by registration, but not a vocabulary kind *)
      exists [ mk_sensor_scope "snsr_1" "cell_1" "org_1" [ "made.up" ] false ], 100, 5, [],
        (mk_sense_envelope "made.up" Ambient "snsr_1" "cell_1" "org_1" 1 100 true).
      reflexivity.
    - (* ClassMismatch: a granted kind claimed as ambient *)
      exists [ rv_witness_scope ], 100, 5, [],
        (mk_sense_envelope "clipboard.text" Ambient "snsr_1" "cell_1" "org_1" 1 100 true).
      reflexivity.
    - (* Stale: source_time outside the window *)
      exists [ rv_witness_scope ], 100, 5, [],
        (mk_sense_envelope "power.battery" Ambient "snsr_1" "cell_1" "org_1" 1 50 true).
      reflexivity.
    - (* Duplicate: (sensor, seq) already accepted *)
      exists [ rv_witness_scope ], 100, 5, [ ("snsr_1", 1) ], rv_witness_env.
      reflexivity.
  Qed.

  (** A sensor registered on one computer cannot speak for another
      (contract 5b, the scope's computer binding). *)
  Theorem rv_wrong_computer_refuses :
    rv_admit_sense [] [ rv_witness_scope ] 100 5 []
      (mk_sense_envelope "power.battery" Ambient "snsr_1" "cell_OTHER" "org_1" 1 100 true)
      = Refuse ScopeViolation.
  Proof. reflexivity. Qed.

  (** A sensor paired under one organization cannot speak on another's door
      (GAP-6369: the tenant is an input to the kernel's scope check, not an
      Elixir filter beside it). *)
  Theorem rv_wrong_tenant_refuses :
    rv_admit_sense [] [ rv_witness_scope ] 100 5 []
      (mk_sense_envelope "power.battery" Ambient "snsr_1" "cell_1" "org_OTHER" 1 100 true)
      = Refuse ScopeViolation.
  Proof. reflexivity. Qed.

  (** A registration naming no organization ("") speaks on a door naming
      none, and on no other: nil is one tenant, not a wildcard. *)
  Theorem rv_unbound_tenant_matches_unbound_door :
    rv_admit_sense [] [ mk_sensor_scope "snsr_1" "cell_1" "" [ "power.battery" ] false ] 100 5 []
      (mk_sense_envelope "power.battery" Ambient "snsr_1" "cell_1" "" 1 100 true)
      = Admit.
  Proof. reflexivity. Qed.

  Theorem rv_unbound_tenant_refused_on_bound_door :
    rv_admit_sense [] [ mk_sensor_scope "snsr_1" "cell_1" "" [ "power.battery" ] false ] 100 5 []
      (mk_sense_envelope "power.battery" Ambient "snsr_1" "cell_1" "org_1" 1 100 true)
      = Refuse ScopeViolation.
  Proof. reflexivity. Qed.

  (** A replayed envelope with a FRESH seq is still refused once outside
      its window (contract 5b: freshness defeats replay independently of
      the duplicate check). *)
  Theorem rv_replay_outside_window_refused :
    rv_admit_sense [] [ rv_witness_scope ] 200 5 []
      (mk_sense_envelope "power.battery" Ambient "snsr_1" "cell_1" "org_1" 99 100 true)
      = Refuse Stale.
  Proof. reflexivity. Qed.

  (* --- The admission request is not a capability exercise --- *)

  (** The inbound admission request needs no MACHINE capability, BY NAME
      rather than by fall-through (the await_op precedent): its decision is
      [rv_admit_sense], and the receiver's grant is decided on the verb. *)
  Theorem rv_sense_admit_requires_no_capability :
    rv_required_cap Directives.admission_request_tag = None.
  Proof. reflexivity. Qed.

  (* --- The read grant rides the general theorems, pinned --- *)

  (** Naming the family grants its kinds; naming the root grants all
      perception (parent grants child, by prefix subsumption). *)
  Theorem rv_sense_family_grants_kind :
    rv_cap_granted "sense.mail.received" [ "sense.mail" ] = true.
  Proof. reflexivity. Qed.

  Theorem rv_sense_root_grants_kind :
    rv_cap_granted "sense.clipboard.text" [ "sense" ] = true.
  Proof. reflexivity. Qed.

  (** Sibling kinds never grant each other: a clipboard grant is not a
      screen grant, and headers are not the body. *)
  Theorem rv_sense_sibling_does_not_grant :
    rv_cap_granted "sense.screen.image" [ "sense.clipboard.text" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_mail_received_does_not_grant_body :
    rv_cap_granted "sense.mail.body" [ "sense.mail.received" ] = false.
  Proof. reflexivity. Qed.

  (** Senses and effects are disjoint authorities: no effect grant reaches a
      sense verb, and no sense grant reaches an effect. *)
  Theorem rv_effect_grant_does_not_reach_sense :
    rv_cap_granted "sense.mail.received" [ "network"; "filesystem"; "model"; "memory" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_sense_grant_does_not_reach_effect :
    rv_cap_granted "network.http" [ "sense" ] = false.
  Proof. reflexivity. Qed.

  (** No low tier reaches a granted kind from its baseline, whatever it
      declares (the baselines carry no sense verb). *)
  Theorem rv_untrusted_blocks_sense :
    forall declared,
      rv_capability_allowed Untrusted "sense.clipboard.text" declared = false.
  Proof. intros; reflexivity. Qed.

  Theorem rv_tested_baseline_blocks_sense :
    forall declared,
      rv_capability_allowed Tested "sense.clipboard.text" declared = false.
  Proof. intros; reflexivity. Qed.

  (** The subscriber-side grant, pinned on both classes: an ambient kind
      needs no grant; a granted kind without the grant is refused; a granted
      kind under a family grant is delivered; an explicit deny carves an
      ambient kind out; an unknown kind is never deliverable. *)
  Theorem rv_ambient_needs_no_grant :
    rv_sense_subscription_allowed [] "power.battery" [] [] = true.
  Proof. reflexivity. Qed.

  Theorem rv_granted_without_grant_refused :
    rv_sense_subscription_allowed [] "clipboard.text" [] [] = false.
  Proof. reflexivity. Qed.

  Theorem rv_granted_under_family_grant :
    rv_sense_subscription_allowed [] "mail.received" [ "sense.mail" ] [] = true.
  Proof. reflexivity. Qed.

  Theorem rv_deny_carves_ambient_out :
    rv_sense_subscription_allowed [] "window.focus" [] [ "sense.window" ] = false.
  Proof. reflexivity. Qed.

  Theorem rv_unknown_kind_never_deliverable :
    forall allowed denied,
      rv_sense_subscription_allowed [] "made.up" allowed denied = false.
  Proof. intros; reflexivity. Qed.

  (* --- Kit-declared kinds in the two decisions (ADR 2026-10-23) --- *)

  (** Outside the reserved namespace the declared vocabulary changes no
      decision: admission and the grant are, for every platform (and every
      unknown non-[app.]) kind, exactly what they are with nothing declared. *)
  Theorem rv_admit_sense_nil_declared :
    forall declared registry received_at window seen env,
      rv_app_kind (env_kind env) = false ->
      rv_admit_sense declared registry received_at window seen env
        = rv_admit_sense [] registry received_at window seen env.
  Proof.
    intros declared registry received_at window seen env Ha. unfold rv_admit_sense.
    rewrite (rv_kind_class_ignores_non_app declared (env_kind env) Ha).
    rewrite (rv_kind_class_ignores_non_app [] (env_kind env) Ha). reflexivity.
  Qed.

  Theorem rv_sense_subscription_nil_declared :
    forall declared kind allowed denied,
      rv_app_kind kind = false ->
      rv_sense_subscription_allowed declared kind allowed denied
        = rv_sense_subscription_allowed [] kind allowed denied.
  Proof.
    intros declared kind allowed denied Ha. unfold rv_sense_subscription_allowed.
    rewrite (rv_kind_class_ignores_non_app declared kind Ha).
    rewrite (rv_kind_class_ignores_non_app [] kind Ha). reflexivity.
  Qed.

  (** OBLIGATION (3): a kind absent from the effective vocabulary (no
      platform kind, no declaration: never declared, or its kit removed) is
      never admitted, whatever the registry, the clock or the envelope say. *)
  Theorem rv_admit_sense_unknown_never_admitted :
    forall declared registry received_at window seen env,
      rv_kind_class declared (env_kind env) = None ->
      rv_admit_sense declared registry received_at window seen env <> Admit.
  Proof.
    intros declared registry received_at window seen env Hnone Had.
    destruct (rv_admit_sense_no_amplification declared registry received_at window seen env Had)
      as [s [_ [_ [_ [_ [_ [_ [Hclass _]]]]]]]].
    rewrite Hnone in Hclass. discriminate Hclass.
  Qed.

  (** OBLIGATION (4): the class an admitted sense carries is the
      vocabulary's, and for an [app.] kind that is the DECLARATION's: the
      envelope's claim is admitted only when it equals it. *)
  Theorem rv_admit_sense_class_is_declared :
    forall declared registry received_at window seen env,
      rv_admit_sense declared registry received_at window seen env = Admit ->
      sense_class_of (env_kind env) = Some (env_class env)
      \/ (rv_app_kind (env_kind env) = true /\ In (env_kind env, env_class env) declared).
  Proof.
    intros declared registry received_at window seen env Had.
    destruct (rv_admit_sense_no_amplification declared registry received_at window seen env Had)
      as [s [_ [_ [_ [_ [_ [_ [Hclass _]]]]]]]].
    apply rv_kind_class_declared_only_app. exact Hclass.
  Qed.

  (** OBLIGATION (2): declaring a GRANTED kind grants no read. A machine
      whose document names nothing is never granted the subscription, so no
      delivery of the kind can be granted to it either
      ([rv_sense_delivery_allowed_no_amplification] needs the grant). *)
  Theorem rv_declared_granted_grants_no_read :
    forall declared kind denied,
      rv_kind_class declared kind = Some Granted ->
      rv_sense_subscription_allowed declared kind [] denied = false.
  Proof.
    intros declared kind denied H. unfold rv_sense_subscription_allowed. rewrite H.
    reflexivity.
  Qed.

  (** Witnesses, by computation, so the declared case is no dead vocabulary. *)
  Definition rv_witness_declared : list (string * SenseClass) :=
    [ ("app.weather.reading", Granted) ].

  Definition rv_witness_app_scope : SensorScope :=
    mk_sensor_scope "snsr_w" "cell_1" "org_1" [ "app.weather.reading" ] false.

  (** A declared kind, in the sensor's scope, under its declared class, is
      admitted exactly as a platform kind is. *)
  Theorem rv_declared_app_kind_admitted :
    rv_admit_sense rv_witness_declared [ rv_witness_app_scope ] 100 5 []
      (mk_sense_envelope "app.weather.reading" Granted "snsr_w" "cell_1" "org_1" 1 100 true)
      = Admit.
  Proof. reflexivity. Qed.

  (** The same envelope with no kit declaring the kind is UnknownKind
      (GAP-7623: an undeclared app.* kind is refused, never broadcast). *)
  Theorem rv_undeclared_app_kind_refused :
    rv_admit_sense [] [ rv_witness_app_scope ] 100 5 []
      (mk_sense_envelope "app.weather.reading" Granted "snsr_w" "cell_1" "org_1" 1 100 true)
      = Refuse UnknownKind.
  Proof. reflexivity. Qed.

  (** The class is the DECLARATION's, never the sensor's: a declared granted
      kind claimed as ambient is a ClassMismatch. *)
  Theorem rv_declared_app_kind_class_is_declared :
    rv_admit_sense rv_witness_declared [ rv_witness_app_scope ] 100 5 []
      (mk_sense_envelope "app.weather.reading" Ambient "snsr_w" "cell_1" "org_1" 1 100 true)
      = Refuse ClassMismatch.
  Proof. reflexivity. Qed.

  (** A declaration naming a platform kind with another class re-classes
      nothing: power.battery stays ambient. *)
  Theorem rv_declaration_cannot_reclass_platform :
    rv_admit_sense [ ("power.battery", Granted) ] [ rv_witness_scope ] 100 5 [] rv_witness_env
      = Admit.
  Proof. reflexivity. Qed.

  (** A declaration outside the reserved namespace makes nothing known. *)
  Theorem rv_declaration_outside_app_is_inert :
    rv_admit_sense [ ("made.up", Ambient) ]
      [ mk_sensor_scope "snsr_1" "cell_1" "org_1" [ "made.up" ] false ] 100 5 []
      (mk_sense_envelope "made.up" Ambient "snsr_1" "cell_1" "org_1" 1 100 true)
      = Refuse UnknownKind.
  Proof. reflexivity. Qed.

  (** The grant reads the declared class the same way: a declared granted
      kind needs its grant, the family grant `sense.app` covers it, and an
      undeclared kind is never deliverable whatever is granted. *)
  Theorem rv_declared_granted_needs_grant :
    rv_sense_subscription_allowed rv_witness_declared "app.weather.reading" [] [] = false.
  Proof. reflexivity. Qed.

  Theorem rv_declared_granted_under_family_grant :
    rv_sense_subscription_allowed rv_witness_declared "app.weather.reading" [ "sense.app" ] []
      = true.
  Proof. reflexivity. Qed.

  Theorem rv_undeclared_app_kind_never_deliverable :
    forall allowed denied,
      rv_sense_subscription_allowed [] "app.weather.reading" allowed denied = false.
  Proof. intros; reflexivity. Qed.

  (* --- Resource radius applies to sense verbs exactly as to effects --- *)

  (** `allowed to sense.mail.received from "@acme.com"`: the kernel's radius
      gate on the sense verb admits the listed sender and refuses another,
      and trust still gates underneath. Same [rv_radius_allowed] as every
      effect; no new mechanism. *)
  Theorem rv_sense_radius_allows_listed :
    rv_radius_allowed Evaluated "sense.mail.received" [ "sense.mail.received" ]
      (Some [ "@acme.com" ]) None (Some "@acme.com") = true.
  Proof. reflexivity. Qed.

  Theorem rv_sense_radius_blocks_other :
    rv_radius_allowed Evaluated "sense.mail.received" [ "sense.mail.received" ]
      (Some [ "@acme.com" ]) None (Some "@evil.com") = false.
  Proof. reflexivity. Qed.

  Theorem rv_sense_radius_trust_still_gates :
    rv_radius_allowed Untrusted "sense.mail.received" [ "sense.mail.received" ]
      (Some [ "@acme.com" ]) None (Some "@acme.com") = false.
  Proof. reflexivity. Qed.

  Theorem rv_sense_radius_ceiling_blocks :
    rv_radius_allowed Evaluated "sense.place.enter" [ "sense.place" ]
      (Some [ "home"; "office" ]) (Some [ "home" ]) (Some "office") = false.
  Proof. reflexivity. Qed.


  (* ===================================================================== *)
  (** ** OBLIGATION (5): a kit upgrade cannot widen admitted perception
      without the owner's recorded grant (ADR 2026-10-23 Kit-Declared Sense
      Kinds, decisions 6 and 11; founder ruling
      kit-perception-widening-regrant:1; GAP-7643).

      The kernel no longer takes the declared vocabulary as a finished list
      the host computed. It takes the vocabulary-change LOG, one event per
      [:sense_vocabulary] kernel_input decision group, and folds it itself:

        - [VManifest krate decls]: one install or upgrade of [krate]'s
          manifest, every (kind, class, emit scope) it declares. Whether it
          is a first install or an upgrade, and which of its parts WIDEN,
          is decided HERE from the state the log already built, never read
          from a label the host wrote. A first install's kinds join (the
          install is the owner's decision). On an upgrade a part joins at
          once only when it does not widen its own prior declaration (same
          class, an emit scope inside the old one); every other part (a
          kind not declared before, a class change, a transport gained) is
          HELD, and the prior declaration stays in force. Kinds the
          manifest no longer names leave. Each upgrade replaces the krate's
          held set, so a grant always answers the manifest in force.
        - [VGrant krate owner]: the owner's recorded widening grant
          ([sense.vocabulary.widening_granted]); it joins every part the
          krate holds, and only when [owner] names someone.
        - [VRemove krate]: the krate is removed; its kinds and held parts
          leave, and a later install is a first install again.

      A kind is ever active under one krate only (a kind another krate holds
      is never re-declared by a put), so the folded vocabulary is a
      function of the kind ([rv_vocabulary_of_wf]).

      The theorems: every declaration active after any finite suffix of the
      log is dominated by one active before it (same krate, kind and class,
      an emit scope no wider) or by one the suffix AUTHORIZED: a first
      install's own declaration, or a held part joined by a grant naming
      its owner ([rv_vocab_log_dominated]); so every sense admitted after
      the suffix is admitted under the vocabulary in force before it or
      under such an authorization ([rv_admit_sense_vlog_no_ungranted_widening]);
      and a kind an upgrade adds is unknown to both decisions until the
      grant, so no standing grant, a namespace prefix grant included,
      reaches it ([rv_vocab_prefix_grant_never_covers_widening]). *)

  (* [++] below is list append: the file opens string_scope above. *)
  Local Open Scope list_scope.

  Record VocabDecl := mk_vocab_decl {
    vd_krate : string;
    vd_kind : string;
    vd_class : SenseClass;
    vd_emit : list string
  }.

  Inductive VocabEvent :=
  | VManifest (krate : string) (decls : list (string * SenseClass * list string))
  | VGrant (krate : string) (owner : string)
  | VRemove (krate : string).

  Record VocabState := mk_vocab_state {
    vs_active : list VocabDecl;
    vs_pending : list VocabDecl;
    vs_installed : list string
  }.

  Definition rv_vocab_empty : VocabState := mk_vocab_state [] [] [].

  Definition rv_vocab_installed (st : VocabState) (krate : string) : bool :=
    existsb (fun k => String.eqb k krate) (vs_installed st).

  Definition rv_vocab_active_for (active : list VocabDecl) (kind : string)
    : option VocabDecl :=
    find (fun d => String.eqb (vd_kind d) kind) active.

  Definition rv_vocab_own_prior (active : list VocabDecl) (krate kind : string)
    : option VocabDecl :=
    find (fun d => andb (String.eqb (vd_kind d) kind) (String.eqb (vd_krate d) krate)) active.

  Definition rv_vocab_taken (active : list VocabDecl) (krate kind : string) : bool :=
    existsb (fun d => andb (String.eqb (vd_kind d) kind) (negb (String.eqb (vd_krate d) krate)))
            active.

  (** Put a declaration in force: it replaces its kind's entry, unless the
      kind is held by ANOTHER krate, in which case nothing changes. *)
  Definition rv_vocab_put (active : list VocabDecl) (d : VocabDecl) : list VocabDecl :=
    if rv_vocab_taken active (vd_krate d) (vd_kind d) then active
    else d :: filter (fun x => negb (String.eqb (vd_kind x) (vd_kind d))) active.

  (** [a] is inside [b] as a set of transports. *)
  Definition rv_emit_sub (a b : list string) : bool :=
    forallb (fun t => existsb (fun u => String.eqb u t) b) a.

  (** A part WIDENS its prior declaration when there is none (a new kind),
      when its class differs, or when its emit scope is not inside the old. *)
  Definition rv_vocab_widens (prior : option VocabDecl) (d : VocabDecl) : bool :=
    match prior with
    | None => true
    | Some p => orb (negb (sense_class_eqb (vd_class p) (vd_class d)))
                    (negb (rv_emit_sub (vd_emit d) (vd_emit p)))
    end.

  Definition rv_vocab_decl_of (krate : string) (x : string * SenseClass * list string)
    : VocabDecl :=
    match x with (kind, c, emit) => mk_vocab_decl krate kind c emit end.

  Definition rv_not_krate (krate : string) (d : VocabDecl) : bool :=
    negb (String.eqb (vd_krate d) krate).

  (** On an upgrade, a part is held when it widens the krate's OWN prior
      declaration of its kind (read from the state before the event). *)
  Definition rv_vocab_held (st : VocabState) (krate : string) (d : VocabDecl) : bool :=
    rv_vocab_widens (rv_vocab_own_prior (vs_active st) krate (vd_kind d)) d.

  (** What an upgrade keeps of the active vocabulary: everything another
      krate declared, and the krate's own kinds its new manifest still names. *)
  Definition rv_vocab_keep (krate : string) (kinds : list string) (a : VocabDecl) : bool :=
    orb (rv_not_krate krate a) (existsb (fun k => String.eqb k (vd_kind a)) kinds).

  Definition rv_apply_vocab (st : VocabState) (e : VocabEvent) : VocabState :=
    match e with
    | VManifest krate ds =>
        if rv_vocab_installed st krate then
          mk_vocab_state
            (fold_left rv_vocab_put
               (filter (fun d => negb (rv_vocab_held st krate d))
                       (map (rv_vocab_decl_of krate) ds))
               (filter (rv_vocab_keep krate (map vd_kind (map (rv_vocab_decl_of krate) ds)))
                       (vs_active st)))
            (filter (rv_not_krate krate) (vs_pending st)
               ++ filter (rv_vocab_held st krate) (map (rv_vocab_decl_of krate) ds))
            (krate :: vs_installed st)
        else
          mk_vocab_state
            (fold_left rv_vocab_put (map (rv_vocab_decl_of krate) ds)
               (filter (rv_not_krate krate) (vs_active st)))
            (filter (rv_not_krate krate) (vs_pending st))
            (krate :: vs_installed st)
    | VGrant krate owner =>
        if String.eqb owner "" then st
        else
          mk_vocab_state
            (fold_left rv_vocab_put
               (filter (fun d => negb (rv_not_krate krate d)) (vs_pending st))
               (vs_active st))
            (filter (rv_not_krate krate) (vs_pending st))
            (vs_installed st)
    | VRemove krate =>
        mk_vocab_state
          (filter (rv_not_krate krate) (vs_active st))
          (filter (rv_not_krate krate) (vs_pending st))
          (filter (fun k => negb (String.eqb k krate)) (vs_installed st))
    end.

  Definition rv_vocabulary_of (log : list VocabEvent) : VocabState :=
    fold_left rv_apply_vocab log rv_vocab_empty.

  (** The (kind, class) vocabulary the two decisions read. *)
  Definition rv_vocab_classes (st : VocabState) : list (string * SenseClass) :=
    map (fun d => (vd_kind d, vd_class d)) (vs_active st).

  Definition rv_vocab_log_classes (log : list VocabEvent) : list (string * SenseClass) :=
    rv_vocab_classes (rv_vocabulary_of log).

  (** THE admission decision over the vocabulary LOG: the extraction target
      the string door, the NIF and the WASI kernel call. *)
  Definition rv_admit_sense_vlog (log : list VocabEvent)
    (registry : list SensorScope) (received_at window : nat)
    (seen : list (string * nat)) (env : SenseEnvelope) : AdmissionDecision :=
    rv_admit_sense (rv_vocab_log_classes log) registry received_at window seen env.

  (** The subscriber-side grant over the vocabulary LOG. *)
  Definition rv_sense_subscription_allowed_vlog (log : list VocabEvent)
    (kind : string) (allowed denied : list string) : bool :=
    rv_sense_subscription_allowed (rv_vocab_log_classes log) kind allowed denied.

  (* --- domination --- *)

  Definition rv_vocab_dominates (p d : VocabDecl) : Prop :=
    vd_krate p = vd_krate d /\ vd_kind p = vd_kind d /\ vd_class p = vd_class d
    /\ rv_emit_sub (vd_emit d) (vd_emit p) = true.

  (** What an event may introduce on its own authority: a FIRST install's
      own declaration, or a held part joined by a grant that names its
      owner. Nothing else. *)
  Definition rv_vocab_authorizes (st : VocabState) (e : VocabEvent) (d : VocabDecl) : Prop :=
    (exists krate ds, e = VManifest krate ds /\ rv_vocab_installed st krate = false
       /\ vd_krate d = krate /\ In (vd_kind d, vd_class d, vd_emit d) ds)
    \/ (exists krate owner, e = VGrant krate owner /\ owner <> ""
          /\ vd_krate d = krate /\ In d (vs_pending st)).

  Lemma rv_emit_sub_refl : forall a, rv_emit_sub a a = true.
  Proof.
    intros a. unfold rv_emit_sub. apply forallb_forall. intros t Ht.
    apply existsb_exists. exists t. split; [exact Ht | apply String.eqb_refl].
  Qed.

  Lemma rv_emit_sub_trans :
    forall a b c, rv_emit_sub a b = true -> rv_emit_sub b c = true -> rv_emit_sub a c = true.
  Proof.
    unfold rv_emit_sub. intros a b c Hab Hbc. apply forallb_forall. intros t Ht.
    rewrite forallb_forall in Hab. specialize (Hab t Ht).
    apply existsb_exists in Hab. destruct Hab as [u [Hu Heq]].
    apply String.eqb_eq in Heq. subst u.
    rewrite forallb_forall in Hbc. exact (Hbc t Hu).
  Qed.

  Lemma rv_vocab_dominates_refl : forall d, rv_vocab_dominates d d.
  Proof.
    intros d. unfold rv_vocab_dominates. repeat split; apply rv_emit_sub_refl.
  Qed.

  Lemma rv_vocab_dominates_trans :
    forall a b c, rv_vocab_dominates a b -> rv_vocab_dominates b c -> rv_vocab_dominates a c.
  Proof.
    unfold rv_vocab_dominates. intros a b c [H1 [H2 [H3 H4]]] [K1 [K2 [K3 K4]]].
    repeat split; try congruence. eapply rv_emit_sub_trans; eauto.
  Qed.

  Lemma rv_sense_class_eqb_true : forall a b, sense_class_eqb a b = true -> a = b.
  Proof. intros [|] [|] H; try reflexivity; discriminate H. Qed.

  Lemma rv_vocab_put_in :
    forall a x d, In d (rv_vocab_put a x) -> d = x \/ In d a.
  Proof.
    unfold rv_vocab_put. intros a x d H.
    destruct (rv_vocab_taken a (vd_krate x) (vd_kind x)); [right; exact H |].
    destruct H as [H | H]; [left; symmetry; exact H |].
    right. apply filter_In in H. destruct H as [H _]. exact H.
  Qed.

  Lemma rv_vocab_fold_put_in :
    forall xs a d, In d (fold_left rv_vocab_put xs a) -> In d xs \/ In d a.
  Proof.
    induction xs as [| x xs IH]; intros a d H; simpl in H.
    - right. exact H.
    - destruct (IH _ _ H) as [Hx | Ha].
      + left. right. exact Hx.
      + destruct (rv_vocab_put_in _ _ _ Ha) as [E | E].
        * left. left. symmetry. exact E.
        * right. exact E.
  Qed.

  Lemma rv_vocab_decl_of_in :
    forall krate ds d,
      In d (map (rv_vocab_decl_of krate) ds) ->
      vd_krate d = krate /\ In (vd_kind d, vd_class d, vd_emit d) ds.
  Proof.
    intros krate ds d H. apply in_map_iff in H. destruct H as [[[k c] em] [Hx Hin]].
    subst d. simpl. split; [reflexivity | exact Hin].
  Qed.

  (** ONE STEP: every declaration in force after an event is dominated by
      one in force before it, or the event authorized it. *)
  Theorem rv_vocab_step_dominated :
    forall st e d,
      In d (vs_active (rv_apply_vocab st e)) ->
      (exists p, In p (vs_active st) /\ rv_vocab_dominates p d)
      \/ rv_vocab_authorizes st e d.
  Proof.
    intros st e d Hin.
    destruct e as [krate ds | krate owner | krate].
    - (* an install or an upgrade *)
      revert Hin. unfold rv_apply_vocab.
      destruct (rv_vocab_installed st krate) eqn:Hinst; intro Hin; simpl in Hin.
      + (* upgrade *)
        apply rv_vocab_fold_put_in in Hin. destruct Hin as [Hp | Hk].
        * apply filter_In in Hp. destruct Hp as [Hd Hnh].
          destruct (rv_vocab_decl_of_in _ _ _ Hd) as [Hkr _].
          unfold rv_vocab_held in Hnh.
          destruct (rv_vocab_own_prior (vs_active st) krate (vd_kind d)) as [p |] eqn:Hpr;
            [| discriminate Hnh].
          simpl in Hnh. apply Bool.negb_true_iff in Hnh. apply Bool.orb_false_iff in Hnh.
          destruct Hnh as [Hc He].
          apply Bool.negb_false_iff in Hc. apply Bool.negb_false_iff in He.
          unfold rv_vocab_own_prior in Hpr. apply find_some in Hpr. destruct Hpr as [Hpin Hpk].
          apply Bool.andb_true_iff in Hpk. destruct Hpk as [Hpk Hpkr].
          apply String.eqb_eq in Hpk. apply String.eqb_eq in Hpkr.
          left. exists p. split; [exact Hpin |].
          unfold rv_vocab_dominates. repeat split.
          -- congruence.
          -- exact Hpk.
          -- apply rv_sense_class_eqb_true. exact Hc.
          -- exact He.
        * apply filter_In in Hk. destruct Hk as [Hk _].
          left. exists d. split; [exact Hk | apply rv_vocab_dominates_refl].
      + (* first install *)
        apply rv_vocab_fold_put_in in Hin. destruct Hin as [Hp | Hk].
        * right. left. exists krate, ds.
          destruct (rv_vocab_decl_of_in _ _ _ Hp) as [Hkr Hds].
          repeat split; [exact Hinst | exact Hkr | exact Hds].
        * apply filter_In in Hk. destruct Hk as [Hk _].
          left. exists d. split; [exact Hk | apply rv_vocab_dominates_refl].
    - (* a grant *)
      revert Hin. unfold rv_apply_vocab.
      destruct (String.eqb owner "") eqn:Ho; intro Hin.
      + left. exists d. split; [exact Hin | apply rv_vocab_dominates_refl].
      + simpl in Hin. apply rv_vocab_fold_put_in in Hin. destruct Hin as [Hp | Ha].
        * right. right. exists krate, owner.
          apply filter_In in Hp. destruct Hp as [Hp Hk].
          unfold rv_not_krate in Hk. rewrite Bool.negb_involutive in Hk.
          apply String.eqb_eq in Hk.
          repeat split; [| exact Hk | exact Hp].
          intro E. subst owner. discriminate Ho.
        * left. exists d. split; [exact Ha | apply rv_vocab_dominates_refl].
    - (* a removal *)
      simpl in Hin. apply filter_In in Hin. destruct Hin as [Hin _].
      left. exists d. split; [exact Hin | apply rv_vocab_dominates_refl].
  Qed.

  (* --- the folded vocabulary is a function of the kind --- *)

  Definition rv_vocab_unique (l : list VocabDecl) : Prop :=
    forall a b, In a l -> In b l -> vd_kind a = vd_kind b -> a = b.

  Definition rv_vocab_wf (st : VocabState) : Prop := rv_vocab_unique (vs_active st).

  Lemma rv_vocab_unique_filter :
    forall f l, rv_vocab_unique l -> rv_vocab_unique (filter f l).
  Proof.
    unfold rv_vocab_unique. intros f l H a b Ha Hb E.
    apply filter_In in Ha. apply filter_In in Hb. apply H; tauto.
  Qed.

  Lemma rv_vocab_unique_put :
    forall l x, rv_vocab_unique l -> rv_vocab_unique (rv_vocab_put l x).
  Proof.
    unfold rv_vocab_put. intros l x H.
    destruct (rv_vocab_taken l (vd_krate x) (vd_kind x)); [exact H |].
    intros a b Ha Hb E. destruct Ha as [Ha | Ha]; destruct Hb as [Hb | Hb].
    - congruence.
    - subst a. apply filter_In in Hb. destruct Hb as [_ Hb].
      rewrite <- E in Hb. rewrite String.eqb_refl in Hb. discriminate Hb.
    - subst b. apply filter_In in Ha. destruct Ha as [_ Ha].
      rewrite E in Ha. rewrite String.eqb_refl in Ha. discriminate Ha.
    - apply filter_In in Ha. apply filter_In in Hb. apply H; tauto.
  Qed.

  Lemma rv_vocab_unique_fold_put :
    forall xs l, rv_vocab_unique l -> rv_vocab_unique (fold_left rv_vocab_put xs l).
  Proof.
    induction xs as [| x xs IH]; intros l H; simpl; [exact H |].
    apply IH. apply rv_vocab_unique_put. exact H.
  Qed.

  Lemma rv_apply_vocab_wf :
    forall st e, rv_vocab_wf st -> rv_vocab_wf (rv_apply_vocab st e).
  Proof.
    unfold rv_vocab_wf. intros st e H. destruct e as [krate ds | krate owner | krate].
    - unfold rv_apply_vocab. destruct (rv_vocab_installed st krate); simpl;
        apply rv_vocab_unique_fold_put; apply rv_vocab_unique_filter; exact H.
    - unfold rv_apply_vocab. destruct (String.eqb owner ""); [exact H |].
      simpl. apply rv_vocab_unique_fold_put. exact H.
    - simpl. apply rv_vocab_unique_filter. exact H.
  Qed.

  Lemma rv_vocab_fold_wf :
    forall log st, rv_vocab_wf st -> rv_vocab_wf (fold_left rv_apply_vocab log st).
  Proof.
    induction log as [| e log IH]; intros st H; simpl; [exact H |].
    apply IH. apply rv_apply_vocab_wf. exact H.
  Qed.

  (** Every vocabulary a log folds to is a function of the kind. *)
  Theorem rv_vocabulary_of_wf : forall log, rv_vocab_wf (rv_vocabulary_of log).
  Proof.
    intros log. apply rv_vocab_fold_wf. unfold rv_vocab_wf, rv_vocab_unique.
    intros a b Ha. destruct Ha.
  Qed.

  Lemma rv_vocab_active_for_unique :
    forall l p, rv_vocab_unique l -> In p l -> rv_vocab_active_for l (vd_kind p) = Some p.
  Proof.
    intros l p H Hp. unfold rv_vocab_active_for.
    destruct (find (fun d => String.eqb (vd_kind d) (vd_kind p)) l) as [q |] eqn:Hf.
    - apply find_some in Hf. destruct Hf as [Hq Heq]. apply String.eqb_eq in Heq.
      f_equal. apply H; assumption.
    - exfalso. pose proof (find_none _ _ Hf p Hp) as Hn. cbn beta in Hn.
      rewrite String.eqb_refl in Hn. discriminate Hn.
  Qed.

  Lemma rv_vocab_find_classes :
    forall l kind,
      find (fun kc => String.eqb (fst kc) kind) (map (fun d => (vd_kind d, vd_class d)) l)
      = option_map (fun d => (vd_kind d, vd_class d)) (rv_vocab_active_for l kind).
  Proof.
    intros l kind. unfold rv_vocab_active_for.
    induction l as [| a l IH]; simpl; [reflexivity |].
    destruct (String.eqb (vd_kind a) kind); simpl; [reflexivity | exact IH].
  Qed.

  (** The class the decisions read from a folded vocabulary: a platform
      kind's own, else the active declaration's for an [app.] kind. *)
  Theorem rv_kind_class_vocab :
    forall st kind,
      rv_kind_class (rv_vocab_classes st) kind =
      match sense_class_of kind with
      | Some c => Some c
      | None =>
          if rv_app_kind kind
          then option_map vd_class (rv_vocab_active_for (vs_active st) kind)
          else None
      end.
  Proof.
    intros st kind. unfold rv_kind_class, rv_vocab_classes.
    destruct (sense_class_of kind); [reflexivity |].
    destruct (rv_app_kind kind); [| reflexivity].
    rewrite rv_vocab_find_classes.
    destruct (rv_vocab_active_for (vs_active st) kind); reflexivity.
  Qed.

  (* --- OBLIGATION (5), over any finite log --- *)

  (** Every declaration in force after [log ++ rest] is dominated by one in
      force after [log], or by one that an event of [rest] authorized (a
      first install's own declaration, or a held part a grant naming its
      owner joined), at the state that event met. *)
  Theorem rv_vocab_log_dominated :
    forall log rest d,
      In d (vs_active (rv_vocabulary_of (log ++ rest))) ->
      (exists p, In p (vs_active (rv_vocabulary_of log)) /\ rv_vocab_dominates p d)
      \/ (exists pre e post d', rest = pre ++ e :: post
            /\ rv_vocab_authorizes (rv_vocabulary_of (log ++ pre)) e d'
            /\ rv_vocab_dominates d' d).
  Proof.
    intros log rest. induction rest as [| e rest IH] using rev_ind; intros d Hin.
    - rewrite app_nil_r in Hin. left. exists d. split; [exact Hin | apply rv_vocab_dominates_refl].
    - rewrite app_assoc in Hin. unfold rv_vocabulary_of in Hin.
      rewrite fold_left_app in Hin. cbn [fold_left] in Hin.
      change (fold_left rv_apply_vocab (log ++ rest) rv_vocab_empty)
        with (rv_vocabulary_of (log ++ rest)) in Hin.
      destruct (rv_vocab_step_dominated _ _ _ Hin) as [[p [Hp Hdom]] | Hauth].
      + destruct (IH p Hp) as [[q [Hq Hqd]] | [pre [e' [post [d' [Hrest [Ha Hd']]]]]]].
        * left. exists q. split; [exact Hq | eapply rv_vocab_dominates_trans; eauto].
        * right. exists pre, e', (post ++ [e]), d'.
          split; [subst rest; rewrite <- app_assoc; reflexivity |].
          split; [exact Ha | eapply rv_vocab_dominates_trans; eauto].
      + right. exists rest, e, [], d.
        split; [reflexivity |]. split; [exact Hauth | apply rv_vocab_dominates_refl].
  Qed.

  (** THE CLASS HALF: a kind known under class [c] after [log ++ rest] was
      known under [c] after [log], or an event of [rest] authorized exactly
      that kind under exactly that class. *)
  Theorem rv_vocab_no_ungranted_widening :
    forall log rest kind c,
      rv_kind_class (rv_vocab_log_classes (log ++ rest)) kind = Some c ->
      rv_kind_class (rv_vocab_log_classes log) kind = Some c
      \/ (exists pre e post d, rest = pre ++ e :: post /\ vd_kind d = kind /\ vd_class d = c
            /\ rv_vocab_authorizes (rv_vocabulary_of (log ++ pre)) e d).
  Proof.
    intros log rest kind c H. unfold rv_vocab_log_classes in *.
    rewrite rv_kind_class_vocab in H. rewrite rv_kind_class_vocab.
    destruct (sense_class_of kind) as [c0 |] eqn:Hplat; [left; exact H |].
    destruct (rv_app_kind kind) eqn:Happ; [| discriminate H].
    destruct (rv_vocab_active_for (vs_active (rv_vocabulary_of (log ++ rest))) kind)
      as [d |] eqn:Hf; [| discriminate H].
    simpl in H. injection H as Hc.
    unfold rv_vocab_active_for in Hf. apply find_some in Hf. destruct Hf as [Hd Hk].
    apply String.eqb_eq in Hk.
    destruct (rv_vocab_log_dominated log rest d Hd)
      as [[p [Hp Hdom]] | [pre [e [post [d' [Hr [Hauth Hdom]]]]]]].
    - left. destruct Hdom as [_ [Hkind [Hclass _]]].
      rewrite <- Hk, <- Hkind.
      rewrite (rv_vocab_active_for_unique _ p (rv_vocabulary_of_wf log) Hp).
      simpl. congruence.
    - right. exists pre, e, post, d'. destruct Hdom as [_ [Hkind [Hclass _]]].
      split; [exact Hr |]. split; [congruence |]. split; [congruence | exact Hauth].
  Qed.

  Lemma rv_admit_sense_class_congr :
    forall d1 d2 registry received_at window seen env,
      rv_kind_class d1 (env_kind env) = rv_kind_class d2 (env_kind env) ->
      rv_admit_sense d1 registry received_at window seen env
        = rv_admit_sense d2 registry received_at window seen env.
  Proof. intros d1 d2 registry received_at window seen env H. unfold rv_admit_sense. rewrite H. reflexivity. Qed.

  (** OBLIGATION (5), THE ADMISSION: every sense admitted after any finite
      suffix [rest] of vocabulary changes and grants is admitted under the
      vocabulary in force before it, or its kind and class were introduced
      by an event of [rest] on its own authority: the first install of the
      krate that declares it, or the owner's recorded grant (an owner named)
      of a part an upgrade held. An upgrade is neither. *)
  Theorem rv_admit_sense_vlog_no_ungranted_widening :
    forall log rest registry received_at window seen env,
      rv_admit_sense_vlog (log ++ rest) registry received_at window seen env = Admit ->
      rv_admit_sense_vlog log registry received_at window seen env = Admit
      \/ (exists pre e post d, rest = pre ++ e :: post
            /\ vd_kind d = env_kind env /\ vd_class d = env_class env
            /\ rv_vocab_authorizes (rv_vocabulary_of (log ++ pre)) e d).
  Proof.
    intros log rest registry received_at window seen env H. unfold rv_admit_sense_vlog in *.
    destruct (rv_admit_sense_no_amplification _ _ _ _ _ _ H)
      as [s [_ [_ [_ [_ [_ [_ [Hclass _]]]]]]]].
    destruct (rv_vocab_no_ungranted_widening log rest (env_kind env) (env_class env) Hclass)
      as [Hl | Hr].
    - left. rewrite <- H. apply rv_admit_sense_class_congr. rewrite Hl, Hclass. reflexivity.
    - right. exact Hr.
  Qed.

  (** OBLIGATION (5), THE GRANT: a machine allowed to subscribe to a kind
      after [rest] was allowed to under the vocabulary in force before it
      (with the same grants), or the kind was introduced by an event of
      [rest] on its own authority, exactly as for admission. *)
  Theorem rv_sense_subscription_vlog_no_ungranted_widening :
    forall log rest kind allowed denied,
      rv_sense_subscription_allowed_vlog (log ++ rest) kind allowed denied = true ->
      rv_sense_subscription_allowed_vlog log kind allowed denied = true
      \/ (exists pre e post d, rest = pre ++ e :: post /\ vd_kind d = kind
            /\ rv_vocab_authorizes (rv_vocabulary_of (log ++ pre)) e d).
  Proof.
    intros log rest kind allowed denied H. unfold rv_sense_subscription_allowed_vlog in *.
    unfold rv_sense_subscription_allowed in H.
    destruct (rv_kind_class (rv_vocab_log_classes (log ++ rest)) kind) as [c |] eqn:Hc;
      [| discriminate H].
    destruct (rv_vocab_no_ungranted_widening log rest kind c Hc)
      as [Hl | [pre [e [post [d [Hr [Hk [_ Ha]]]]]]]].
    - left. unfold rv_sense_subscription_allowed. rewrite Hl. exact H.
    - right. exists pre, e, post, d. repeat split; assumption.
  Qed.

  (** An upgrade AUTHORIZES nothing: whatever it declares, every part in
      force after it is dominated by a declaration in force before it. *)
  Theorem rv_vocab_upgrade_authorizes_nothing :
    forall st krate ds d,
      rv_vocab_installed st krate = true ->
      In d (vs_active (rv_apply_vocab st (VManifest krate ds))) ->
      exists p, In p (vs_active st) /\ rv_vocab_dominates p d.
  Proof.
    intros st krate ds d Hinst Hin.
    destruct (rv_vocab_step_dominated _ _ _ Hin) as [H | [[k [ds' [E [Hf _]]]] | [k [o [E _]]]]].
    - exact H.
    - injection E as Ek Eds. subst k. rewrite Hinst in Hf. discriminate Hf.
    - discriminate E.
  Qed.

  Lemma rv_vocab_active_for_none :
    forall l kind,
      rv_vocab_active_for l kind = None <-> (forall d, In d l -> vd_kind d <> kind).
  Proof.
    intros l kind. unfold rv_vocab_active_for. split.
    - intros H d Hd E. pose proof (find_none _ _ H d Hd) as Hn. cbn beta in Hn.
      rewrite E, String.eqb_refl in Hn. discriminate Hn.
    - induction l as [| a l IH]; intros H; simpl; [reflexivity |].
      destruct (String.eqb (vd_kind a) kind) eqn:Ea.
      + exfalso. apply String.eqb_eq in Ea. exact (H a (or_introl eq_refl) Ea).
      + apply IH. intros d Hd. apply H. right. exact Hd.
  Qed.

  (** A kind an upgrade ADDS (no declaration of it was in force) is still
      not in force after the upgrade: it is held for the owner's grant. *)
  Theorem rv_vocab_upgrade_new_kind_held :
    forall st krate ds kind,
      rv_vocab_installed st krate = true ->
      rv_vocab_active_for (vs_active st) kind = None ->
      rv_vocab_active_for (vs_active (rv_apply_vocab st (VManifest krate ds))) kind = None.
  Proof.
    intros st krate ds kind Hinst Hnone.
    apply rv_vocab_active_for_none. intros d Hd E.
    destruct (rv_vocab_upgrade_authorizes_nothing _ _ _ _ Hinst Hd) as [p [Hp [_ [Hk _]]]].
    apply (proj1 (rv_vocab_active_for_none _ _) Hnone p Hp). congruence.
  Qed.

  (** A NAMESPACE PREFIX GRANT NEVER COVERS A WIDENING: after an upgrade
      adds a kind, no grant list at all, [sense.app] and [sense.app.<slug>]
      included, lets a machine subscribe to it, and no envelope of it is
      admitted, until the owner's grant. *)
  Theorem rv_vocab_prefix_grant_never_covers_widening :
    forall st krate ds kind allowed denied,
      rv_vocab_installed st krate = true ->
      sense_class_of kind = None ->
      rv_vocab_active_for (vs_active st) kind = None ->
      rv_sense_subscription_allowed
        (rv_vocab_classes (rv_apply_vocab st (VManifest krate ds))) kind allowed denied = false.
  Proof.
    intros st krate ds kind allowed denied Hinst Hplat Hnone.
    unfold rv_sense_subscription_allowed. rewrite rv_kind_class_vocab, Hplat.
    rewrite (rv_vocab_upgrade_new_kind_held _ _ _ _ Hinst Hnone).
    destruct (rv_app_kind kind); reflexivity.
  Qed.

  Theorem rv_vocab_widening_never_admitted_before_grant :
    forall st krate ds registry received_at window seen env,
      rv_vocab_installed st krate = true ->
      sense_class_of (env_kind env) = None ->
      rv_vocab_active_for (vs_active st) (env_kind env) = None ->
      rv_admit_sense (rv_vocab_classes (rv_apply_vocab st (VManifest krate ds)))
        registry received_at window seen env <> Admit.
  Proof.
    intros st krate ds registry received_at window seen env Hinst Hplat Hnone.
    apply rv_admit_sense_unknown_never_admitted.
    rewrite rv_kind_class_vocab, Hplat.
    rewrite (rv_vocab_upgrade_new_kind_held _ _ _ _ Hinst Hnone).
    destruct (rv_app_kind (env_kind env)); reflexivity.
  Qed.

  (** A grant that names nobody changes nothing. *)
  Theorem rv_vocab_grant_needs_owner :
    forall st krate, rv_apply_vocab st (VGrant krate "") = st.
  Proof. intros st krate. reflexivity. Qed.

  (** With only first installs and no upgrade, the log is exactly the
      vocabulary the host would have handed over before (one manifest per
      krate, every kind once): obligation 5 narrows nothing on install. *)
  Theorem rv_vocab_first_install_classes :
    forall krate ds,
      rv_vocab_log_classes [VManifest krate ds]
        = rv_vocab_classes (rv_apply_vocab rv_vocab_empty (VManifest krate ds)).
  Proof. intros. reflexivity. Qed.

  (* --- witnesses, by computation: no case is dead vocabulary --- *)

  Definition rv_witness_gauge_v1 : list VocabEvent :=
    [ VManifest "acme.gauge" [ ("app.gauge.level", Granted, [ "door" ]) ] ].

  Definition rv_witness_gauge_v2 : list VocabEvent :=
    rv_witness_gauge_v1
      ++ [ VManifest "acme.gauge"
             [ ("app.gauge.level", Granted, [ "door" ]); ("app.gauge.flow", Granted, [ "door" ]) ] ].

  Definition rv_witness_gauge_scope : SensorScope :=
    mk_sensor_scope "snsr_g" "cell_1" "org_1" [ "app.gauge.level"; "app.gauge.flow" ] false.

  Definition rv_witness_gauge_env (kind : string) (c : SenseClass) : SenseEnvelope :=
    mk_sense_envelope kind c "snsr_g" "cell_1" "org_1" 1 100 true.

  (** A first install admits its own kinds. *)
  Theorem rv_vlog_first_install_admitted :
    rv_admit_sense_vlog rv_witness_gauge_v1 [ rv_witness_gauge_scope ] 100 5 []
      (rv_witness_gauge_env "app.gauge.level" Granted) = Admit.
  Proof. reflexivity. Qed.

  (** The upgrade that adds a kind: the new kind is HELD (unknown_kind), the
      kind the krate already declared is still admitted. *)
  Theorem rv_vlog_widening_held_without_grant :
    rv_admit_sense_vlog rv_witness_gauge_v2 [ rv_witness_gauge_scope ] 100 5 []
      (rv_witness_gauge_env "app.gauge.flow" Granted) = Refuse UnknownKind
    /\ rv_admit_sense_vlog rv_witness_gauge_v2 [ rv_witness_gauge_scope ] 100 5 []
         (rv_witness_gauge_env "app.gauge.level" Granted) = Admit.
  Proof. split; reflexivity. Qed.

  (** The owner's recorded grant joins it. *)
  Theorem rv_vlog_widening_admitted_after_grant :
    rv_admit_sense_vlog (rv_witness_gauge_v2 ++ [ VGrant "acme.gauge" "owner@computer" ])
      [ rv_witness_gauge_scope ] 100 5 [] (rv_witness_gauge_env "app.gauge.flow" Granted)
      = Admit.
  Proof. reflexivity. Qed.

  (** A grant naming nobody, or naming another krate, joins nothing. *)
  Theorem rv_vlog_widening_not_granted_without_owner :
    rv_admit_sense_vlog (rv_witness_gauge_v2 ++ [ VGrant "acme.gauge" "" ])
      [ rv_witness_gauge_scope ] 100 5 [] (rv_witness_gauge_env "app.gauge.flow" Granted)
      = Refuse UnknownKind
    /\ rv_admit_sense_vlog (rv_witness_gauge_v2 ++ [ VGrant "rival.gauge" "owner@computer" ])
         [ rv_witness_gauge_scope ] 100 5 [] (rv_witness_gauge_env "app.gauge.flow" Granted)
         = Refuse UnknownKind.
  Proof. split; reflexivity. Qed.

  (** The namespace prefix grant [sense.app] does not reach the held kind,
      and reaches it once the owner has granted the widening. *)
  Theorem rv_vlog_prefix_grant_does_not_cover_widening :
    rv_sense_subscription_allowed_vlog rv_witness_gauge_v2 "app.gauge.flow" [ "sense.app" ] []
      = false
    /\ rv_sense_subscription_allowed_vlog rv_witness_gauge_v2 "app.gauge.flow"
         [ "sense.app.gauge" ] [] = false
    /\ rv_sense_subscription_allowed_vlog
         (rv_witness_gauge_v2 ++ [ VGrant "acme.gauge" "owner@computer" ])
         "app.gauge.flow" [ "sense.app" ] [] = true.
  Proof. repeat split; reflexivity. Qed.

  (** A more sensitive class is a widening too: ambient to granted stays
      ambient until granted. *)
  Theorem rv_vlog_class_widening_held :
    let log := [ VManifest "acme.gauge" [ ("app.gauge.level", Ambient, [ "bus" ]) ];
                 VManifest "acme.gauge" [ ("app.gauge.level", Granted, [ "bus" ]) ] ] in
    rv_admit_sense_vlog log [ rv_witness_gauge_scope ] 100 5 []
      (rv_witness_gauge_env "app.gauge.level" Ambient) = Admit
    /\ rv_admit_sense_vlog log [ rv_witness_gauge_scope ] 100 5 []
         (rv_witness_gauge_env "app.gauge.level" Granted) = Refuse ClassMismatch
    /\ rv_admit_sense_vlog (log ++ [ VGrant "acme.gauge" "owner@computer" ])
         [ rv_witness_gauge_scope ] 100 5 []
         (rv_witness_gauge_env "app.gauge.level" Granted) = Admit.
  Proof. repeat split; reflexivity. Qed.

  (** A transport gained is held; a transport dropped applies at once. *)
  Theorem rv_vlog_emit_widening_held :
    let log := [ VManifest "acme.gauge" [ ("app.gauge.level", Granted, [ "bus" ]) ];
                 VManifest "acme.gauge" [ ("app.gauge.level", Granted, [ "bus"; "door" ]) ] ] in
    map vd_emit (vs_active (rv_vocabulary_of log)) = [ [ "bus" ] ]
    /\ map vd_emit (vs_active (rv_vocabulary_of (log ++ [ VGrant "acme.gauge" "owner" ])))
         = [ [ "bus"; "door" ] ]
    /\ map vd_emit (vs_active (rv_vocabulary_of
          (log ++ [ VGrant "acme.gauge" "owner";
                    VManifest "acme.gauge" [ ("app.gauge.level", Granted, [ "door" ]) ] ])))
         = [ [ "door" ] ].
  Proof. repeat split; reflexivity. Qed.

  (** Removal refuses the kind again; a reinstall is a first install. *)
  Theorem rv_vlog_removal_and_reinstall :
    rv_admit_sense_vlog
      (rv_witness_gauge_v2 ++ [ VGrant "acme.gauge" "owner"; VRemove "acme.gauge" ])
      [ rv_witness_gauge_scope ] 100 5 [] (rv_witness_gauge_env "app.gauge.flow" Granted)
      = Refuse UnknownKind
    /\ rv_admit_sense_vlog
         (rv_witness_gauge_v2
            ++ [ VRemove "acme.gauge";
                 VManifest "acme.gauge" [ ("app.gauge.flow", Granted, [ "door" ]) ] ])
         [ rv_witness_gauge_scope ] 100 5 [] (rv_witness_gauge_env "app.gauge.flow" Granted)
         = Admit.
  Proof. split; reflexivity. Qed.

  (** An upgrade that is SUPERSEDED before the grant: the grant answers the
      manifest in force, so a kind a later upgrade dropped is never joined. *)
  Theorem rv_vlog_grant_answers_manifest_in_force :
    rv_admit_sense_vlog
      (rv_witness_gauge_v2
         ++ [ VManifest "acme.gauge" [ ("app.gauge.level", Granted, [ "door" ]) ];
              VGrant "acme.gauge" "owner" ])
      [ rv_witness_gauge_scope ] 100 5 [] (rv_witness_gauge_env "app.gauge.flow" Granted)
      = Refuse UnknownKind.
  Proof. reflexivity. Qed.

  (** Another krate cannot take a kind in force under its owner. *)
  Theorem rv_vlog_kind_never_taken_by_another_krate :
    rv_admit_sense_vlog
      (rv_witness_gauge_v1 ++ [ VManifest "rival.gauge" [ ("app.gauge.level", Ambient, [ "bus" ]) ] ])
      [ rv_witness_gauge_scope ] 100 5 [] (rv_witness_gauge_env "app.gauge.level" Granted)
      = Admit.
  Proof. reflexivity. Qed.

  (* ================================================================= *)
  (* COMPUTER FORK: the effect mode as an admission input               *)
  (* ================================================================= *)

  (** Founder ruling [computer-fork:12] (a), 2026-10-25, model first. The fork's
      kernel decides each directive over the PARENT's state as it is at that instant
      (trust, effective grants, radius, ceiling: arguments, never a copy taken at
      creation; [computer-fork:4] (a)), the fork's narrowing, its effect mode
      ([computer-fork:5] (a)), the sandbox endpoints the person named, and whether the
      record or a declared mock answers the step. ComputerFork.v proves what this
      decision guarantees. Nothing here is extracted yet: the runtime twin of the
      vocabulary is checked by the Kore parity exam against ForkVocab's extracted tag
      lists, and this decision reaches the NIF only with the runtime build step that
      computer-fork:12 gates. *)

  (** The fork's grant: the parent's effective grant NOW, intersected with the fork's
      narrowing, computed as a capability loan is (lender surface AND lent constraint). *)
  Definition rv_fork_grant (parent_tl : TrustLevel) (parent_declared narrowing : list string)
    (cap : string) : bool :=
    andb (rv_capability_allowed parent_tl cap parent_declared) (rv_cap_granted cap narrowing).

  (** The mode as a radius: sealed is the empty radius, sandboxed is the named sandbox
      endpoints, live adds no radius of its own (the narrowed grants and the parent's
      radius and ceiling decide). *)
  Definition rv_fork_mode_radius (mode : EffectMode) (sandbox : list string)
    : option (list string) :=
    match mode with
    | EMSealed => Some []
    | EMSandboxed => Some sandbox
    | EMLive => None
    end.

  (** The parent's own decision for the same directive at the same instant. *)
  Definition rv_parent_admits (tl : TrustLevel) (declared : list string)
    (radius ceiling : option (list string)) (tag : string) (res : option string) : bool :=
    match rv_tag_verdict tag with
    | TagRequires cap => rv_radius_allowed tl cap declared radius ceiling res
    | TagNoCapability => true
    | TagUnknown => false
    end.

  (** The live classes of a sealed fork ([computer-fork:13] (a)): the vocabulary list
      [ForkVocab.fork_sealed_live_tags], the model call and its streaming form. Every member
      is a model call: it requires the model capability and nothing else, so the list cannot
      carry a world effect without this theorem failing. *)
  Theorem rv_fork_sealed_live_tags_are_model_calls :
    forall tag, In tag fork_sealed_live_tags -> rv_tag_verdict tag = TagRequires "model".
  Proof.
    intros tag H. unfold fork_sealed_live_tags in H.
    destruct H as [<- | [<- | []]]; reflexivity.
  Qed.

  (** THE FORK ADMISSION. An unknown tag is refused (fail-closed, as the parent's
      kernel refuses it); a non-effect directive (observability, suspension, the sense
      admission request) is admitted, it reaches nothing; an effect directive outside
      the fork's grants is refused with a recorded deny, in every mode ([computer-fork:14]
      (a): refused is the fourth answer beside record, mock and withheld). Within the
      grants: a SEALED fork performs a live class ([computer-fork:13] (a), the model call:
      advice, not a world effect) under the parent's radius-aware gate, which for a
      directive with no resource argument is the grant alone; every other effect it
      answers from the record, else from a declared mock, else withholds (it never invents
      a success and never reaches the world); a sandboxed or live fork admits only what
      the parent's radius-aware gate admits AND what the mode's radius admits. *)
  Definition rv_fork_admit (mode : EffectMode)
    (parent_tl : TrustLevel) (parent_declared : list string)
    (parent_radius ceiling : option (list string))
    (narrowing sandbox : list string)
    (recorded mocked : bool) (tag : string) (res : option string) : ForkVerdict :=
    match rv_tag_verdict tag with
    | TagUnknown => FVRefused
    | TagNoCapability => FVAdmitted
    | TagRequires cap =>
        if negb (rv_fork_grant parent_tl parent_declared narrowing cap) then FVRefused
        else match mode with
             | EMSealed =>
                 if fork_sealed_live_tag tag then
                   (if rv_radius_allowed parent_tl cap parent_declared parent_radius ceiling res
                    then FVAdmitted else FVRefused)
                 else if recorded then FVServedFromRecord
                 else if mocked then FVServedFromMock else FVWithheld
             | EMSandboxed | EMLive =>
                 if andb (rv_radius_allowed parent_tl cap parent_declared
                            parent_radius ceiling res)
                         (match res with
                          | None => true
                          | Some r => rv_within_radius (rv_fork_mode_radius mode sandbox) r
                          end)
                 then FVAdmitted else FVRefused
             end
    end.

  (** The lineage event is not a directive the effect kernel knows: asked as one, it
      is refused like any unknown tag. A lineage row is a record event, never an effect. *)
  Theorem rv_fork_lineage_tag_unknown : rv_tag_verdict fork_lineage_tag = TagUnknown.
  Proof. reflexivity. Qed.

  (** The sealed radius admits no resource at all. *)
  Theorem rv_fork_sealed_radius_empty :
    forall sandbox r, rv_within_radius (rv_fork_mode_radius EMSealed sandbox) r = false.
  Proof. intros. reflexivity. Qed.

  (** ...and that ALONE would not seal a fork: a directive that carries no resource
      (a model call) passes the radius gate whatever the radius, because the radius
      applies only to a resource argument ([rv_radius_allowed_no_resource_is_plain_gate]).
      This is why the effect mode is its own input of [rv_fork_admit] rather than only
      a radius, and the witness for the candidate decision the L986 report names. *)
  Theorem rv_empty_radius_does_not_seal_resourceless :
    rv_radius_allowed Evaluated "model" [ "model" ] (Some []) None None = true.
  Proof. reflexivity. Qed.

  (* ----------------------------------------------------------------- *)
  (* The computer.fork capability family ([computer-fork:15] (a))        *)
  (* ----------------------------------------------------------------- *)

  (** The family and its three edges, one per effect mode. The edges are rows of [edges]
      above (the capability edge table's twin), entered with this vocabulary in one change. *)
  Definition rv_fork_family : string := "computer.fork".
  Definition rv_fork_edge_of_mode (m : EffectMode) : string :=
    String.append "computer.fork." (effect_mode_tag m).
  Definition rv_fork_edges : list string :=
    [ "computer.fork.sealed"; "computer.fork.sandboxed"; "computer.fork.live" ].
  Definition rv_fork_live_edge : string := "computer.fork.live".

  Theorem rv_fork_edges_are_the_modes :
    rv_fork_edges = map rv_fork_edge_of_mode all_effect_modes.
  Proof. reflexivity. Qed.

  Theorem rv_fork_edges_in_edge_table :
    forall e, In e rv_fork_edges -> In (rv_fork_family, e) edges.
  Proof.
    intros e H. unfold rv_fork_edges in H.
    destruct H as [<- | [<- | [<- | []]]]; vm_compute; tauto.
  Qed.

  (** Creating a fork in a mode needs that mode's edge, held by grant like any capability. *)
  Definition rv_fork_create_allowed (tl : TrustLevel) (declared : list string)
    (m : EffectMode) : bool :=
    rv_capability_allowed tl (rv_fork_edge_of_mode m) declared.

  (** Never implied: no capability the edge table names, other than the family itself and
      the live edge, reaches the live edge (and the same for each edge); and one edge never
      reaches another. *)
  Theorem rv_fork_live_edge_never_implied :
    forallb (fun e => implb (orb (subsumes (fst e) rv_fork_live_edge)
                                 (subsumes (snd e) rv_fork_live_edge))
                            (orb (String.eqb (fst e) rv_fork_family)
                                 (String.eqb (snd e) rv_fork_live_edge))) edges = true.
  Proof. vm_compute. reflexivity. Qed.

  Theorem rv_fork_edges_never_implied :
    forall x, In x rv_fork_edges ->
      forallb (fun e => implb (orb (subsumes (fst e) x) (subsumes (snd e) x))
                              (orb (String.eqb (fst e) rv_fork_family) (String.eqb (snd e) x)))
        edges = true.
  Proof.
    intros x H. unfold rv_fork_edges in H.
    destruct H as [<- | [<- | [<- | []]]]; vm_compute; reflexivity.
  Qed.

  Theorem rv_fork_edge_reaches_no_other_edge :
    forall a b, In a rv_fork_edges -> In b rv_fork_edges -> subsumes a b = true -> a = b.
  Proof.
    intros a b Ha Hb. unfold rv_fork_edges in Ha, Hb.
    destruct Ha as [<- | [<- | [<- | []]]]; destruct Hb as [<- | [<- | [<- | []]]];
      vm_compute; congruence.
  Qed.

  (** Prefix subsumption is transitive (the hypothesis TrustSpecParam's general results take),
      proved here for the concrete string relation. *)
  Lemma rv_prefix_app_iff :
    forall s t, String.prefix s t = true <-> exists u, t = String.append s u.
  Proof.
    induction s as [| a s IH]; intros t; split.
    - intros _. exists t. reflexivity.
    - intros _. destruct t; reflexivity.
    - destruct t as [| b t]; simpl; [discriminate |].
      destruct (Ascii.ascii_dec a b) as [<- | Hne]; [| discriminate].
      intros H. apply IH in H. destruct H as [u ->]. exists u. reflexivity.
    - intros [u Hu]. subst t. simpl.
      destruct (Ascii.ascii_dec a a) as [_ | Hne]; [| contradiction Hne; reflexivity].
      apply IH. exists u. reflexivity.
  Qed.

  Lemma rv_append_assoc :
    forall a b c, String.append (String.append a b) c = String.append a (String.append b c).
  Proof.
    induction a as [| x a IH]; intros b c; [reflexivity | simpl; rewrite IH; reflexivity].
  Qed.

  Lemma rv_subsumes_iff :
    forall p c, subsumes p c = true <->
      p = c \/ (exists u, c = String.append p (String.append "." u))
            \/ (exists u, c = String.append p (String.append "/" u)).
  Proof.
    intros p c. unfold subsumes. rewrite !Bool.orb_true_iff, String.eqb_eq,
      !rv_prefix_app_iff.
    setoid_rewrite rv_append_assoc. tauto.
  Qed.

  Theorem rv_subsumes_trans :
    forall a b c, subsumes a b = true -> subsumes b c = true -> subsumes a c = true.
  Proof.
    intros a b c Hab Hbc. apply rv_subsumes_iff in Hab. apply rv_subsumes_iff in Hbc.
    apply rv_subsumes_iff.
    destruct Hab as [<- | [[u ->] | [u ->]]]; [exact Hbc | |];
      destruct Hbc as [<- | [[v ->] | [v ->]]];
      first [ right; left; exists u; reflexivity
            | right; right; exists u; reflexivity
            | right; left; eexists; rewrite !rv_append_assoc; reflexivity
            | right; right; eexists; rewrite !rv_append_assoc; reflexivity ].
  Qed.

  (** Granting a capability to an agent: admitted only when the owner holds it, and never,
      for an unattended agent, when it reaches the live fork edge (the edge itself, the
      family, or anything above it). A refused grant is a recorded refusal in the runtime. *)
  Definition rv_agent_grant_admit (owner_declared : list string) (unattended : bool)
    (grant : string) : bool :=
    andb (rv_cap_granted grant owner_declared)
         (negb (andb unattended (subsumes grant rv_fork_live_edge))).

  (** An agent holds at most the fork edges its owner granted: every edge an agent holds
      through admitted grants, its owner holds. *)
  Theorem rv_agent_fork_edges_within_owner :
    forall owner agent unattended e,
      Forall (fun g => rv_agent_grant_admit owner unattended g = true) agent ->
      rv_cap_granted e agent = true -> rv_cap_granted e owner = true.
  Proof.
    intros owner agent unattended e Hall He.
    unfold rv_cap_granted, cap_granted in *. apply existsb_exists in He.
    destruct He as [g [Hg Hge]]. rewrite Forall_forall in Hall.
    specialize (Hall g Hg). unfold rv_agent_grant_admit, rv_cap_granted, cap_granted in Hall.
    apply andb_prop in Hall. destruct Hall as [Ho _]. apply existsb_exists in Ho.
    destruct Ho as [o [Hoin Hog]]. apply existsb_exists. exists o.
    split; [exact Hoin | exact (rv_subsumes_trans o g e Hog Hge)].
  Qed.

  (** THE RULE: a live fork edge is never granted to an unattended agent. Whatever its owner
      holds, an unattended agent whose every grant was admitted does not hold the live edge. *)
  Theorem rv_unattended_agent_never_holds_live_fork :
    forall owner agent,
      Forall (fun g => rv_agent_grant_admit owner true g = true) agent ->
      rv_cap_granted rv_fork_live_edge agent = false.
  Proof.
    intros owner agent Hall. unfold rv_cap_granted, cap_granted.
    apply Bool.not_true_iff_false. intros H. apply existsb_exists in H.
    destruct H as [g [Hg Hgl]]. rewrite Forall_forall in Hall. specialize (Hall g Hg).
    unfold rv_agent_grant_admit in Hall. rewrite Hgl in Hall.
    rewrite Bool.andb_false_r in Hall. discriminate Hall.
  Qed.

  (** The grant itself is refused, for the edge, the family and anything above them. *)
  Theorem rv_unattended_live_fork_grant_refused :
    forall owner g, subsumes g rv_fork_live_edge = true ->
      rv_agent_grant_admit owner true g = false.
  Proof.
    intros owner g H. unfold rv_agent_grant_admit. rewrite H.
    rewrite Bool.andb_false_r. reflexivity.
  Qed.

  (** Non-vacuity and the edges of the rule: an owner holding the family grants an attended
      agent the live edge and an unattended agent the sealed and sandboxed edges, and refuses
      the unattended agent the live edge and the whole family. Holding the sealed edge never
      lets a fork be created live. *)
  Theorem rv_fork_edge_grant_witness :
    rv_agent_grant_admit [ "computer.fork" ] false "computer.fork.live" = true
    /\ rv_agent_grant_admit [ "computer.fork" ] true "computer.fork.sealed" = true
    /\ rv_agent_grant_admit [ "computer.fork" ] true "computer.fork.sandboxed" = true
    /\ rv_agent_grant_admit [ "computer.fork" ] true "computer.fork.live" = false
    /\ rv_agent_grant_admit [ "computer.fork" ] true "computer.fork" = false
    /\ rv_agent_grant_admit [ "computer.fork.sealed" ] false "computer.fork.live" = false
    /\ rv_fork_create_allowed Evaluated [ "computer.fork.sealed" ] EMSealed = true
    /\ rv_fork_create_allowed Evaluated [ "computer.fork.sealed" ] EMLive = false.
  Proof. repeat split; reflexivity. Qed.

  (* ================================================================= *)
  (* AUTHORITY WITHDRAWAL: the decision on the string vocabulary        *)
  (* ================================================================= *)

  (** GAP-5202. The withdrawal decision [WithdrawalVocab.wd_decide], taken over the tags the
      runtime records. An input the vocabulary does not name is refused for standing: it never
      withdraws and never restores (fail-closed, as an unknown directive tag is refused). The
      runtime decides with the extracted TABLE of [wd_decide]
      ([WithdrawalVocab.withdrawal_decision_table]); this is the same function on the string
      side, and [rv_withdrawal_verdict_is_the_decision] is the round trip. *)

  Definition rv_parse_request_kind (t : string) : option WithdrawalVocab.WRequestKind :=
    find (fun k => String.eqb (WithdrawalVocab.request_kind_tag k) t)
      WithdrawalVocab.all_request_kinds.

  Definition rv_parse_standing (t : string) : option WithdrawalVocab.Standing :=
    find (fun s => String.eqb (WithdrawalVocab.standing_tag s) t) WithdrawalVocab.all_standings.

  Definition rv_parse_grant_state (t : string) : option WithdrawalVocab.GrantState :=
    find (fun g => String.eqb (WithdrawalVocab.grant_state_tag g) t)
      WithdrawalVocab.all_grant_states.

  Definition rv_withdrawal_verdict (kind standing state : string) : string :=
    match rv_parse_request_kind kind, rv_parse_standing standing, rv_parse_grant_state state with
    | Some k, Some s, Some g => WithdrawalVocab.verdict_tag (WithdrawalVocab.wd_decide k s g)
    | _, _, _ => WithdrawalVocab.verdict_tag WithdrawalVocab.WVRefusedNoStanding
    end.

  Theorem rv_withdrawal_verdict_is_the_decision :
    forall k s g,
      rv_withdrawal_verdict (WithdrawalVocab.request_kind_tag k) (WithdrawalVocab.standing_tag s)
        (WithdrawalVocab.grant_state_tag g)
      = WithdrawalVocab.verdict_tag (WithdrawalVocab.wd_decide k s g).
  Proof.
    intros k s g. destruct k; destruct s; destruct g as [| | w]; try destruct w; reflexivity.
  Qed.

  (** Fail-closed: an input outside the vocabulary never withdraws and never restores. *)
  Theorem rv_withdrawal_unknown_input_refused :
    forall kind standing state,
      (rv_parse_request_kind kind = None \/ rv_parse_standing standing = None
       \/ rv_parse_grant_state state = None) ->
      rv_withdrawal_verdict kind standing state = "refused_no_standing".
  Proof.
    intros kind standing state H. unfold rv_withdrawal_verdict.
    destruct H as [H | [H | H]]; rewrite H;
      [reflexivity | destruct (rv_parse_request_kind kind); reflexivity |
       destruct (rv_parse_request_kind kind); [destruct (rv_parse_standing standing) |];
       reflexivity].
  Qed.

  (** A withdrawal row is a decision, never an effect: asked as a directive, the effect kernel
      refuses it like any unknown tag. *)
  Theorem rv_withdrawal_record_tag_unknown :
    rv_tag_verdict WithdrawalVocab.withdrawal_record_tag = TagUnknown.
  Proof. reflexivity. Qed.

End RuntimeVocab.
