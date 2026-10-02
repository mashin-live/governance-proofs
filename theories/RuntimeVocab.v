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
      ("session.browser.anonymous", "session.browser.anonymous.act") ].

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

  (** Directive tag -> the canonical capability it requires (None for
      observability directives, which need no capability). MUST match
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
       [kapsule-directive-universe:2], 2026-09-09, GAP-4305; executed with the Kore edit in
       the same commit -- CHANGE BOTH). Two groups, one promotion:

       - ssh_op is the fifth I/O primitive's own directive door. Its capability is the live
         table's "network" (the primary of the two surfaces the executor touches; the local
         key-file side is recorded in the live table's comment, not silently modelled).

       - the platform authority family: the irreducible authorities over the platform ITSELF
         rather than the outside world. A machine reading its own record (trajectory_read ->
         "governance.introspection"), a machine authoring machines (machine_author ->
         "governance.metaprogramming"), and the platform-operation trio (platform_op,
         host_diagnostics, crypto_op -> "governance.platform.koda").

       Unlike state_op / session_* above, these carry the EXACT live token rather than a
       coarser parent: the live table answers a CONSTANT for each (no operation-derived
       refinement exists), and for the "governance.platform.koda" trio the CHILD is
       deliberate (GAP-1189: a machine declaring the restored child token is not granted the
       parent, so requiring the parent would deny every legitimate holder). Mirrors
       MashinCore.Kore @directive_capabilities. *)
    else if String.eqb tag "ssh_op" then Some "network"
    else if String.eqb tag "trajectory_read" then Some "governance.introspection"
    else if String.eqb tag "machine_author" then Some "governance.metaprogramming"
    else if String.eqb tag "platform_op" then Some "governance.platform.koda"
    else if String.eqb tag "host_diagnostics" then Some "governance.platform.koda"
    else if String.eqb tag "crypto_op" then Some "governance.platform.koda"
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
    else None.

  (** Full directive gate: a directive is allowed iff it needs no capability,
      or the capability it needs is granted at the trust level. Mirrors
      [Kore.interp_directive]'s capability check (the hash is threaded in OCaml). *)
  Definition rv_directive_allowed
    (tl : TrustLevel) (tag : string) (declared : list string) : bool :=
    match rv_required_cap tag with
    | None => true
    | Some cap => rv_capability_allowed tl cap declared
    end.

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
      (founder ruling [kapsule-directive-universe:2], GAP-4305, executed 2026-09-13).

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

  (** Retention redaction — editing the behavioral record — needs its own dedicated authority,
      not the shared platform.koda (retention-redaction-store-access:1, B2). *)
  Theorem rv_record_redact_requires_retention :
    rv_required_cap "record_redact" = Some "governance.retention".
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

End RuntimeVocab.
