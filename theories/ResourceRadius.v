(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. *)

(** * ResourceRadius: Parametric Resource-Radius Governance (GAP-1214)

    A capability's RESOURCE RADIUS scopes WHERE the capability may act
    (hosts, paths): a granted [network.http] with radius
    ["api.example.com"] reaches that host and nothing else. This module
    makes the radius part of the proved allow-decision: a directive
    carrying a resource argument [r] for capability [c] is allowed iff
    [c] is granted at the trust level (the existing
    [capability_allowed_h]) AND [r] is within the capability's radius.

    Proved ONCE over an ABSTRACT resource type, exactly as
    [TrustSpecParam] proves the capability mechanism over an abstract
    capability type. The resource vocabulary and its covering relation
    are data (parameters), so hosts, paths, and any future resource
    kinds are covered with NO additional proof.

    The two ruled shapes (specs/decisions.yaml
    capability-resource-dimension:1), both MONOTONE -- the deny
    carve-out's "restricting can only remove grants, never add"
    precedent, generalized:

    - Ceiling intersection (Q4): the effective radius is
      declared INTERSECT tenant ceiling. Theorem
      [effective_subset_declared]: effective is a subset of declared --
      a tenant can only ever be MORE restricted than it asked for.
      Declaration is no longer consent on cloud.

    - Includes narrowing (Q7): under [includes] composition a
      contributing base's radius may only NARROW (intersection), never
      widen. Theorem [composed_subset_each]: the composed radius is a
      subset of EACH contributing radius.

    Instance obligations (cheap, supplied per vocabulary):
    - [covers] is reflexive (a listed resource covers itself) and
      transitive (covering chains compose). Only the theorems that
      need them mention them.

    Everything else is proved here, for all resource vocabularies at
    once. Concrete instantiation on the string vocabulary lives in
    [RuntimeVocab] ([rv_radius_allowed] and friends), the extraction
    target the OCaml/NIF kernel and the Kore Elixir fallback mirror. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Governance.
From MashinGov Require Import TrustSpecParam.
From Coq Require Import Bool List.
Import ListNotations.

(* ================================================================== *)
(* The radius model: membership via a covering relation.               *)
(* ================================================================== *)

Section ParametricRadius.

  (** The resource vocabulary: ANY type. [covers p r = true] means the
      radius entry [p] reaches [r] (e.g. a path prefix covering a file
      under it). Mirrors [subsumes] in the capability hierarchy. *)
  Variable Res : Type.
  Variable covers : Res -> Res -> bool.
  Hypothesis covers_refl : forall r, covers r r = true.
  Hypothesis covers_trans :
    forall a b c, covers a b = true -> covers b c = true -> covers a c = true.

  (** A radius is a list of resource patterns; [r] is within it if some
      entry covers it. The same [existsb] shape as [cap_granted]. *)
  Definition radius_allows (radius : list Res) (r : Res) : bool :=
    existsb (fun p => covers p r) radius.

  (** An OPTIONAL radius: [None] = no radius declared (unconstrained --
      the pre-GAP-1214 world, and the cell-posture default). Whether an
      absent radius is legal at all is the validator's posture rule
      (Q3), outside the kernel: the kernel decides the radius that IS
      in force. *)
  Definition within_radius (radius : option (list Res)) (r : Res) : bool :=
    match radius with
    | None => true
    | Some rs => radius_allows rs r
    end.

  (** A resource listed in the radius is within it (reflexivity). *)
  Theorem listed_resource_allowed :
    forall r radius, In r radius -> radius_allows radius r = true.
  Proof.
    intros r radius Hin. unfold radius_allows.
    apply existsb_exists. exists r. split; [ exact Hin | apply covers_refl ].
  Qed.

  (** A radius entry reaches everything it covers -- the whole subtree,
      for any vocabulary and any covering relation. *)
  Theorem entry_covers_resource :
    forall p r radius,
      In p radius -> covers p r = true -> radius_allows radius r = true.
  Proof.
    intros p r radius Hin Hcov. unfold radius_allows.
    apply existsb_exists. exists p. split; [ exact Hin | exact Hcov ].
  Qed.

  (** Coverage composes along a chain (transitivity). *)
  Theorem covered_through_chain :
    forall p mid r radius,
      In p radius ->
      covers p mid = true ->
      covers mid r = true ->
      radius_allows radius r = true.
  Proof.
    intros p mid r radius Hin Hpm Hmr. unfold radius_allows.
    apply existsb_exists. exists p. split;
      [ exact Hin | apply (covers_trans p mid r Hpm Hmr) ].
  Qed.

  (** No radius = unconstrained (by definition, pinned as a theorem). *)
  Theorem no_radius_unconstrained :
    forall r, within_radius None r = true.
  Proof. intros; reflexivity. Qed.

  (* ---------------------------------------------------------------- *)
  (* Ceiling intersection (founder Q4): effective = declared ∩ ceiling *)
  (* ---------------------------------------------------------------- *)

  (** The effective radius on cloud: a resource is effectively reachable
      iff it is within the DECLARED radius AND within the TENANT
      CEILING. Intersection as a decision procedure. *)
  Definition effective_radius_allows
    (declared ceiling : option (list Res)) (r : Res) : bool :=
    andb (within_radius declared r) (within_radius ceiling r).

  (** THE GAP-1214 theorem: the effective radius is a subset of the
      declared radius. A tenant can only ever be MORE restricted than
      it asked for -- the ceiling never GRANTS a resource the machine
      did not declare. Declaration is no longer consent on cloud. *)
  Theorem effective_subset_declared :
    forall declared ceiling r,
      effective_radius_allows declared ceiling r = true ->
      within_radius declared r = true.
  Proof.
    intros declared ceiling r H.
    unfold effective_radius_allows in H.
    apply andb_prop in H. destruct H as [Hd _]. exact Hd.
  Qed.

  (** Dually: the ceiling is HARD. Nothing outside it is effective,
      no matter what the machine declared. *)
  Theorem effective_subset_ceiling :
    forall declared ceiling r,
      effective_radius_allows declared ceiling r = true ->
      within_radius ceiling r = true.
  Proof.
    intros declared ceiling r H.
    unfold effective_radius_allows in H.
    apply andb_prop in H. destruct H as [_ Hc]. exact Hc.
  Qed.

  (** Monotonicity, stated as the deny carve-out states it: applying a
      ceiling can only REMOVE reach, never add it. *)
  Theorem ceiling_only_restricts :
    forall declared ceiling r,
      within_radius declared r = false ->
      effective_radius_allows declared ceiling r = false.
  Proof.
    intros declared ceiling r H.
    unfold effective_radius_allows. rewrite H. reflexivity.
  Qed.

  (** A resource outside the ceiling is denied even when declared. *)
  Theorem out_of_ceiling_denied :
    forall declared ceiling r,
      within_radius ceiling r = false ->
      effective_radius_allows declared ceiling r = false.
  Proof.
    intros declared ceiling r H.
    unfold effective_radius_allows. rewrite H. apply andb_false_r.
  Qed.

  (** With no ceiling (cell posture), effective = declared exactly. *)
  Theorem no_ceiling_is_declared :
    forall declared r,
      effective_radius_allows declared None r = within_radius declared r.
  Proof.
    intros. unfold effective_radius_allows. simpl. apply andb_true_r.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* Includes narrowing (founder Q7): composition = intersection        *)
  (* ---------------------------------------------------------------- *)

  (** Under [includes] composition, the composed radius is the
      INTERSECTION of every contributing radius: a resource is within
      the composition iff it is within EACH contributor. *)
  Definition composed_radius_allows
    (contribs : list (option (list Res))) (r : Res) : bool :=
    forallb (fun radius => within_radius radius r) contribs.

  (** THE narrowing theorem: the composed radius is a subset of each
      contributing radius. An included base's radius can only NARROW
      the composition, never widen it -- an include can never grant a
      resource some contributor excluded. *)
  Theorem composed_subset_each :
    forall contribs radius r,
      In radius contribs ->
      composed_radius_allows contribs r = true ->
      within_radius radius r = true.
  Proof.
    intros contribs radius r Hin H.
    unfold composed_radius_allows in H.
    rewrite forallb_forall in H. apply H. exact Hin.
  Qed.

  (** Monotonicity of composition: adding a contributor only narrows. *)
  Theorem include_only_narrows :
    forall extra contribs r,
      composed_radius_allows (extra :: contribs) r = true ->
      composed_radius_allows contribs r = true.
  Proof.
    intros extra contribs r H. simpl in H.
    apply andb_prop in H. destruct H as [_ Hrest]. exact Hrest.
  Qed.

  (** The empty composition is unconstrained (identity of the
      intersection), matching [no_radius_unconstrained]. *)
  Theorem composed_nil_unconstrained :
    forall r, composed_radius_allows [] r = true.
  Proof. intros; reflexivity. Qed.

End ParametricRadius.

(* ================================================================== *)
(* The radius-aware allow-decision: trust-tiered capability gate AND    *)
(* radius membership. Radius is a RESTRICTION on the proved gate --     *)
(* the same monotone shape as the deny carve-out.                       *)
(* ================================================================== *)

Section ParametricRadiusGate.

  Variable Res : Type.
  Variable covers : Res -> Res -> bool.

  (** The capability side, exactly as [TrustSpecParam] parameterizes it. *)
  Variable Cap : Type.
  Variable subsumes : Cap -> Cap -> bool.
  Variable untrusted_caps : list Cap.
  Variable tested_caps : list Cap.

  (** The radius-aware gate: the existing trust-tiered hierarchy-aware
      capability decision AND, when the directive carries a resource
      argument, radius membership. [res = None] models directives with
      no resource argument (the radius does not apply). *)
  Definition capability_allowed_r
    (tl : TrustLevel) (cap : Cap) (declared : list Cap)
    (radius : option (list Res)) (res : option Res) : bool :=
    andb (capability_allowed_h Cap subsumes untrusted_caps tested_caps
            tl cap declared)
         (match res with
          | None => true
          | Some r => within_radius Res covers radius r
          end).

  (** The full cloud decision: capability gate AND the EFFECTIVE radius
      (declared INTERSECT tenant ceiling). *)
  Definition capability_allowed_rc
    (tl : TrustLevel) (cap : Cap) (declared : list Cap)
    (declared_radius ceiling : option (list Res)) (res : option Res) : bool :=
    andb (capability_allowed_h Cap subsumes untrusted_caps tested_caps
            tl cap declared)
         (match res with
          | None => true
          | Some r => effective_radius_allows Res covers
                        declared_radius ceiling r
          end).

  (** THE monotone-restriction theorem: the radius only RESTRICTS the
      proved capability decision, it never grants. Anything allowed
      with a radius was allowed by the plain capability gate -- so
      attaching a radius can never widen governance, for any resource
      vocabulary and any covering relation. *)
  Theorem radius_only_restricts :
    forall tl cap declared radius res,
      capability_allowed_r tl cap declared radius res = true ->
      capability_allowed_h Cap subsumes untrusted_caps tested_caps
        tl cap declared = true.
  Proof.
    intros tl cap declared radius res H.
    unfold capability_allowed_r in H.
    apply andb_prop in H. destruct H as [Hcap _]. exact Hcap.
  Qed.

  (** A resource outside the radius is denied even when the capability
      is granted -- the radius side of fail-closed. *)
  Theorem out_of_radius_denied :
    forall tl cap declared radius r,
      within_radius Res covers radius r = false ->
      capability_allowed_r tl cap declared radius (Some r) = false.
  Proof.
    intros tl cap declared radius r H.
    unfold capability_allowed_r. rewrite H. apply andb_false_r.
  Qed.

  (** Granted capability + in-radius resource = allowed (the dual). *)
  Theorem in_radius_preserves_grant :
    forall tl cap declared radius r,
      capability_allowed_h Cap subsumes untrusted_caps tested_caps
        tl cap declared = true ->
      within_radius Res covers radius r = true ->
      capability_allowed_r tl cap declared radius (Some r) = true.
  Proof.
    intros tl cap declared radius r Hcap Hr.
    unfold capability_allowed_r. rewrite Hcap, Hr. reflexivity.
  Qed.

  (** A directive with no resource argument reduces to the plain
      capability gate -- the radius extension is CONSERVATIVE over the
      existing proved decision. *)
  Theorem no_resource_is_plain_gate :
    forall tl cap declared radius,
      capability_allowed_r tl cap declared radius None
        = capability_allowed_h Cap subsumes untrusted_caps tested_caps
            tl cap declared.
  Proof.
    intros. unfold capability_allowed_r. apply andb_true_r.
  Qed.

  (** The ceiling decision refines the declared decision: anything the
      full cloud gate (declared ∩ ceiling) allows, the declared-radius
      gate allows. [effective_subset_declared] lifted to the whole
      allow-decision -- the tenant ceiling only ever tightens it. *)
  Theorem ceiling_gate_refines_declared_gate :
    forall tl cap declared declared_radius ceiling res,
      capability_allowed_rc tl cap declared declared_radius ceiling res
        = true ->
      capability_allowed_r tl cap declared declared_radius res = true.
  Proof.
    intros tl cap declared declared_radius ceiling res H.
    unfold capability_allowed_rc in H. unfold capability_allowed_r.
    destruct res as [r|].
    - apply andb_prop in H. destruct H as [Hcap Heff].
      unfold effective_radius_allows in Heff.
      apply andb_prop in Heff. destruct Heff as [Hd _].
      rewrite Hcap, Hd. reflexivity.
    - exact H.
  Qed.

  (** And the ceiling gate is itself a restriction of the plain
      capability gate (composing the two monotone steps). *)
  Theorem ceiling_gate_only_restricts :
    forall tl cap declared declared_radius ceiling res,
      capability_allowed_rc tl cap declared declared_radius ceiling res
        = true ->
      capability_allowed_h Cap subsumes untrusted_caps tested_caps
        tl cap declared = true.
  Proof.
    intros tl cap declared declared_radius ceiling res H.
    apply (radius_only_restricts tl cap declared declared_radius res).
    apply ceiling_gate_refines_declared_gate with (ceiling := ceiling).
    exact H.
  Qed.

End ParametricRadiusGate.
