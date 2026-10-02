(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. *)

(** * TrustSpecParam: Parametric Capability Governance

    The capability-mediation mechanism, proved ONCE over an ABSTRACT
    capability type. The capability vocabulary is data (a parameter),
    so new capabilities -- whether added to the runtime (memory.read,
    memory.write, mcp, event.publish, exec.shell, call.spawn, ...) or
    defined by users (@org/cap/...) -- are covered with NO additional
    proof.

    This generalizes [TrustSpec.capability_allowed], which fixed the
    vocabulary as an 8-constructor [Inductive]. Here the vocabulary is
    a [Variable Cap]; only the trust-tier structure and set membership
    matter, and those are capability-agnostic.

    Instance obligations (cheap, supplied per vocabulary):
    - [cap_eqb] is a correct decidable equality.
    - the untrusted baseline is a subset of the tested baseline.

    Everything else is proved here, for all vocabularies at once. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Governance.
From Coq Require Import List.
Import ListNotations.

Section ParametricCapability.

  (** The capability vocabulary: ANY type with decidable equality. *)
  Variable Cap : Type.
  Variable cap_eqb : Cap -> Cap -> bool.
  Hypothesis cap_eqb_eq : forall c1 c2, cap_eqb c1 c2 = true <-> c1 = c2.

  (** Membership in a declared / baseline set. *)
  Fixpoint cap_member (c : Cap) (l : list Cap) : bool :=
    match l with
    | nil => false
    | cons x rest => if cap_eqb c x then true else cap_member c rest
    end.

  (** The trust baseline sets are data supplied by the instance. *)
  Variable untrusted_caps : list Cap.
  Variable tested_caps : list Cap.

  (** Instance obligation: the untrusted baseline is within the tested
      baseline (so trust is monotone across the fixed-set tiers). *)
  Hypothesis untrusted_subset_tested :
    forall c, cap_member c untrusted_caps = true ->
              cap_member c tested_caps = true.

  (** The mediation function. Its structure depends only on the trust
      tier and set membership -- NOT on which capabilities exist. *)
  Definition capability_allowed
    (tl : TrustLevel) (cap : Cap) (declared : list Cap) : bool :=
    match tl with
    | System    => true
    | Stdlib    => true
    | Reviewed  => cap_member cap declared
    | Evaluated => cap_member cap declared
    | Tested    => cap_member cap tested_caps
    | Untrusted => cap_member cap untrusted_caps
    end.

  (* ---------------------------------------------------------------- *)
  (* General theorems: proved ONCE, for ANY capability vocabulary.    *)
  (* ---------------------------------------------------------------- *)

  (** System and Stdlib allow every capability. *)
  Theorem system_allows_all :
    forall cap declared, capability_allowed System cap declared = true.
  Proof. intros; reflexivity. Qed.

  Theorem stdlib_allows_all :
    forall cap declared, capability_allowed Stdlib cap declared = true.
  Proof. intros; reflexivity. Qed.

  (** Soundness at the declared tier: a capability is allowed at
      Evaluated/Reviewed exactly when it is declared. *)
  Theorem evaluated_is_declared :
    forall cap declared,
      capability_allowed Evaluated cap declared = cap_member cap declared.
  Proof. intros; reflexivity. Qed.

  Theorem reviewed_is_declared :
    forall cap declared,
      capability_allowed Reviewed cap declared = cap_member cap declared.
  Proof. intros; reflexivity. Qed.

  (** Evaluated and Reviewed share policy. *)
  Theorem evaluated_reviewed_agree :
    forall cap declared,
      capability_allowed Evaluated cap declared
        = capability_allowed Reviewed cap declared.
  Proof. intros; reflexivity. Qed.

  (** THE extensibility theorem: ANY capability not in the untrusted
      baseline is denied at Untrusted -- regardless of what the
      capability is. New capabilities are covered with no new proof. *)
  Theorem untrusted_blocks_non_baseline :
    forall cap declared,
      cap_member cap untrusted_caps = false ->
      capability_allowed Untrusted cap declared = false.
  Proof. intros cap declared H. unfold capability_allowed. exact H. Qed.

  (** Likewise at the Tested tier. *)
  Theorem tested_blocks_non_baseline :
    forall cap declared,
      cap_member cap tested_caps = false ->
      capability_allowed Tested cap declared = false.
  Proof. intros cap declared H. unfold capability_allowed. exact H. Qed.

  (** Dually: a declared capability is allowed at Evaluated, for any cap. *)
  Theorem declared_allows_at_evaluated :
    forall cap declared,
      cap_member cap declared = true ->
      capability_allowed Evaluated cap declared = true.
  Proof. intros cap declared H. unfold capability_allowed. exact H. Qed.

  (** Monotonicity across the fixed-set tiers: anything allowed at
      Untrusted is allowed at Tested (uses the instance obligation). *)
  Theorem monotone_untrusted_tested :
    forall cap declared,
      capability_allowed Untrusted cap declared = true ->
      capability_allowed Tested cap declared = true.
  Proof.
    intros cap declared H. unfold capability_allowed in *.
    apply untrusted_subset_tested. exact H.
  Qed.

  (** Monotonicity to the top tiers is structural (always true). *)
  Theorem monotone_to_stdlib :
    forall tl cap declared,
      capability_allowed tl cap declared = true ->
      capability_allowed Stdlib cap declared = true.
  Proof. intros; reflexivity. Qed.

  Theorem monotone_to_system :
    forall tl cap declared,
      capability_allowed tl cap declared = true ->
      capability_allowed System cap declared = true.
  Proof. intros; reflexivity. Qed.

End ParametricCapability.

(* ================================================================== *)
(* Hierarchical capabilities: grant-subtree via a subsumption order.   *)
(*                                                                     *)
(* The flat model above checks exact membership. Here a capability is  *)
(* granted if SOME declared capability SUBSUMES it -- so declaring a    *)
(* parent (e.g. "network") grants the whole subtree ("network.http",   *)
(* "network.http.get"). The order is a parameter; only reflexivity and  *)
(* transitivity are required, so ANY hierarchy works with no new proof. *)
(* ================================================================== *)

Section ParametricCapabilityHierarchy.

  Variable Cap : Type.

  (** [subsumes p c = true] means p grants c (c is at or under p in the
      hierarchy). E.g. subsumes "network" "network.http" = true. *)
  Variable subsumes : Cap -> Cap -> bool.
  Hypothesis subsumes_refl : forall c, subsumes c c = true.
  Hypothesis subsumes_trans :
    forall a b c, subsumes a b = true -> subsumes b c = true -> subsumes a c = true.

  (** A capability is granted by a declared set if some declared element
      subsumes it. *)
  Definition cap_granted (cap : Cap) (declared : list Cap) : bool :=
    existsb (fun d => subsumes d cap) declared.

  Variable untrusted_caps : list Cap.
  Variable tested_caps : list Cap.
  Hypothesis untrusted_subset_tested :
    forall c, cap_granted c untrusted_caps = true ->
              cap_granted c tested_caps = true.

  Definition capability_allowed_h
    (tl : TrustLevel) (cap : Cap) (declared : list Cap) : bool :=
    match tl with
    | System    => true
    | Stdlib    => true
    | Reviewed  => cap_granted cap declared
    | Evaluated => cap_granted cap declared
    | Tested    => cap_granted cap tested_caps
    | Untrusted => cap_granted cap untrusted_caps
    end.

  (** A declared capability grants itself (reflexivity of the order). *)
  Theorem declared_grants_self :
    forall cap declared, In cap declared -> cap_granted cap declared = true.
  Proof.
    intros cap declared Hin. unfold cap_granted.
    apply existsb_exists. exists cap. split; [ exact Hin | apply subsumes_refl ].
  Qed.

  (** THE hierarchy theorem: declaring a parent grants any child it
      subsumes -- the whole subtree, for any vocabulary and any order. *)
  Theorem parent_grants_child :
    forall parent child declared,
      In parent declared ->
      subsumes parent child = true ->
      cap_granted child declared = true.
  Proof.
    intros parent child declared Hin Hsub. unfold cap_granted.
    apply existsb_exists. exists parent. split; [ exact Hin | exact Hsub ].
  Qed.

  (** Granting composes along a chain in the hierarchy. *)
  Theorem granted_through_chain :
    forall p mid cap declared,
      In p declared ->
      subsumes p mid = true ->
      subsumes mid cap = true ->
      cap_granted cap declared = true.
  Proof.
    intros p mid cap declared Hin Hpm Hmc. unfold cap_granted.
    apply existsb_exists. exists p. split;
      [ exact Hin | apply (subsumes_trans p mid cap Hpm Hmc) ].
  Qed.

  (** Soundness at the declared tier (hierarchy-aware). *)
  Theorem evaluated_is_granted :
    forall cap declared,
      capability_allowed_h Evaluated cap declared = cap_granted cap declared.
  Proof. intros; reflexivity. Qed.

  (** System / Stdlib still allow everything. *)
  Theorem system_allows_all_h :
    forall cap declared, capability_allowed_h System cap declared = true.
  Proof. intros; reflexivity. Qed.

  Theorem stdlib_allows_all_h :
    forall cap declared, capability_allowed_h Stdlib cap declared = true.
  Proof. intros; reflexivity. Qed.

  (** Extensibility preserved under hierarchy: a capability not granted
      by the untrusted baseline is denied at Untrusted -- any vocab, any
      order, no new proof for new capabilities. *)
  Theorem untrusted_blocks_ungranted :
    forall cap declared,
      cap_granted cap untrusted_caps = false ->
      capability_allowed_h Untrusted cap declared = false.
  Proof. intros cap declared H. unfold capability_allowed_h. exact H. Qed.

  (** Monotonicity across fixed-set tiers (uses the instance obligation). *)
  Theorem monotone_untrusted_tested_h :
    forall cap declared,
      capability_allowed_h Untrusted cap declared = true ->
      capability_allowed_h Tested cap declared = true.
  Proof.
    intros cap declared H. unfold capability_allowed_h in *.
    apply untrusted_subset_tested. exact H.
  Qed.

  (* ---- Directive mediation: directive -> required capability -> allowed ---- *)

  (** Directives are abstract too. Each maps to the capability it requires,
      or [None] for observability directives that need no capability. *)
  Variable Dir : Type.
  Variable required_cap : Dir -> option Cap.

  Definition directive_allowed
    (tl : TrustLevel) (d : Dir) (declared : list Cap) : bool :=
    match required_cap d with
    | None   => true
    | Some c => capability_allowed_h tl c declared
    end.

  (** Observability directives (no required capability) are always allowed. *)
  Theorem observability_always_allowed :
    forall tl d declared,
      required_cap d = None -> directive_allowed tl d declared = true.
  Proof.
    intros tl d declared H. unfold directive_allowed. rewrite H. reflexivity.
  Qed.

  (** Mediation (the one invariant, capability side): if a directive is
      allowed and it requires a capability, that capability is allowed.
      No effect is exercised without its capability being granted. *)
  Theorem directive_requires_its_capability :
    forall tl d declared c,
      required_cap d = Some c ->
      directive_allowed tl d declared = true ->
      capability_allowed_h tl c declared = true.
  Proof.
    intros tl d declared c Hc H. unfold directive_allowed in H.
    rewrite Hc in H. exact H.
  Qed.

  (** A directive whose required capability is not granted by the untrusted
      baseline is denied at Untrusted -- for any directive set, any
      capability set, any hierarchy. *)
  Theorem untrusted_denies_ungranted_directive :
    forall d declared c,
      required_cap d = Some c ->
      cap_granted c untrusted_caps = false ->
      directive_allowed Untrusted d declared = false.
  Proof.
    intros d declared c Hc Hng. unfold directive_allowed. rewrite Hc.
    apply untrusted_blocks_ungranted. exact Hng.
  Qed.

End ParametricCapabilityHierarchy.

(* ================================================================== *)
(* Deny carve-out: explicit denies override grants.                    *)
(*                                                                     *)
(* The runtime computes effective capabilities as (granted - denied):  *)
(* an explicit "not allowed to X" removes X even if otherwise granted.  *)
(* With the hierarchy, denying a parent denies the whole subtree.       *)
(* ================================================================== *)

Section ParametricCapabilityDeny.

  Variable Cap : Type.
  Variable subsumes : Cap -> Cap -> bool.

  (** A capability is denied if some denied element subsumes it
      (so "not allowed to network" denies "network.http" too). *)
  Definition cap_denied (cap : Cap) (denied : list Cap) : bool :=
    existsb (fun d => subsumes d cap) denied.

  (** Effective grant: granted by the allowed set AND not denied.
      Deny overrides grant. *)
  Definition cap_effective (cap : Cap) (allowed denied : list Cap) : bool :=
    andb (cap_granted Cap subsumes cap allowed) (negb (cap_denied cap denied)).

  (** Denying a parent denies the whole subtree. *)
  Theorem deny_parent_denies_child :
    forall parent child denied,
      In parent denied ->
      subsumes parent child = true ->
      cap_denied child denied = true.
  Proof.
    intros parent child denied Hin Hsub. unfold cap_denied.
    apply existsb_exists. exists parent. split; [ exact Hin | exact Hsub ].
  Qed.

  (** Deny overrides grant: a denied capability is never effective,
      no matter what is granted. *)
  Theorem deny_overrides_grant :
    forall cap allowed denied,
      cap_denied cap denied = true ->
      cap_effective cap allowed denied = false.
  Proof.
    intros cap allowed denied H. unfold cap_effective. rewrite H.
    destruct (cap_granted Cap subsumes cap allowed); reflexivity.
  Qed.

  (** And the dual: granted-and-not-denied is effective. *)
  Theorem effective_when_granted_not_denied :
    forall cap allowed denied,
      cap_granted Cap subsumes cap allowed = true ->
      cap_denied cap denied = false ->
      cap_effective cap allowed denied = true.
  Proof.
    intros cap allowed denied Hg Hd. unfold cap_effective.
    rewrite Hg, Hd. reflexivity.
  Qed.

End ParametricCapabilityDeny.

(* ================================================================== *)
(* Order well-formedness: a decidable, verified validity checker.      *)
(*                                                                     *)
(* The safety theorems require the subsumption order to be reflexive   *)
(* and transitive. Here is a decidable check over a finite carrier,    *)
(* proved sound: if it passes, the order properties hold on the        *)
(* carrier -- so any instance's hierarchy can be machine-validated.    *)
(* ================================================================== *)

Section OrderWellFormedness.

  Variable Cap : Type.
  Variable subsumes : Cap -> Cap -> bool.

  Definition order_reflexive_on (carrier : list Cap) : bool :=
    forallb (fun a => subsumes a a) carrier.

  Definition order_transitive_on (carrier : list Cap) : bool :=
    forallb (fun a =>
      forallb (fun b =>
        forallb (fun c =>
          implb (andb (subsumes a b) (subsumes b c)) (subsumes a c))
          carrier) carrier) carrier.

  Definition order_antisymmetric_on
    (eqb : Cap -> Cap -> bool) (carrier : list Cap) : bool :=
    forallb (fun a =>
      forallb (fun b =>
        implb (andb (subsumes a b) (subsumes b a)) (eqb a b))
        carrier) carrier.

  Definition valid_partial_order
    (eqb : Cap -> Cap -> bool) (carrier : list Cap) : bool :=
    andb (order_reflexive_on carrier)
      (andb (order_transitive_on carrier)
            (order_antisymmetric_on eqb carrier)).

  (** Soundness of the reflexivity check. *)
  Theorem reflexive_check_sound :
    forall carrier a,
      order_reflexive_on carrier = true ->
      In a carrier -> subsumes a a = true.
  Proof.
    intros carrier a H Hin. unfold order_reflexive_on in H.
    rewrite forallb_forall in H. apply H. exact Hin.
  Qed.

  (** Soundness of the transitivity check: if it passes, transitivity
      holds for elements of the carrier. *)
  Theorem transitive_check_sound :
    forall carrier a b c,
      order_transitive_on carrier = true ->
      In a carrier -> In b carrier -> In c carrier ->
      subsumes a b = true -> subsumes b c = true -> subsumes a c = true.
  Proof.
    intros carrier a b c H Ha Hb Hc Hab Hbc.
    unfold order_transitive_on in H.
    rewrite forallb_forall in H. specialize (H a Ha).
    rewrite forallb_forall in H. specialize (H b Hb).
    rewrite forallb_forall in H. specialize (H c Hc).
    rewrite Hab, Hbc in H. simpl in H. exact H.
  Qed.

End OrderWellFormedness.

(* ================================================================== *)
(* Demonstration: the fixed vocabulary is just one instance.          *)
(*                                                                     *)
(* A tiny concrete vocabulary instantiates the parametric model and    *)
(* recovers a concrete blocking theorem by computation -- showing the  *)
(* general results specialize for free.                                *)
(* ================================================================== *)

Module DemoInstance.

  (** A minimal vocabulary: an LLM capability and an HTTP capability. *)
  Inductive DemoCap := DCapLLM | DCapHTTP.

  Definition demo_eqb (c1 c2 : DemoCap) : bool :=
    match c1, c2 with
    | DCapLLM, DCapLLM => true
    | DCapHTTP, DCapHTTP => true
    | _, _ => false
    end.

  Lemma demo_eqb_eq : forall c1 c2, demo_eqb c1 c2 = true <-> c1 = c2.
  Proof.
    intros c1 c2; split.
    - destruct c1, c2; simpl; intro H; try reflexivity; discriminate.
    - intros ->; destruct c2; reflexivity.
  Qed.

  Definition demo_untrusted : list DemoCap := cons DCapLLM nil.
  Definition demo_tested    : list DemoCap := cons DCapLLM nil.

  Lemma demo_subset :
    forall c, cap_member DemoCap demo_eqb c demo_untrusted = true ->
              cap_member DemoCap demo_eqb c demo_tested = true.
  Proof. intros c H; exact H. Qed.

  (** Concrete result, recovered from the general theorem: an untrusted
      machine cannot perform HTTP -- because HTTP is not in the baseline.
      No bespoke proof; it follows from [untrusted_blocks_non_baseline]. *)
  Theorem demo_untrusted_blocks_http :
    forall declared,
      capability_allowed DemoCap demo_eqb demo_untrusted demo_tested
        Untrusted DCapHTTP declared = false.
  Proof.
    intros declared.
    apply (untrusted_blocks_non_baseline DemoCap demo_eqb demo_untrusted demo_tested).
    reflexivity.
  Qed.

End DemoInstance.

(* ================================================================== *)
(* Hierarchy demo: declaring a parent grants a child, from the general *)
(* theorem -- no bespoke proof.                                        *)
(* ================================================================== *)

Module HierDemo.

  Inductive HCap := HNet | HNetHttp | HFs.

  (** subsumes: HNet grants HNetHttp; everything grants itself. *)
  Definition h_sub (p c : HCap) : bool :=
    match p, c with
    | HNet, HNet => true
    | HNet, HNetHttp => true
    | HNetHttp, HNetHttp => true
    | HFs, HFs => true
    | _, _ => false
    end.

  Lemma h_sub_refl : forall c, h_sub c c = true.
  Proof. destruct c; reflexivity. Qed.

  (** Declaring "network" grants "network.http" -- recovered from the
      general [parent_grants_child], no hand proof of the specific case. *)
  Theorem net_grants_http :
    cap_granted HCap h_sub HNetHttp (cons HNet nil) = true.
  Proof.
    apply (parent_grants_child HCap h_sub HNet HNetHttp (cons HNet nil)).
    - apply in_eq.
    - reflexivity.
  Qed.

  (** And "network" does NOT grant the filesystem -- the carve-out holds. *)
  Theorem net_does_not_grant_fs :
    cap_granted HCap h_sub HFs (cons HNet nil) = false.
  Proof. reflexivity. Qed.

End HierDemo.
