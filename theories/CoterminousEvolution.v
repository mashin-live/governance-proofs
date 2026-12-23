(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * CoterminousEvolution: Authority Bounds Across Machine Evolution

    Formalizes the coterminous evolution (CEV) claim: an evolved machine,
    admitted through the governance gate, cannot exercise capabilities
    beyond its parent's authority, absent explicit approved escalation.

    The implementation uses two complementary mechanisms:

    (A) Static gate: FormInspector.check_capabilities verifies the
        evolved machine's declared capabilities are a subset of the
        parent's at admission time (DynamicMachine.inspect_with_ceiling
        enforces this via MapSet.subset?).

    (B) Dynamic ceiling: check_trust_ceiling at runtime checks each
        directive's required capability against declared_caps via
        Kore.capability_allowed? (the proved kernel function from
        TrustSpec / TrustSpecParam).

    Together: (A) bounds the declared set at admission, (B) enforces the
    declared set at each directive. The composition ensures no directive
    exercised by an evolved machine requires a capability outside its
    parent's authority.

    Key results:
    1. evolution_cannot_escalate: admitted form's runtime capabilities
       are within the parent's grant (core CEV theorem)
    2. gate_implies_authority_bound: admission implies declared-authority
       subset (mechanism A corollary)
    3. gate_admits_trans: gate transitivity from subset transitivity
    4. evolution_chain_monotone: authority is monotone non-increasing along
       unapproved evolution chains ("the tower can only narrow")

    Relation to GovernedMetaprogramming.v: that module proves the evolution
    PROCESS is governed (Theorem 7: gov_safe for any form ops + materialize).
    This module proves the evolution AUTHORITY is bounded. Together they
    give the full CEV claim: governed AND bounded.

    Dependencies: Prelude (common imports), Governance (TrustLevel) *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Governance.

(* ================================================================= *)
(* Capability Membership and Subset                                    *)
(* ================================================================= *)

Section CoterminousEvolution.

  (** Abstract capability type with decidable equality.
      Matches TrustSpecParam's parametric capability vocabulary:
      ANY type with decidable equality works, so new capabilities
      (added to the runtime or defined by users) are covered with
      NO additional proof. *)

  Variable Cap : Type.
  Variable cap_eqb : Cap -> Cap -> bool.
  Hypothesis cap_eqb_correct :
    forall c1 c2, cap_eqb c1 c2 = true <-> c1 = c2.

  (** Capability membership in a list. Same definition as
      TrustSpecParam.cap_member; redefined locally to keep this
      module self-contained (no dependency on TrustSpecParam's
      section variables). *)

  Fixpoint cap_member (c : Cap) (l : list Cap) : bool :=
    match l with
    | nil => false
    | x :: rest => if cap_eqb c x then true else cap_member c rest
    end.

  (** cap_member reflects Coq's [In] predicate under cap_eqb_correct. *)

  Lemma cap_member_reflects_In :
    forall c l, cap_member c l = true -> In c l.
  Proof.
    induction l as [| x xs IH]; simpl.
    - discriminate.
    - destruct (cap_eqb c x) eqn:E.
      + intros _. left. symmetry. apply cap_eqb_correct. exact E.
      + intros H. right. apply IH. exact H.
  Qed.

  Lemma In_implies_cap_member :
    forall c l, In c l -> cap_member c l = true.
  Proof.
    induction l as [| x xs IH]; simpl.
    - intros [].
    - intros [Heq | Hin].
      + subst. rewrite (proj2 (cap_eqb_correct c c) eq_refl). reflexivity.
      + destruct (cap_eqb c x); [ reflexivity | apply IH; exact Hin ].
  Qed.

  (* ================================================================= *)
  (* Capability List Subset                                              *)
  (* ================================================================= *)

  (** A capability list is a subset of another if every member of the
      first is a member of the second. Models the MapSet.subset? check
      in DynamicMachine.inspect_with_ceiling. *)

  Definition cap_list_subset (child parent : list Cap) : bool :=
    forallb (fun c => cap_member c parent) child.

  (** Specification: cap_list_subset reflects membership transfer. *)

  Lemma cap_list_subset_spec :
    forall child parent,
      cap_list_subset child parent = true <->
      (forall c, cap_member c child = true -> cap_member c parent = true).
  Proof.
    intros child parent. unfold cap_list_subset. split.
    - intros Hsub c Hc.
      rewrite forallb_forall in Hsub.
      apply Hsub. apply cap_member_reflects_In. exact Hc.
    - intros Hall. rewrite forallb_forall.
      intros c Hin. apply Hall. apply In_implies_cap_member. exact Hin.
  Qed.

  Lemma cap_list_subset_refl :
    forall l, cap_list_subset l l = true.
  Proof.
    intros l. apply cap_list_subset_spec. intros; assumption.
  Qed.

  Lemma cap_list_subset_trans :
    forall a b c,
      cap_list_subset a b = true ->
      cap_list_subset b c = true ->
      cap_list_subset a c = true.
  Proof.
    intros a b c Hab Hbc.
    apply cap_list_subset_spec. intros cap Hca.
    apply (proj1 (cap_list_subset_spec b c) Hbc).
    apply (proj1 (cap_list_subset_spec a b) Hab).
    exact Hca.
  Qed.

  (* ================================================================= *)
  (* Authority and the Admission Gate                                    *)
  (* ================================================================= *)

  (** Form: the type of machine forms (structured data representing
      a machine's definition before materialization). *)

  Variable Form : Type.

  (** authority: extracts the declared capability set from a form.
      Models Form.capabilities(form) in Elixir, which FormInspector
      uses for the capability check. *)

  Variable authority : Form -> list Cap.

  (** The admission gate: an evolved form is admitted only if its
      declared capabilities are a subset of the parent's.

      Models two Elixir enforcement points:
      - FormInspector.check_capabilities (form_inspector.ex:115-125):
        compares required caps against caller_capabilities
      - DynamicMachine.inspect_with_ceiling (dynamic_machine.ex:128-155):
        MapSet.subset?(child_caps, parent_caps) *)

  Definition gate_admits (parent evolved : Form) : bool :=
    cap_list_subset (authority evolved) (authority parent).

  (* ================================================================= *)
  (* Capability Mediation (trust-level-based)                            *)
  (* ================================================================= *)

  (** Trust-level baselines. Same structure as TrustSpecParam: the
      Untrusted and Tested levels use fixed baseline capability sets,
      while Evaluated/Reviewed check the machine's declared set. *)

  Variable untrusted_baseline : list Cap.
  Variable tested_baseline : list Cap.

  (** The runtime capability check. Same definition as
      TrustSpecParam.capability_allowed, which models Kore's
      capability_allowed? function (the Rocq-extracted, proved kernel
      function called by check_trust_ceiling in the interpreter,
      interpreter.ex:1100-1105). *)

  Definition cap_allowed
    (tl : TrustLevel) (cap : Cap) (declared : list Cap) : bool :=
    match tl with
    | System    => true
    | Stdlib    => true
    | Reviewed  => cap_member cap declared
    | Evaluated => cap_member cap declared
    | Tested    => cap_member cap tested_baseline
    | Untrusted => cap_member cap untrusted_baseline
    end.

  (* ================================================================= *)
  (* Core Theorem: Evolution Cannot Escalate                            *)
  (* ================================================================= *)

  (** ** The CEV core theorem.

      If the governance gate admits an evolved form (its declared
      capabilities are a subset of the parent's), then every capability
      the runtime allows for the evolved machine is also allowed for
      the parent, at the same trust level.

      Consequence: no directive exercised by the evolved machine under
      check_trust_ceiling could require a capability outside the
      parent's authority. The evolved machine cannot escalate.

      The proof is structural on TrustLevel:
      - System/Stdlib: both sides true (all caps allowed), trivial.
      - Evaluated/Reviewed: both reduce to cap_member cap declared.
        Subset transfer: member of child => member of parent.
      - Tested/Untrusted: both sides use fixed baselines independent
        of declared caps. The hypothesis = conclusion.

      Note: if gate_admits is false (the evolved form declares
      capabilities beyond its parent), the evolution is either
      rejected or requires explicit approved escalation, which is
      itself a governed directive (GovernedMetaprogramming.v Theorem 7)
      and recorded in the evolution ledger. *)

  Theorem evolution_cannot_escalate :
    forall (parent evolved : Form) (tl : TrustLevel) (cap : Cap),
      gate_admits parent evolved = true ->
      cap_allowed tl cap (authority evolved) = true ->
      cap_allowed tl cap (authority parent) = true.
  Proof.
    intros parent evolved tl cap Hgate Hallowed.
    unfold gate_admits in Hgate.
    destruct tl; simpl in Hallowed |- *; auto.
    (* Evaluated: cap_member cap (authority evolved) = true, subset => parent *)
    - apply (proj1 (cap_list_subset_spec _ _) Hgate). exact Hallowed.
    (* Reviewed: same logic *)
    - apply (proj1 (cap_list_subset_spec _ _) Hgate). exact Hallowed.
  Qed.

  (** Direct consequence: gate admission plus runtime allowance for
      the evolved machine at Evaluated/Reviewed trust implies the
      same capability is allowed at the same trust for the parent.
      At System/Stdlib it is trivially true; at Tested/Untrusted
      it is independent of the form's declared caps. *)

  Corollary evolution_preserves_trust_level :
    forall parent evolved tl cap,
      gate_admits parent evolved = true ->
      cap_allowed tl cap (authority evolved) = true ->
      cap_allowed tl cap (authority parent) = true.
  Proof. exact evolution_cannot_escalate. Qed.

  (* ================================================================= *)
  (* Gate Corollary (Mechanism A)                                       *)
  (* ================================================================= *)

  (** Gate admission directly implies the declared-authority bound:
      any capability declared by the evolved form is declared by the
      parent. This is the pure mechanism (A) statement, independent
      of trust levels. *)

  Corollary gate_implies_authority_bound :
    forall (parent evolved : Form) (cap : Cap),
      gate_admits parent evolved = true ->
      cap_member cap (authority evolved) = true ->
      cap_member cap (authority parent) = true.
  Proof.
    intros parent evolved cap Hgate Hmem.
    unfold gate_admits in Hgate.
    apply (proj1 (cap_list_subset_spec _ _) Hgate). exact Hmem.
  Qed.

  (* ================================================================= *)
  (* Chain Monotonicity: The Tower Can Only Narrow                      *)
  (* ================================================================= *)

  (** Evolution chain: a sequence of forms where each consecutive
      pair is admitted by the gate (no escalation at any step). *)

  Fixpoint chain_admitted (chain : list Form) : Prop :=
    match chain with
    | nil => True
    | _ :: nil => True
    | f0 :: ((f1 :: _) as rest) =>
        gate_admits f0 f1 = true /\ chain_admitted rest
    end.

  (** Gate reflexivity and transitivity follow from cap_list_subset. *)

  Lemma gate_admits_refl : forall f, gate_admits f f = true.
  Proof. intros f. unfold gate_admits. apply cap_list_subset_refl. Qed.

  Lemma gate_admits_trans :
    forall f0 f1 f2 : Form,
      gate_admits f0 f1 = true ->
      gate_admits f1 f2 = true ->
      gate_admits f0 f2 = true.
  Proof.
    intros f0 f1 f2 H01 H12.
    unfold gate_admits in *.
    apply cap_list_subset_trans with (b := authority f1); assumption.
  Qed.

  (** Helper: the head of an admitted chain admits any later element
      (by induction on the tail with gate transitivity). *)

  Lemma chain_head_admits_later :
    forall (tail : list Form) (f0 fj : Form) (j : nat),
      chain_admitted (f0 :: tail) ->
      nth_error tail j = Some fj ->
      gate_admits f0 fj = true.
  Proof.
    induction tail as [| f1 rest IH]; intros f0 fj j Hchain Hnth.
    - (* tail = nil: nth_error nil j fails for any j *)
      destruct j; simpl in Hnth; discriminate.
    - (* tail = f1 :: rest *)
      destruct Hchain as [H01 Hrest].
      destruct j as [| j'].
      + (* j = 0: fj = f1 *)
        simpl in Hnth. injection Hnth as <-. exact H01.
      + (* j = S j': fj is deeper in the tail *)
        simpl in Hnth.
        apply gate_admits_trans with (f1 := f1).
        * exact H01.
        * exact (IH f1 fj j' Hrest Hnth).
  Qed.

  (** ** The headline theorem: authority is monotone non-increasing
      along any unapproved evolution chain.

      For any two positions i <= j in an admitted chain, the form at
      position i admits the form at position j. Equivalently: every
      capability allowed for chain[j] is allowed for chain[i] (by
      composing with evolution_cannot_escalate).

      This is "the tower can only narrow": each generation's authority
      is bounded by its predecessor's, and by transitivity, by the
      original's. N generations of unapproved evolution cannot expand
      authority beyond the founder's grant. *)

  Theorem evolution_chain_monotone :
    forall (i j : nat) (chain : list Form) (fi fj : Form),
      chain_admitted chain ->
      nth_error chain i = Some fi ->
      nth_error chain j = Some fj ->
      i <= j ->
      gate_admits fi fj = true.
  Proof.
    induction i as [| i' IH]; intros j chain fi fj Hchain Hi Hj Hij.
    - (* i = 0: fi is the head *)
      destruct chain as [| f0 rest].
      + simpl in Hi. discriminate.
      + simpl in Hi. injection Hi as <-.
        destruct j as [| j'].
        * (* j = 0: fi = fj *)
          simpl in Hj. injection Hj as <-.
          apply gate_admits_refl.
        * (* j > 0: use chain_head_admits_later *)
          simpl in Hj.
          exact (chain_head_admits_later rest f0 fj j' Hchain Hj).
    - (* i = S i': skip the head, apply IH to the tail *)
      destruct chain as [| f0 rest].
      + simpl in Hi. discriminate.
      + destruct j as [| j'].
        * (* j = 0 but i = S i' >= 1: impossible *)
          inversion Hij.
        * (* j = S j' *)
          simpl in Hi, Hj.
          destruct rest as [| f1 rest'].
          -- (* rest = nil: nth_error nil i' fails *)
             simpl in Hi. destruct i'; discriminate.
          -- (* rest = f1 :: rest': use IH on the tail *)
             destruct Hchain as [_ Hrest].
             apply (IH j' (f1 :: rest') fi fj Hrest Hi Hj).
             apply le_S_n. exact Hij.
  Qed.

  (** Combining chain monotonicity with the core theorem:
      along an admitted chain, the runtime capabilities of any
      later form are within the authority of any earlier form. *)

  Corollary chain_authority_bounded :
    forall (i j : nat) (chain : list Form) (fi fj : Form)
           (tl : TrustLevel) (cap : Cap),
      chain_admitted chain ->
      nth_error chain i = Some fi ->
      nth_error chain j = Some fj ->
      i <= j ->
      cap_allowed tl cap (authority fj) = true ->
      cap_allowed tl cap (authority fi) = true.
  Proof.
    intros i j chain fi fj tl cap Hchain Hi Hj Hij Hcap.
    apply evolution_cannot_escalate with (evolved := fj).
    - exact (evolution_chain_monotone i j chain fi fj Hchain Hi Hj Hij).
    - exact Hcap.
  Qed.

End CoterminousEvolution.
