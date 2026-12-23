(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * ActingScope: a request acts only in an organization its principal belongs to

    The request twin of [SensorAuthenticity]. That module proves an admitted
    sense is attributed WITHIN its registration's scope: the organization a
    sense is admitted under equals the one in the signed registry entry for
    the sensor that sent it ([admitted_attributed_within_scope]). On the sense
    path the organization is never a parameter; it falls out of the
    registration.

    The request path had the two halves and not the join (GAP-6395).
    [StandingAuthenticity] proves WHO answered: a verifying token was made by
    the holder of the principal's registered key, and the operator cannot
    forge it. [ResourceRadius] / [RuntimeVocab] prove the tenant ceiling is
    HARD once supplied. But the kernel's radius-aware decision

        RuntimeVocab.rv_radius_allowed tl cap declared declared_radius ceiling res

    takes [ceiling] as a FREE PARAMETER, so a host that computes the ceiling
    from a value the request supplied satisfies every theorem above and still
    crosses tenants (GAP-5559, GAP-5561, and the stale-membership pointer
    measured under GAP-6395).

    This module closes the join without changing the extracted decision. The
    request decision [request_allowed] does not take a ceiling at all. It takes
    the MEMBERSHIP LOG (who joined and left which organization, in order) and
    the organizations' REGISTERED ceilings, and it decides:

      verified token  AND  principal is a member of the organization NOW
                      AND  rv_radius_allowed ... (registered ceiling of that organization) ...

    so the ceiling in force is a function of an organization the authenticated
    principal belongs to, and of nothing the request says.

    Same abstract style as [StandingAuthenticity] / [SensorAuthenticity]:
    Ed25519 is not modelled. The signature scheme is parameterized with one
    unforgeability assumption ([sig_unforgeable], EUF-CMA) and the registration
    relation with two structural ones ([registration_functional],
    [operator_key_distinct]); the canonical answer payload with
    [encode_injective]. The same four assumptions those two modules carry, and
    no new ones. Membership identity is decidable ([principal_eqb_eq]), which is
    the host comparing user ids.

    The host-side counterpart, executed: [MashinCore.Accounts.ActingOrganization]
    ([for_principal/1], [check_principal/2]) at every request door, and
    [MashinCore.Changes.ReleaseActingOrganization] on the membership destroy
    action, with the oracle
    [apps/mashin_web/test/mashin_web_web/plugs/acting_org_membership_test.exs].
    The CORRESPONDENCE between that Elixir and [request_allowed] is not
    extracted (see "What this does not prove" at the end).

    Key theorems:
    - [scope_bound_to_standing]       (T1) an allowed request's organization is in the
                                           membership of the principal whose registered
                                           key produced its token.
    - [unauthenticated_refused]       (T2) no verified token, no allowed request; and a
                                           non-member is refused whatever the ceiling,
                                           including NO ceiling
                                           ([non_member_refused_without_ceiling]): an
                                           absent ceiling no longer means unconstrained at
                                           the door.
    - [host_cannot_substitute_scope]  (T3) the ceiling an allowed request was decided
                                           under is the REGISTERED ceiling of a member
                                           organization; there is no ceiling argument for
                                           a host to fill.
    - [operator_cannot_widen_scope]   (T4) an allowed request's token was produced with a
                                           registered key distinct from the computer key,
                                           so the always-running runtime identity cannot
                                           mint a request under any organization.
    - [membership_revocation_refuses_later]
                                      (T5) after a Left row for (p, o), every request by p
                                           in o is refused, however it is signed and
                                           whatever it carries.
    - [no_cross_tenant_reach]         (T6) THE JOIN: a resource an allowed request reaches
                                           is inside the registered ceiling of an
                                           organization the authenticated principal is a
                                           member of (and inside the declared radius). *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Governance.
From MashinGov Require Import ResourceRadius.
From MashinGov Require Import RuntimeVocab.

From Coq Require Import List Bool String.
Import ListNotations.
Open Scope string_scope.

Section ActingScope.

  (* ================================================================= *)
  (* Principals, standings and the abstract signature scheme            *)
  (* (as StandingAuthenticity.v)                                        *)
  (* ================================================================= *)

  Variable Principal : Type.

  (** Decidable principal identity: the host compares user ids. *)
  Variable principal_eqb : Principal -> Principal -> bool.
  Hypothesis principal_eqb_eq : forall a b, principal_eqb a b = true <-> a = b.

  Variable Key SecretKey Sig Payload ExecId : Type.
  Variable key_pair : SecretKey -> Key -> Prop.
  Variable produced_with : SecretKey -> Payload -> Sig -> Prop.
  Variable verify : Key -> Payload -> Sig -> bool.

  (** EUF-CMA, abstracted. *)
  Hypothesis sig_unforgeable :
    forall k m s, verify k m s = true ->
      exists sk, key_pair sk k /\ produced_with sk m s.

  (** A principal's answer key is on record; one per principal; never the
      computer key (founder ruling standing-answer-key-registration:1). *)
  Variable registered : Principal -> Key -> Prop.
  Variable computer_key : Key.

  Hypothesis registration_functional :
    forall p k1 k2, registered p k1 -> registered p k2 -> k1 = k2.

  Hypothesis operator_key_distinct :
    forall p k, registered p k -> k <> computer_key.

  (** The token's signed payload binds the place and the principal. *)
  Variable encode : ExecId * nat * Principal -> Payload.
  Hypothesis encode_injective : forall x y, encode x = encode y -> x = y.

  Definition payload (exec : ExecId) (idx : nat) (p : Principal) : Payload :=
    encode (exec, idx, p).

  Record RequestToken := mk_request_token {
    rt_principal : Principal;
    rt_sig       : Sig
  }.

  Definition token_valid (exec : ExecId) (idx : nat) (t : RequestToken) : Prop :=
    exists k, registered (rt_principal t) k
           /\ verify k (payload exec idx (rt_principal t)) (rt_sig t) = true.

  (* ================================================================= *)
  (* Membership: an ordered log, as the sensor registry is              *)
  (* ================================================================= *)

  (** Every membership change is an event, in order: a principal joins an
      organization (registration's own personal organization included) or
      leaves it (removed, left, or the organization destroyed). The
      membership a request is decided against is DERIVED from the log, so a
      later Left row is seen by every later decision. *)
  Inductive MembershipEvent :=
    | MJoined (p : Principal) (org : string)
    | MLeft   (p : Principal) (org : string).

  Definition step_member (p : Principal) (org : string)
    (cur : bool) (e : MembershipEvent) : bool :=
    match e with
    | MJoined p' o' => if andb (principal_eqb p' p) (String.eqb o' org) then true else cur
    | MLeft p' o'   => if andb (principal_eqb p' p) (String.eqb o' org) then false else cur
    end.

  Definition is_member (log : list MembershipEvent) (p : Principal) (org : string) : bool :=
    fold_left (step_member p org) log false.

  Lemma is_member_app :
    forall log e p org,
      is_member (log ++ [e]) p org = step_member p org (is_member log p org) e.
  Proof.
    intros log e p org. unfold is_member. rewrite fold_left_app. reflexivity.
  Qed.

  Lemma principal_eqb_refl : forall p, principal_eqb p p = true.
  Proof. intros p. apply principal_eqb_eq. reflexivity. Qed.

  (* ================================================================= *)
  (* The request decision: no ceiling argument                          *)
  (* ================================================================= *)

  (** [ceilings org] is the tenant ceiling REGISTERED for an organization
      (from its own registration; [None] where the posture registers none,
      the cell posture). The request names an organization; the decision
      admits it only for a member and only ever under that organization's
      registered ceiling. [verified] is the host's verification of the
      request token against the principal's registered key (its meaning is
      [token_valid], composed in T1/T4/T6). *)
  Definition request_allowed
    (log : list MembershipEvent) (ceilings : string -> option (list string))
    (verified : bool) (p : Principal) (org : string)
    (tl : TrustLevel) (cap : string) (declared : list string)
    (declared_radius : option (list string)) (res : option string) : bool :=
    andb verified
      (andb (is_member log p org)
            (RuntimeVocab.rv_radius_allowed tl cap declared declared_radius (ceilings org) res)).

  Lemma request_allowed_parts :
    forall log ceilings verified p org tl cap declared dr res,
      request_allowed log ceilings verified p org tl cap declared dr res = true ->
      verified = true
      /\ is_member log p org = true
      /\ RuntimeVocab.rv_radius_allowed tl cap declared dr (ceilings org) res = true.
  Proof.
    intros log ceilings verified p org tl cap declared dr res H.
    unfold request_allowed in H.
    apply andb_prop in H. destruct H as [Hv H].
    apply andb_prop in H. destruct H as [Hm Hr].
    repeat split; assumption.
  Qed.

  (* ================================================================= *)
  (* T1 -- The organization is bound to the authenticated standing      *)
  (* ================================================================= *)

  (** An allowed request, whose token is valid, acts in an organization that
      is in the membership of the principal whose registered key produced the
      token. The request twin of [admitted_attributed_within_scope]: there the
      sense's organization equals its sensor's registration; here the
      request's organization is one of its principal's memberships. *)
  Theorem scope_bound_to_standing :
    forall log ceilings exec idx t org tl cap declared dr res,
      token_valid exec idx t ->
      request_allowed log ceilings true (rt_principal t) org tl cap declared dr res = true ->
      is_member log (rt_principal t) org = true
      /\ exists sk k,
           registered (rt_principal t) k
           /\ key_pair sk k
           /\ produced_with sk (payload exec idx (rt_principal t)) (rt_sig t).
  Proof.
    intros log ceilings exec idx t org tl cap declared dr res Htok Hallow.
    destruct (request_allowed_parts _ _ _ _ _ _ _ _ _ _ Hallow) as [_ [Hm _]].
    split; [exact Hm |].
    destruct Htok as [k [Hreg Hver]].
    apply sig_unforgeable in Hver. destruct Hver as [sk [Hkp Hpw]].
    exists sk, k. repeat split; assumption.
  Qed.

  (** Cross-tenant, stated directly: a principal is refused in every
      organization it is not a member of, whatever else the request carries. *)
  Theorem non_member_refused :
    forall log ceilings verified p org tl cap declared dr res,
      is_member log p org = false ->
      request_allowed log ceilings verified p org tl cap declared dr res = false.
  Proof.
    intros log ceilings verified p org tl cap declared dr res Hm.
    unfold request_allowed. rewrite Hm. rewrite andb_false_l. apply andb_false_r.
  Qed.

  (* ================================================================= *)
  (* T2 -- Unauthenticated, or unbound, is refused at the door          *)
  (* ================================================================= *)

  Theorem unauthenticated_refused :
    forall log ceilings p org tl cap declared dr res,
      request_allowed log ceilings false p org tl cap declared dr res = false.
  Proof. intros. reflexivity. Qed.

  (** The fail-open default does not reach the door. [rv_no_radius_unconstrained]
      still says an absent ceiling constrains nothing INSIDE the radius
      decision; at the request door an organization with NO registered ceiling
      is still refused to anyone who is not its member. Absence of a binding is
      a refusal, never "unconstrained". *)
  Theorem non_member_refused_without_ceiling :
    forall log ceilings verified p org tl cap declared dr res,
      ceilings org = None ->
      is_member log p org = false ->
      request_allowed log ceilings verified p org tl cap declared dr res = false.
  Proof.
    intros log ceilings verified p org tl cap declared dr res _ Hm.
    apply non_member_refused. exact Hm.
  Qed.

  (* ================================================================= *)
  (* T3 -- The host cannot substitute a ceiling                         *)
  (* ================================================================= *)

  (** Whatever ceiling a host might want to apply, an allowed request was
      decided under exactly [ceilings org] for an organization [org] in the
      principal's membership: the kernel's radius decision held THERE. *)
  Theorem host_cannot_substitute_scope :
    forall log ceilings verified p org tl cap declared dr res,
      request_allowed log ceilings verified p org tl cap declared dr res = true ->
      exists o,
        o = org
        /\ is_member log p o = true
        /\ RuntimeVocab.rv_radius_allowed tl cap declared dr (ceilings o) res = true.
  Proof.
    intros log ceilings verified p org tl cap declared dr res H.
    destruct (request_allowed_parts _ _ _ _ _ _ _ _ _ _ H) as [_ [Hm Hr]].
    exists org. repeat split; assumption.
  Qed.

  (** And the decision is a function of the membership log and the registered
      ceilings alone: two hosts deciding the same request against the same log
      and registry reach the same answer. There is no third input. *)
  Theorem request_decision_determined :
    forall log ceilings verified p org tl cap declared dr res b1 b2,
      request_allowed log ceilings verified p org tl cap declared dr res = b1 ->
      request_allowed log ceilings verified p org tl cap declared dr res = b2 ->
      b1 = b2.
  Proof. intros. subst. reflexivity. Qed.

  (* ================================================================= *)
  (* T4 -- The operator cannot widen the scope                          *)
  (* ================================================================= *)

  (** An allowed request's token was produced with a registered key that is
      NOT the computer key. The always-running runtime identity, holding only
      the computer key, cannot mint a request under any organization. *)
  Theorem operator_cannot_widen_scope :
    forall log ceilings exec idx t org tl cap declared dr res,
      token_valid exec idx t ->
      request_allowed log ceilings true (rt_principal t) org tl cap declared dr res = true ->
      exists sk k,
        registered (rt_principal t) k
        /\ key_pair sk k
        /\ produced_with sk (payload exec idx (rt_principal t)) (rt_sig t)
        /\ k <> computer_key.
  Proof.
    intros log ceilings exec idx t org tl cap declared dr res Htok _.
    destruct Htok as [k [Hreg Hver]].
    pose proof (operator_key_distinct _ _ Hreg) as Hne.
    apply sig_unforgeable in Hver. destruct Hver as [sk [Hkp Hpw]].
    exists sk, k. repeat split; assumption.
  Qed.

  (** No other principal can make a request count as p's: attributing a valid
      token to p needs p's unique registered key. *)
  Theorem other_principal_cannot_act_as :
    forall exec idx t k,
      registered (rt_principal t) k ->
      token_valid exec idx t ->
      exists sk, key_pair sk k /\ produced_with sk (payload exec idx (rt_principal t)) (rt_sig t).
  Proof.
    intros exec idx t k Hk [k' [Hreg' Hver']].
    pose proof (registration_functional _ _ _ Hk Hreg') as Heq. subst k'.
    apply sig_unforgeable in Hver'. destruct Hver' as [sk [Hkp Hpw]].
    exists sk. split; assumption.
  Qed.

  (** A token is bound to its place: the same principal at another
      (exec, idx) is a different message. *)
  Theorem no_replay :
    forall exec idx exec' idx' p,
      (exec, idx) <> (exec', idx') ->
      payload exec idx p <> payload exec' idx' p.
  Proof.
    intros exec idx exec' idx' p Hneq Hpeq.
    unfold payload in Hpeq. apply encode_injective in Hpeq.
    inversion Hpeq. subst. apply Hneq. reflexivity.
  Qed.

  (* ================================================================= *)
  (* T5 -- Ending a membership refuses every later request              *)
  (* ================================================================= *)

  (** After a Left row for (p, org), every request by p in org is refused,
      at the door, however it is signed and whatever it carries: a live
      session does not outlive its membership. This is the theorem the
      runtime measured missing (GAP-6395): the removed member kept acting in
      the organization because the door read a pointer written before the
      Left row. *)
  Theorem membership_revocation_refuses_later :
    forall log ceilings verified p org tl cap declared dr res,
      request_allowed (log ++ [MLeft p org]) ceilings verified p org tl cap declared dr res
        = false.
  Proof.
    intros log ceilings verified p org tl cap declared dr res.
    apply non_member_refused.
    rewrite is_member_app. unfold step_member.
    rewrite principal_eqb_refl, String.eqb_refl. reflexivity.
  Qed.

  (** Joining is what admits: after a Joined row, the principal is a member. *)
  Theorem membership_join_admits :
    forall log p org, is_member (log ++ [MJoined p org]) p org = true.
  Proof.
    intros log p org. rewrite is_member_app. unfold step_member.
    rewrite principal_eqb_refl, String.eqb_refl. reflexivity.
  Qed.

  (** Another principal's membership change does not touch p's, and a change
      in another organization does not touch p's membership here. Removing one
      member refuses that member, not the team. *)
  Theorem membership_change_is_local :
    forall log e p org,
      (forall p' o', (e = MJoined p' o' \/ e = MLeft p' o') -> p' <> p \/ o' <> org) ->
      is_member (log ++ [e]) p org = is_member log p org.
  Proof.
    intros log e p org Hother. rewrite is_member_app.
    destruct e as [p' o' | p' o'].
    - unfold step_member.
      destruct (principal_eqb p' p) eqn:Ep; destruct (String.eqb o' org) eqn:Eo;
        try reflexivity.
      apply principal_eqb_eq in Ep. apply String.eqb_eq in Eo.
      destruct (Hother p' o' (or_introl eq_refl)) as [H | H]; contradiction.
    - unfold step_member.
      destruct (principal_eqb p' p) eqn:Ep; destruct (String.eqb o' org) eqn:Eo;
        try reflexivity.
      apply principal_eqb_eq in Ep. apply String.eqb_eq in Eo.
      destruct (Hother p' o' (or_intror eq_refl)) as [H | H]; contradiction.
  Qed.

  (* ================================================================= *)
  (* T6 -- No cross-tenant reach (the join)                             *)
  (* ================================================================= *)

  (** THE JOIN. A resource an allowed, authenticated request reaches is inside
      the REGISTERED ceiling of an organization the principal is a member of,
      and inside the radius the machine declared; and the request's token came
      from the principal's own registered key, not the operator's.
      [attribution] + [scope_bound_to_standing] + [effective_subset_ceiling]. *)
  Theorem no_cross_tenant_reach :
    forall log ceilings exec idx t org tl cap declared dr r,
      token_valid exec idx t ->
      request_allowed log ceilings true (rt_principal t) org tl cap declared dr (Some r) = true ->
      is_member log (rt_principal t) org = true
      /\ RuntimeVocab.rv_within_radius (ceilings org) r = true
      /\ RuntimeVocab.rv_within_radius dr r = true
      /\ exists sk k,
           registered (rt_principal t) k
           /\ key_pair sk k
           /\ produced_with sk (payload exec idx (rt_principal t)) (rt_sig t)
           /\ k <> computer_key.
  Proof.
    intros log ceilings exec idx t org tl cap declared dr r Htok Hallow.
    destruct (request_allowed_parts _ _ _ _ _ _ _ _ _ _ Hallow) as [_ [Hm Hr]].
    unfold RuntimeVocab.rv_radius_allowed, capability_allowed_rc in Hr.
    apply andb_prop in Hr. destruct Hr as [_ Heff].
    split; [exact Hm |].
    split.
    - unfold RuntimeVocab.rv_within_radius.
      exact (effective_subset_ceiling string RuntimeVocab.res_covers dr (ceilings org) r Heff).
    - split.
      + unfold RuntimeVocab.rv_within_radius.
        exact (effective_subset_declared string RuntimeVocab.res_covers dr (ceilings org) r Heff).
      + exact (operator_cannot_widen_scope log ceilings exec idx t org tl cap declared dr (Some r)
                 Htok Hallow).
  Qed.

  (** And its contrapositive at the organization level: a resource reached by
      an allowed request of p is never reached through an organization p does
      not belong to. *)
  Corollary no_reach_through_foreign_org :
    forall log ceilings verified p org tl cap declared dr r,
      is_member log p org = false ->
      request_allowed log ceilings verified p org tl cap declared dr (Some r) = false.
  Proof. intros. apply non_member_refused. assumption. Qed.

  (* What this does not prove, stated rather than assumed.
     1. That the Elixir host COMPUTES [request_allowed]: the host check
        (ActingOrganization.for_principal/1, check_principal/2) is banked by
        execution, not extracted from this definition.
     2. That the membership log the host reads is the one these events
        describe: the host reads the `user_organizations` table, which the
        membership create/destroy actions write; that correspondence is the
        host's, like the sensor registry's.
     3. That every cloud organization registers a non-None ceiling: an
        organization's ceiling may be None (cell posture), in which case the
        radius inside a MEMBER organization is the declared radius alone. What
        is proven is that no request reaches through a NON-member
        organization, ceiling or not. *)

End ActingScope.
