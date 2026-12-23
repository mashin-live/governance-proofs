(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * DecisionSlip: no effect without a kernel-verified slip for exactly that effect

    Founder ruling proof-scope-governance-carrying-layer:1 (c), 2026-11-29, lane L2230. The
    governance DECISION is extracted from these proofs; the code that CARRIES a request to the
    kernel and an effect to the world is hand-written. This file is the kernel half of the slip
    that closes that gap: the kernel's allow, once it is appended to the run's hash chain, issues
    a short-lived, directive-scoped slip that names that decision event (its hash and its chain
    index), and the one performer seam performs an effect only when the kernel verifies the slip
    for exactly the directive being performed. Carrying code can then be wrong, but it cannot
    perform an effect the kernel did not decide: an effect without a verified slip is a refused
    path, not a bug path.

    ** What is modelled

    A [DecisionEv] is a governance decision event as the run's chain holds it: the run, the step,
    the hash of the directive it decided, the verdict, and the event's own hash. A run's chain of
    decisions is a list, indexed by position ([nth_error]); appending never moves an earlier
    event ([issued_stable_under_append]).

    [issue_decided] is the kernel's issue (kernel-sole-decider:1, step 1, lane L2690): it answers a
    slip's [Claims] only when the kernel's own combined verdict over the stage inputs,
    [GovernanceDecide.decide], is [Allow], those inputs name the directive the recorded event
    names, and the recorded event at the chain index is the allow. The claims carry the event's
    directive hash, run, step, hash and index, and the DIGEST of the inputs the verdict was
    computed from. A recorded verdict string alone issues nothing: the issue over a bare
    "allow" ([issue_from], lane L2230) is deleted. [issue] reads that event out of the chain
    itself, which is the ordering rule: the allow is appended FIRST, the slip is issued from what
    was appended.

    [verify] is the kernel's verify, pure: the claims are well formed, the signature is valid,
    the directive and run presented at the performer equal the slip's, the slip has not expired,
    and it has not been used before. Two of those inputs are decided OUTSIDE this file and enter
    as booleans: [sig_ok] (the keyed MAC or the hybrid signature over the claims' signable bytes;
    the crypto library is the named trusted base) and [fresh] (the one-use table the kernel's
    glue keeps). Their meaning is stated as the hypothesis of the main theorem: a signature
    verifies only on claims the kernel issued over this run's chain ([SignatureSound]).

    ** The theorems

    - [slip_only_from_decide]: a slip is issued only from the kernel's [Allow] over the inputs,
      and it carries their digest; [issue_decided_requires_allow], [deny_has_no_slip],
      [refused_inputs_have_no_slip]: there is no slip for a deny, recorded or computed.
    - [verified_slip_implies_decided]: a verified slip implies the kernel computed [Allow] over
      inputs whose digest the slip carries.
    - [issue_names_the_recorded_event]: an issued slip names the event at its index, and that
      event is an allow for the slip's directive in the slip's run.
    - [verified_slip_implies_recorded_allow]: a verified slip implies a recorded allow decision,
      in this run's chain, for exactly the directive presented at the performer.
    - [verify_scoped_to_one_directive], [verify_scoped_to_one_run]: no slip is reusable across
      directives or runs.
    - [verify_refuses_forged], [verify_refuses_replayed], [verify_refuses_expired],
      [verify_refuses_malformed]: the four refusal paths, each by its stable identity.
    - [issued_stable_under_append]: the recorded allow a slip names stays at its index as the
      chain grows.

    Dependencies: the Coq standard library only. Nothing is admitted and nothing is assumed:
    the signature's soundness is a hypothesis of the one theorem that needs it, never an axiom. *)

From Coq Require Import Bool List String Arith Lia.
From MashinGov Require GovernanceDecide.
Import ListNotations.
Open Scope string_scope.

(* ================================================================= *)
(* Decision events and slips                                          *)
(* ================================================================= *)

Record DecisionEv : Type := mkDecisionEv {
  de_run : string;
  de_step : string;
  de_directive : string;
  de_verdict : string;
  de_hash : string
}.

Record Claims : Type := mkClaims {
  sc_directive : string;
  sc_run : string;
  sc_step : string;
  sc_subject : string;
  sc_stage : string;
  sc_event_hash : string;
  sc_event_index : nat;
  sc_issued_at : nat;
  sc_ttl : nat;
  sc_key_id : string;
  sc_inputs_digest : string
}.

(** The stable refusal identities. Each is a code at the performer seam. *)
Inductive SlipRefusal : Type :=
| SlipMalformed
| SlipBadSignature
| SlipWrongDirective
| SlipWrongRun
| SlipExpired
| SlipReplayed.

Inductive SlipVerdict : Type :=
| SlipOk
| SlipRefused (why : SlipRefusal).

Definition allow_verdict : string := "allow".

Definition nonempty (s : string) : bool :=
  match s with EmptyString => false | _ => true end.

(** A slip's claims are well formed: every identity is present and the lifetime is positive. *)
Definition well_formed (c : Claims) : bool :=
  nonempty (sc_directive c) && nonempty (sc_run c) && nonempty (sc_step c) &&
  nonempty (sc_stage c) && nonempty (sc_event_hash c) && nonempty (sc_key_id c) &&
  nonempty (sc_inputs_digest c) && Nat.ltb 0 (sc_ttl c).

(* ================================================================= *)
(* Issue                                                              *)
(* ================================================================= *)

(** The kernel's issue over ONE decision event at chain index [idx], for the stage inputs [i]: a
    slip only when the kernel's combined verdict over [i] is [Allow], [i] decided the directive
    the event names, and the event is the recorded allow. [digest] is the digest of the inputs'
    canonical bytes (computed by the glue over exactly the bytes the kernel decoded). *)
Definition issue_decided (digest : GovernanceDecide.DecisionInputs -> string)
    (i : GovernanceDecide.DecisionInputs) (d : DecisionEv) (idx : nat)
    (subject stage key_id : string) (now ttl : nat) : option Claims :=
  match GovernanceDecide.decide i with
  | GovernanceDecide.Allow =>
    if String.eqb (de_verdict d) allow_verdict &&
       String.eqb (GovernanceDecide.di_directive i) (de_directive d) then
      let c := mkClaims (de_directive d) (de_run d) (de_step d) subject stage (de_hash d) idx
                        now ttl key_id (digest i) in
      if well_formed c then Some c else None
    else None
  | GovernanceDecide.Deny _ => None
  end.

(** Issue from the run's chain: the decision is read from the chain at [idx], so a slip can only
    name an event that was appended before it was issued. *)
Definition issue (chain : list DecisionEv) (digest : GovernanceDecide.DecisionInputs -> string)
    (i : GovernanceDecide.DecisionInputs) (idx : nat) (subject stage key_id : string)
    (now ttl : nat) : option Claims :=
  match nth_error chain idx with
  | Some d => issue_decided digest i d idx subject stage key_id now ttl
  | None => None
  end.

(** [c] was issued by the kernel over [chain]. *)
Definition Issued (chain : list DecisionEv) (c : Claims) : Prop :=
  exists digest i idx subject stage key_id now ttl,
    issue chain digest i idx subject stage key_id now ttl = Some c.

(* ================================================================= *)
(* Verify                                                             *)
(* ================================================================= *)

(** The kernel's verify, pure. [sig_ok] and [fresh] are decided by the signature primitive and
    the one-use table; see the module header. The order of the checks is the order of the
    refusals a performer reports. *)
Definition verify (c : Claims) (directive run : string) (now : nat) (sig_ok fresh : bool)
    : SlipVerdict :=
  if negb (well_formed c) then SlipRefused SlipMalformed
  else if negb sig_ok then SlipRefused SlipBadSignature
  else if negb (String.eqb (sc_directive c) directive) then SlipRefused SlipWrongDirective
  else if negb (String.eqb (sc_run c) run) then SlipRefused SlipWrongRun
  else if negb (Nat.ltb now (sc_issued_at c + sc_ttl c)) then SlipRefused SlipExpired
  else if negb fresh then SlipRefused SlipReplayed
  else SlipOk.

(* ================================================================= *)
(* Theorems                                                           *)
(* ================================================================= *)

Theorem issue_decided_requires_allow : forall digest i d idx subject stage key_id now ttl c,
  issue_decided digest i d idx subject stage key_id now ttl = Some c ->
  GovernanceDecide.decide i = GovernanceDecide.Allow /\ sc_inputs_digest c = digest i /\
  GovernanceDecide.di_directive i = de_directive d /\
  de_verdict d = allow_verdict /\ sc_directive c = de_directive d /\ sc_run c = de_run d /\
  sc_step c = de_step d /\ sc_event_hash c = de_hash d /\ sc_event_index c = idx /\
  well_formed c = true.
Proof.
  intros digest i d idx subject stage key_id now ttl c H. unfold issue_decided in H.
  destruct (GovernanceDecide.decide i) eqn:Dv; [|discriminate].
  destruct (String.eqb (de_verdict d) allow_verdict) eqn:E; [|discriminate].
  destruct (String.eqb (GovernanceDecide.di_directive i) (de_directive d)) eqn:E2;
    [|discriminate].
  apply String.eqb_eq in E. apply String.eqb_eq in E2. simpl in H.
  destruct (well_formed _) eqn:W; [|discriminate].
  inversion H; subst; simpl. repeat split; auto.
Qed.

(** THE BINDING (kernel-sole-decider:1, step 1). A slip exists only where the kernel's own
    combined verdict over the stage inputs is [Allow], and it carries those inputs' digest. *)
Theorem slip_only_from_decide : forall digest i d idx subject stage key_id now ttl c,
  issue_decided digest i d idx subject stage key_id now ttl = Some c ->
  GovernanceDecide.decide i = GovernanceDecide.Allow /\ sc_inputs_digest c = digest i.
Proof.
  intros digest i d idx subject stage key_id now ttl c H.
  destruct (issue_decided_requires_allow _ _ _ _ _ _ _ _ _ _ H) as [Hd [Hg _]].
  split; assumption.
Qed.

(** A refused verdict issues nothing, whatever the chain recorded. *)
Theorem refused_inputs_have_no_slip : forall digest i d idx subject stage key_id now ttl r,
  GovernanceDecide.decide i = GovernanceDecide.Deny r ->
  issue_decided digest i d idx subject stage key_id now ttl = None.
Proof.
  intros digest i d idx subject stage key_id now ttl r H. unfold issue_decided. rewrite H.
  reflexivity.
Qed.

Theorem deny_has_no_slip : forall chain digest i idx d subject stage key_id now ttl,
  nth_error chain idx = Some d -> de_verdict d <> allow_verdict ->
  issue chain digest i idx subject stage key_id now ttl = None.
Proof.
  intros chain digest i idx d subject stage key_id now ttl Hn Hv. unfold issue. rewrite Hn.
  unfold issue_decided. destruct (GovernanceDecide.decide i); [|reflexivity].
  destruct (String.eqb (de_verdict d) allow_verdict) eqn:E; [|reflexivity].
  apply String.eqb_eq in E. contradiction.
Qed.

Theorem issue_names_the_recorded_event : forall chain digest i idx subject stage key_id now ttl c,
  issue chain digest i idx subject stage key_id now ttl = Some c ->
  exists d, nth_error chain (sc_event_index c) = Some d /\ de_verdict d = allow_verdict /\
    de_directive d = sc_directive c /\ de_run d = sc_run c /\ de_step d = sc_step c /\
    de_hash d = sc_event_hash c.
Proof.
  intros chain digest i idx subject stage key_id now ttl c H. unfold issue in H.
  destruct (nth_error chain idx) as [d|] eqn:Hn; [|discriminate].
  destruct (issue_decided_requires_allow _ _ _ _ _ _ _ _ _ _ H)
    as [_ [_ [_ [Hv [Hd [Hr [Hs [Hh [Hi _]]]]]]]]].
  exists d. rewrite Hi. repeat split; auto.
Qed.

Lemma verify_ok_inv : forall c directive run now sig_ok fresh,
  verify c directive run now sig_ok fresh = SlipOk ->
  well_formed c = true /\ sig_ok = true /\ sc_directive c = directive /\ sc_run c = run /\
  now < sc_issued_at c + sc_ttl c /\ fresh = true.
Proof.
  intros c directive run now sig_ok fresh H. unfold verify in H.
  destruct (well_formed c); simpl in H; [|discriminate].
  destruct sig_ok; simpl in H; [|discriminate].
  destruct (String.eqb (sc_directive c) directive) eqn:E1; simpl in H; [|discriminate].
  destruct (String.eqb (sc_run c) run) eqn:E2; simpl in H; [|discriminate].
  destruct (Nat.ltb now (sc_issued_at c + sc_ttl c)) eqn:E3; simpl in H; [|discriminate].
  destruct fresh; simpl in H; [|discriminate].
  apply String.eqb_eq in E1. apply String.eqb_eq in E2. apply Nat.ltb_lt in E3.
  repeat split; auto.
Qed.

(** The signature's meaning, as a hypothesis: it verifies only on claims the kernel issued over
    this run's chain. For the in-process keyed MAC this is the key never leaving the kernel; for
    the hybrid signature it is unforgeability under the pinned key. *)
Definition SignatureSound (chain : list DecisionEv) (c : Claims) (sig_ok : bool) : Prop :=
  sig_ok = true -> Issued chain c.

(** THE SLIP THEOREM. A verified slip implies a recorded allow decision, in this run's chain, for
    exactly the directive the performer presented, at the index and with the hash the slip
    names. *)
Theorem verified_slip_implies_recorded_allow : forall chain c directive run now sig_ok fresh,
  SignatureSound chain c sig_ok ->
  verify c directive run now sig_ok fresh = SlipOk ->
  exists d, nth_error chain (sc_event_index c) = Some d /\ de_verdict d = allow_verdict /\
    de_directive d = directive /\ de_run d = run /\ de_hash d = sc_event_hash c.
Proof.
  intros chain c directive run now sig_ok fresh Hsound Hv.
  destruct (verify_ok_inv _ _ _ _ _ _ Hv) as [_ [Hs [Hd [Hr _]]]].
  destruct (Hsound Hs) as [dg [i [idx [subject [stage [key_id [t [ttl Hi]]]]]]]].
  destruct (issue_names_the_recorded_event _ _ _ _ _ _ _ _ _ _ Hi)
    as [d [Hn [Hverd [Hdd [Hrr [_ Hh]]]]]].
  exists d. repeat split; auto; congruence.
Qed.

(** THE DECIDED SLIP. A verified slip implies the kernel computed [Allow] over stage inputs that
    decided exactly the directive presented, and the slip carries their digest. *)
Theorem verified_slip_implies_decided : forall chain c directive run now sig_ok fresh,
  SignatureSound chain c sig_ok ->
  verify c directive run now sig_ok fresh = SlipOk ->
  exists digest i, GovernanceDecide.decide i = GovernanceDecide.Allow /\
    sc_inputs_digest c = digest i /\ GovernanceDecide.di_directive i = directive.
Proof.
  intros chain c directive run now sig_ok fresh Hsound Hv.
  destruct (verify_ok_inv _ _ _ _ _ _ Hv) as [_ [Hs [Hd _]]].
  destruct (Hsound Hs) as [dg [i [idx [subject [stage [key_id [t [ttl Hi]]]]]]]].
  unfold issue in Hi. destruct (nth_error chain idx) as [d|]; [|discriminate].
  destruct (issue_decided_requires_allow _ _ _ _ _ _ _ _ _ _ Hi)
    as [Hdec [Hg [Hdir [_ [Hcd _]]]]].
  exists dg, i. repeat split; auto. congruence.
Qed.

Theorem verify_scoped_to_one_directive : forall c d1 d2 r1 r2 n1 n2 s1 s2 f1 f2,
  verify c d1 r1 n1 s1 f1 = SlipOk -> verify c d2 r2 n2 s2 f2 = SlipOk -> d1 = d2.
Proof.
  intros c d1 d2 r1 r2 n1 n2 s1 s2 f1 f2 H1 H2.
  destruct (verify_ok_inv _ _ _ _ _ _ H1) as [_ [_ [E1 _]]].
  destruct (verify_ok_inv _ _ _ _ _ _ H2) as [_ [_ [E2 _]]]. congruence.
Qed.

Theorem verify_scoped_to_one_run : forall c d1 d2 r1 r2 n1 n2 s1 s2 f1 f2,
  verify c d1 r1 n1 s1 f1 = SlipOk -> verify c d2 r2 n2 s2 f2 = SlipOk -> r1 = r2.
Proof.
  intros c d1 d2 r1 r2 n1 n2 s1 s2 f1 f2 H1 H2.
  destruct (verify_ok_inv _ _ _ _ _ _ H1) as [_ [_ [_ [E1 _]]]].
  destruct (verify_ok_inv _ _ _ _ _ _ H2) as [_ [_ [_ [E2 _]]]]. congruence.
Qed.

Theorem verify_refuses_forged : forall c directive run now fresh,
  verify c directive run now false fresh <> SlipOk.
Proof.
  intros c directive run now fresh H.
  destruct (verify_ok_inv _ _ _ _ _ _ H) as [_ [Hs _]]. discriminate.
Qed.

Theorem verify_refuses_replayed : forall c directive run now sig_ok,
  verify c directive run now sig_ok false <> SlipOk.
Proof.
  intros c directive run now sig_ok H.
  destruct (verify_ok_inv _ _ _ _ _ _ H) as [_ [_ [_ [_ [_ Hf]]]]]. discriminate.
Qed.

Theorem verify_refuses_expired : forall c directive run now sig_ok fresh,
  sc_issued_at c + sc_ttl c <= now -> verify c directive run now sig_ok fresh <> SlipOk.
Proof.
  intros c directive run now sig_ok fresh Hle H.
  destruct (verify_ok_inv _ _ _ _ _ _ H) as [_ [_ [_ [_ [Hlt _]]]]]. lia.
Qed.

Theorem verify_refuses_malformed : forall c directive run now sig_ok fresh,
  well_formed c = false -> verify c directive run now sig_ok fresh = SlipRefused SlipMalformed.
Proof.
  intros c directive run now sig_ok fresh H. unfold verify. rewrite H. reflexivity.
Qed.

Theorem verify_refuses_wrong_directive : forall c directive run now fresh,
  well_formed c = true -> sc_directive c <> directive ->
  verify c directive run now true fresh = SlipRefused SlipWrongDirective.
Proof.
  intros c directive run now fresh Hw Hd. unfold verify. rewrite Hw. simpl.
  destruct (String.eqb (sc_directive c) directive) eqn:E.
  - apply String.eqb_eq in E. contradiction.
  - reflexivity.
Qed.

Theorem issued_stable_under_append : forall chain more c,
  Issued chain c -> Issued (chain ++ more) c.
Proof.
  intros chain more c [dg [i [idx [subject [stage [key_id [now [ttl H]]]]]]]].
  exists dg, i, idx, subject, stage, key_id, now, ttl. unfold issue in *.
  destruct (nth_error chain idx) as [d|] eqn:Hn; [|discriminate].
  rewrite nth_error_app1; [rewrite Hn; exact H|].
  apply nth_error_Some. congruence.
Qed.

(** An issued slip, presented for its own directive and run inside its lifetime and unused,
    with a valid signature, verifies: the kernel's verify does not refuse what its issue made. *)
Theorem issued_slip_verifies : forall chain digest i idx subject stage key_id now ttl c t,
  issue chain digest i idx subject stage key_id now ttl = Some c -> t < now + ttl ->
  verify c (sc_directive c) (sc_run c) t true true = SlipOk.
Proof.
  intros chain digest i idx subject stage key_id now ttl c t H Ht. unfold issue in H.
  destruct (nth_error chain idx) as [d|]; [|discriminate].
  pose proof (issue_decided_requires_allow _ _ _ _ _ _ _ _ _ _ H)
    as [_ [_ [_ [_ [_ [_ [_ [_ [_ Hw]]]]]]]]].
  unfold issue_decided in H. destruct (GovernanceDecide.decide i); [|discriminate].
  destruct (_ && _); [|discriminate]. simpl in H.
  destruct (well_formed _); [|discriminate]. inversion H; subst; clear H.
  unfold verify. rewrite Hw. simpl. rewrite !String.eqb_refl. simpl.
  apply Nat.ltb_lt in Ht. rewrite Ht. reflexivity.
Qed.

(* ================================================================= *)
(* Presentation: what the performer's door hands the kernel          *)
(* (lane L2884, kernel-sole-decider:1 step 5)                        *)
(* ================================================================= *)

(** What the door presents: the slip its frame carries, or nothing. Until lane L2884 an absent
    slip never reached [verify]: the wire glue failed to decode it and answered "ERR", and the
    strict door refused an effect with no slip in its frame by its own hand-written test. Now both
    ask this function, so the refusal of an effect with no slip is the kernel's own answer. *)
Definition verify_presented (p : option Claims) (directive run : string) (now : nat)
    (sig_ok fresh : bool) : SlipVerdict :=
  match p with
  | None => SlipRefused SlipMalformed
  | Some c => verify c directive run now sig_ok fresh
  end.

(** Nothing presented is refused, whatever the signature and one-use answers say. *)
Theorem verify_presented_absent_refused : forall directive run now sig_ok fresh,
  verify_presented None directive run now sig_ok fresh = SlipRefused SlipMalformed.
Proof. reflexivity. Qed.

(** A presented slip is judged by [verify] itself: presentation adds no rule. *)
Theorem verify_presented_is_verify : forall c directive run now sig_ok fresh,
  verify_presented (Some c) directive run now sig_ok fresh = verify c directive run now sig_ok fresh.
Proof. reflexivity. Qed.

(** The door admits only a presented slip that [verify] admits. *)
Theorem verify_presented_ok_has_slip : forall p directive run now sig_ok fresh,
  verify_presented p directive run now sig_ok fresh = SlipOk ->
  exists c, p = Some c /\ verify c directive run now sig_ok fresh = SlipOk.
Proof.
  intros [c|] directive run now sig_ok fresh H; [exists c; split; auto | discriminate].
Qed.

(** THE DOOR'S SLIP THEOREM. Whatever the door presents, an admission means the kernel computed
    [Allow] over stage inputs that decided exactly the directive performed, and the slip carries
    their digest. *)
Theorem verify_presented_implies_decided : forall chain p directive run now sig_ok fresh,
  (forall c, p = Some c -> SignatureSound chain c sig_ok) ->
  verify_presented p directive run now sig_ok fresh = SlipOk ->
  exists digest i, GovernanceDecide.decide i = GovernanceDecide.Allow /\
    (exists c, p = Some c /\ sc_inputs_digest c = digest i) /\
    GovernanceDecide.di_directive i = directive.
Proof.
  intros chain p directive run now sig_ok fresh Hsound Hv.
  destruct (verify_presented_ok_has_slip _ _ _ _ _ _ Hv) as [c [Hp Hc]].
  destruct (verified_slip_implies_decided chain c directive run now sig_ok fresh (Hsound c Hp) Hc)
    as [digest [i [Hd [Hg Hdir]]]].
  exists digest, i. repeat split; auto. exists c. auto.
Qed.
