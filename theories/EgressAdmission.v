(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * EgressAdmission: may an outbound request reach this host, and may it go now (GAP-6534 item 3)

    Two decisions about an effect leaving the computer, kept apart because the code keeps them
    apart: WHERE it may go ([egress_admit]) and HOW OFTEN ([rate_admit]).

    ** Where: [egress_admit]

    One host wall: the patterns a declaration ALLOWS, the patterns it DENIES, and the host(s)
    the request reaches. It is the host arm of [MashinCore.Lang.CapabilityConstraints.check/4]
    (every composition-wall layer an http directive passes) and the decision the workspace
    egress proxy makes per guest connection ([MashinCore.Security.KernelSandbox.Egress.decide/2],
    whose three modes are three pattern lists).

    A pattern is a literal host, a wildcard ([*.stripe.com] covers [api.stripe.com] and
    [stripe.com]), or one of the four grant words: [to any] (every ORDINARY host and every host
    on a private network), [to loopback] (only the computer's own addresses), [to private] (only
    the private networks behind the computer: RFC 1918, the shared address space and the IPv6
    unique-local range) and [to caller] (no opinion of its own: every host that is not
    link-local). What KIND of address a host is (ordinary, loopback, link-local / cloud
    metadata, private) is decided outside, by the range-aware classifier, and crosses as an
    input bit, like a guardrail detector's finding: the kernel decides what the class MEANS.

    [to any] keeps covering private hosts (ruling [remote-egress-posture:1], GAP-7200): before
    the private class existed a private literal classified as ordinary, so [to any] reached it,
    and on one person's own computer the ruling leaves that reach as it was. Where it must not
    reach (a computer serving remote callers), the posture rule refuses a private host before
    this wall is asked unless the machine declared [to private] and its owner granted it. What
    this file keeps apart is the computer's OWN addresses: [to any] never covers them, and
    [to private] covers nothing but the private class ([egress_any_covers_iff],
    [egress_private_covers_iff], [egress_private_not_loopback]). Link-local is structurally unreachable (ruling [loopback-radius-posture:1]): no
    pattern covers it, and a request that names it is refused before anything else is read.

    Deny wins. A wall with no patterns at all is no wall. A wall that has patterns, asked about
    a request whose host could not be read, refuses.

    ** How often: [rate_admit]

    The count is this request's own place in the current window, as the atomic counter that
    admitted it returned it; the limits are every rate that applies (the service's declared rate,
    the machine's, the deployment's per-tenant rate). The tightest one decides, and no limit
    declared means no limit. The counter, the window and the clock stay outside: this file
    decides over the number they hand in.

    [nat] extracts to OCaml [int64] (Extraction.v, "One realizer for nat"); a count or limit at
    or past 2^63 is outside the proof and the native boundary refuses it (ERR, which Kore maps to
    deny). *)

From Coq Require Import Bool List String Arith Lia.
Import ListNotations.
Open Scope string_scope.

(** ** Where *)

Inductive HostClass : Type := HOrdinary | HLoopback | HLinkLocal | HPrivate.

Inductive Pattern : Type :=
| PExact (host : string)      (* a literal host, lower-cased by the caller *)
| PWild (domain : string)     (* "*.<domain>": the domain itself and every name under it *)
| PAny                        (* to any *)
| PLoopback                   (* to loopback *)
| PCaller                     (* to caller *)
| PPrivate.                   (* to private *)

Inductive EVerdict : Type :=
| EAllow
| EDenyLinkLocal   (* a link-local / metadata host: never reachable *)
| EDenyBlank       (* a wall with patterns, and no host could be read from the request *)
| EDenyListed      (* a deny pattern covers the host *)
| EDenyUnlisted.   (* an allow list exists and no pattern on it covers the host *)

(** [s] ends with [suf]. *)
Fixpoint ends_with (suf s : string) : bool :=
  if String.eqb suf s then true
  else match s with
       | EmptyString => false
       | String _ rest => ends_with suf rest
       end.

Definition is_link_local (c : HostClass) : bool :=
  match c with HLinkLocal => true | _ => false end.

Definition covers (p : Pattern) (h : string) (c : HostClass) : bool :=
  match c with
  | HLinkLocal => false
  | _ =>
      match p with
      | PExact x => String.eqb x h
      | PWild d => String.eqb d h || ends_with ("." ++ d) h
      | PAny => match c with HOrdinary | HPrivate => true | _ => false end
      | PLoopback => match c with HLoopback => true | _ => false end
      | PCaller => true
      | PPrivate => match c with HPrivate => true | _ => false end
      end
  end.

Definition covered_by (ps : list Pattern) (v : string * HostClass) : bool :=
  existsb (fun p => covers p (fst v) (snd v)) ps.

(** Every host the request reaches must pass; the first rule that refuses names the refusal, in
    the order the wall reads them: link-local, then no wall, then no host, then deny, then the
    allow list. *)
Definition egress_admit (allow deny : list Pattern) (vs : list (string * HostClass)) : EVerdict :=
  if existsb (fun v => is_link_local (snd v)) vs then EDenyLinkLocal
  else match allow, deny with
       | [], [] => EAllow
       | _, _ =>
           match vs with
           | [] => EDenyBlank
           | _ =>
               if existsb (covered_by deny) vs then EDenyListed
               else match allow with
                    | [] => EAllow
                    | _ => if forallb (covered_by allow) vs then EAllow else EDenyUnlisted
                    end
           end
       end.

(** ** How often *)

Inductive RVerdict : Type := RAllow | RDeny.

Definition rate_admit (count : nat) (limits : list nat) : RVerdict :=
  if forallb (fun l => Nat.leb count l) limits then RAllow else RDeny.

(** ** Theorems: where *)

Lemma ends_with_spec : forall suf s,
  ends_with suf s = true <-> exists pre, s = pre ++ suf.
Proof.
  intros suf s. induction s as [|a s IH]; simpl.
  - destruct (String.eqb suf "") eqn:E; split; intro H.
    + apply String.eqb_eq in E. subst. exists "". reflexivity.
    + reflexivity.
    + discriminate.
    + destruct H as [pre Hpre]. destruct pre; simpl in Hpre.
      * subst. rewrite String.eqb_refl in E. discriminate.
      * discriminate.
  - destruct (String.eqb suf (String a s)) eqn:E; split; intro H.
    + apply String.eqb_eq in E. subst. exists "". reflexivity.
    + reflexivity.
    + apply IH in H. destruct H as [pre Hpre]. exists (String a pre). simpl. rewrite Hpre. reflexivity.
    + destruct H as [pre Hpre]. destruct pre as [|b pre]; simpl in Hpre.
      * subst. rewrite String.eqb_refl in E. discriminate.
      * inversion Hpre; subst. apply IH. exists pre. reflexivity.
Qed.

(** A wildcard covers exactly its domain and the names under it. *)
Theorem egress_wild_covers_iff : forall d h c,
  covers (PWild d) h c = true <->
  c <> HLinkLocal /\ (h = d \/ exists pre, h = pre ++ ("." ++ d)).
Proof.
  intros d h c. unfold covers. destruct c.
  1,2,4: rewrite Bool.orb_true_iff, String.eqb_eq, ends_with_spec; split;
       [intros H; split; [discriminate| destruct H as [H|H]; [left; symmetry; exact H| right; exact H]]
       |intros [_ [H|H]]; [left; symmetry; exact H| right; exact H]].
  split; [discriminate| intros [H _]; exfalso; apply H; reflexivity].
Qed.

(** Link-local is never reachable: no wall, no pattern, no grant word admits it. *)
Theorem egress_link_local_denies : forall allow deny vs,
  existsb (fun v => is_link_local (snd v)) vs = true ->
  egress_admit allow deny vs = EDenyLinkLocal.
Proof. intros allow deny vs H. unfold egress_admit. rewrite H. reflexivity. Qed.

Theorem egress_link_local_never_covered : forall p h, covers p h HLinkLocal = false.
Proof. reflexivity. Qed.

(** [to any] is every ORDINARY host and every PRIVATE-network host: never the computer's own
    addresses, never metadata. Private stays covered on purpose (see the header). *)
Theorem egress_any_covers_iff : forall h c,
  covers PAny h c = true <-> c = HOrdinary \/ c = HPrivate.
Proof.
  intros h c. destruct c; simpl; split; intro H;
    try (left; reflexivity); try (right; reflexivity); try reflexivity;
    try discriminate; destruct H; discriminate.
Qed.

(** [to any] never reaches the computer's own addresses. *)
Theorem egress_any_never_loopback : forall h, covers PAny h HLoopback = false.
Proof. reflexivity. Qed.

(** [to private] is exactly the private networks behind the computer. *)
Theorem egress_private_covers_iff : forall h c, covers PPrivate h c = true <-> c = HPrivate.
Proof. intros h c. destruct c; simpl; split; intro H; congruence. Qed.

(** The two grant words for the computer's surroundings are distinct classes: [to private]
    never reaches the computer itself, and [to loopback] never reaches a private network. *)
Theorem egress_private_not_loopback : forall h,
  covers PPrivate h HLoopback = false /\ covers PLoopback h HPrivate = false.
Proof. intros h. split; reflexivity. Qed.

(** A wall with patterns refuses a request whose host could not be read. *)
Theorem egress_blank_denies : forall allow deny,
  (allow <> [] \/ deny <> []) -> egress_admit allow deny [] = EDenyBlank.
Proof.
  intros allow deny H. unfold egress_admit. simpl.
  destruct allow, deny; try reflexivity. destruct H as [H|H]; exfalso; apply H; reflexivity.
Qed.

(** Deny wins: a host a deny pattern covers is never admitted, whatever the allow list says. *)
Theorem egress_deny_wins : forall allow deny vs v,
  In v vs -> covered_by deny v = true -> egress_admit allow deny vs <> EAllow.
Proof.
  intros allow deny vs v Hin Hcov. unfold egress_admit.
  destruct (existsb (fun v => is_link_local (snd v)) vs); [discriminate|].
  assert (Hd : deny <> []) by (intro E; subst; discriminate).
  assert (Hex : existsb (covered_by deny) vs = true) by (apply existsb_exists; eauto).
  destruct allow, deny; try (exfalso; apply Hd; reflexivity);
    (destruct vs; [destruct Hin|]); rewrite Hex; discriminate.
Qed.

(** No amplification: an admitted request reaches only hosts its wall named. Either the wall is
    empty, or no host is link-local or denied, and (when there is an allow list) every host is
    covered by it. *)
Theorem egress_allow_implies_declared : forall allow deny vs,
  egress_admit allow deny vs = EAllow ->
  forallb (fun v => negb (is_link_local (snd v))) vs = true /\
  ((allow = [] /\ deny = []) \/
   (vs <> [] /\ existsb (covered_by deny) vs = false /\
    (allow = [] \/ forallb (covered_by allow) vs = true))).
Proof.
  intros allow deny vs H. unfold egress_admit in H.
  destruct (existsb (fun v => is_link_local (snd v)) vs) eqn:LL; [discriminate|].
  split.
  - apply forallb_forall. intros v Hv. destruct (is_link_local (snd v)) eqn:E; [|reflexivity].
    exfalso. assert (existsb (fun v => is_link_local (snd v)) vs = true)
      by (apply existsb_exists; eauto). congruence.
  - destruct allow as [|a al]; destruct deny as [|d dl].
    + left. split; reflexivity.
    + right. destruct vs as [|v vs]; [discriminate|].
      destruct (existsb (covered_by (d :: dl)) (v :: vs)) eqn:D; [discriminate|].
      split; [discriminate|]. split; [reflexivity|]. left; reflexivity.
    + right. destruct vs as [|v vs]; [discriminate|].
      destruct (existsb (covered_by []) (v :: vs)) eqn:D; [discriminate|].
      split; [discriminate|]. split; [reflexivity|]. right.
      destruct (forallb (covered_by (a :: al)) (v :: vs)); [reflexivity|discriminate].
    + right. destruct vs as [|v vs]; [discriminate|].
      destruct (existsb (covered_by (d :: dl)) (v :: vs)) eqn:D; [discriminate|].
      split; [discriminate|]. split; [reflexivity|]. right.
      destruct (forallb (covered_by (a :: al)) (v :: vs)); [reflexivity|discriminate].
Qed.

(** A wall with no patterns is no wall: every host that is not link-local passes. *)
Theorem egress_unconstrained_allows : forall vs,
  existsb (fun v => is_link_local (snd v)) vs = false -> egress_admit [] [] vs = EAllow.
Proof. intros vs H. unfold egress_admit. rewrite H. reflexivity. Qed.

(** Adding a deny pattern never admits what was refused. *)
Theorem egress_more_deny_narrows : forall allow deny p vs,
  egress_admit allow (p :: deny) vs = EAllow -> egress_admit allow deny vs = EAllow.
Proof.
  intros allow deny p vs H. unfold egress_admit in *.
  destruct (existsb (fun v => is_link_local (snd v)) vs) eqn:LL; [discriminate|].
  destruct vs as [|v vs].
  - destruct allow; discriminate.
  - destruct (existsb (covered_by (p :: deny)) (v :: vs)) eqn:D.
    + destruct allow; discriminate.
    + assert (Dn : existsb (covered_by deny) (v :: vs) = false).
      { apply Bool.not_true_iff_false. intro Hc. apply existsb_exists in Hc.
        destruct Hc as [w [Hw Hcw]].
        assert (existsb (covered_by (p :: deny)) (v :: vs) = true).
        { apply existsb_exists. exists w. split; [exact Hw|].
          unfold covered_by in *. simpl. rewrite Hcw. apply Bool.orb_true_r. }
        congruence. }
      destruct allow, deny; try reflexivity; rewrite Dn; exact H.
Qed.

(** ** Theorems: how often *)

Theorem rate_admit_iff : forall count limits,
  rate_admit count limits = RAllow <-> forall l, In l limits -> count <= l.
Proof.
  intros count limits. unfold rate_admit. split; intro H.
  - destruct (forallb (fun l => Nat.leb count l) limits) eqn:E; [|discriminate].
    intros l Hl. rewrite forallb_forall in E. apply Nat.leb_le. auto.
  - assert (E : forallb (fun l => Nat.leb count l) limits = true)
      by (apply forallb_forall; intros l Hl; apply Nat.leb_le; auto).
    rewrite E. reflexivity.
Qed.

(** No limit declared, no limit. *)
Theorem rate_no_limit_allows : forall count, rate_admit count [] = RAllow.
Proof. reflexivity. Qed.

(** Composition never widens: a further limit (a machine's rate under a service's, a tenant's
    under both) can only refuse more. *)
Theorem rate_more_limits_narrow : forall count l limits,
  rate_admit count (l :: limits) = RAllow -> rate_admit count limits = RAllow.
Proof.
  intros count l limits H. apply rate_admit_iff. intros m Hm.
  apply (proj1 (rate_admit_iff count (l :: limits)) H). right. exact Hm.
Qed.

(** Within a window the count only grows, so once refused, refused until the window turns. *)
Theorem rate_denied_stays_denied : forall count count' limits,
  rate_admit count limits = RDeny -> count <= count' -> rate_admit count' limits = RDeny.
Proof.
  intros count count' limits H Hle. unfold rate_admit in *.
  destruct (forallb (fun l => Nat.leb count l) limits) eqn:E; [discriminate|].
  destruct (forallb (fun l => Nat.leb count' l) limits) eqn:E'; [|reflexivity].
  exfalso. rewrite forallb_forall in E'.
  assert (forallb (fun l => Nat.leb count l) limits = true).
  { apply forallb_forall. intros l Hl. specialize (E' l Hl). apply Nat.leb_le in E'.
    apply Nat.leb_le. lia. }
  congruence.
Qed.

(** A limit of zero admits nothing: the first request of a window is count 1. *)
Theorem rate_zero_limit_denies : forall count limits,
  1 <= count -> In 0 limits -> rate_admit count limits = RDeny.
Proof.
  intros count limits Hc Hin. destruct (rate_admit count limits) eqn:E; [|reflexivity].
  apply rate_admit_iff with (l := 0) in E; [lia|exact Hin].
Qed.
