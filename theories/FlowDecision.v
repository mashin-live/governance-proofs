(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * FlowDecision: may labelled data reach this channel (IFC v1, GAP-7178)

    The information-flow gate's DECISION, on the runtime's string vocabulary. The interpreter's
    [check_flow/2] asks it for every governed directive: the directive's capability, its
    destination host, the label of the data reaching it, whether a [requires approval for] hold
    covers the capability, and the computer's flow policy (its low channels and its internal
    hosts). Before GAP-7178 this was the Elixir function [MashinCore.Governance.Flow.decide/5],
    beside the kernel; it is now extracted from this file into the Kore NIF
    ([flow_decide_nif]), and [Governance.Flow.decide/5] is the mirror the parity exam holds to it.

    What stays OUTSIDE, named: computing the label (the read-sets, the births, the propagation:
    [Governance.Flow]), resolving a call's remote host and channel (GAP-7180), reading the hold
    set, loading the policy, and lower-casing the host before it crosses (the wire carries the
    host as the caller normalised it). This file decides over what they hand in, the way the
    guardrail verdict decides over the detectors' findings.

    The decision (ADR 2026-06-24, point 3; the IFC build note 4.4):
    - an EMPTY label is never a flow ([flow_empty_label_ok]);
    - a channel is LOW when a low-channel entry subsumes the capability under the kernel's own
      hierarchy ([RuntimeVocab.subsumes], the one [Capabilities.subsumes?/2] mirrors), and the
      destination host is not one the policy names internal ([flow_internal_host_never_low]);
    - labelled data reaching a low channel with no hold is DENIED, and the denial names the
      channel entry that made it low ([flow_deny_iff], [flow_deny_names_low_channel]);
    - the same flow under a hold is DECLASSIFIED: the approval the hold asks for decides it, so
      declassification happens only under a hold ([flow_declassify_only_under_hold]).

    Relation to [NonInterference.v]: there, a flow event is a LEAK when it carries a high label to
    a low channel ([is_leak]) and the kernel admits a run whose every leak is declassified by a
    hold ([kernel_admits]). [flow_admits_iff_no_undeclassified_leak] is that admission condition
    for one directive on this vocabulary (high = a non-empty label, low = [low_channel], held =
    [covered]). It does not tie [NonInterference.v] to the interpreter; that is GAP-704, and
    non-interference is not claimed. *)

From Coq Require Import Bool List String.
From MashinGov Require RuntimeVocab.
Import ListNotations.
Open Scope string_scope.

(** The kernel's capability hierarchy: [p] grants [c] when they are equal or [c] is in [p]'s
    dotted or slashed subtree. *)
Definition flow_subsumes : string -> string -> bool := RuntimeVocab.RuntimeVocab.subsumes.

(** The verdict. [FDeny] names the low-channel entry the flow was judged low on. *)
Inductive FVerdict : Type :=
| FOk
| FDeclassify
| FDeny (channel : string).

(** The first low-channel entry, in the policy's order, that subsumes the capability. *)
Fixpoint find_channel (low : list string) (cap : string) : option string :=
  match low with
  | [] => None
  | c :: rest => if flow_subsumes c cap then Some c else find_channel rest cap
  end.

(** The destination host is one the policy names internal. A directive with no host is not. *)
Definition is_internal (internal : list string) (host : option string) : bool :=
  match host with
  | Some h => existsb (String.eqb h) internal
  | None => false
  end.

(** The low channel a directive leaves on, or [None]: its capability falls under a low-channel
    entry and its host is not internal. A directive with no capability is on no channel. *)
Definition low_channel (low internal : list string) (cap host : option string) : option string :=
  match cap with
  | None => None
  | Some c =>
      match find_channel low c with
      | None => None
      | Some ch => if is_internal internal host then None else Some ch
      end
  end.

(** THE FLOW DECISION. *)
Definition flow_decide (low internal : list string) (cap host : option string)
    (label : list string) (covered : bool) : FVerdict :=
  match label with
  | [] => FOk
  | _ :: _ =>
      match low_channel low internal cap host with
      | None => FOk
      | Some ch => if covered then FDeclassify else FDeny ch
      end
  end.

(* ================================================================== *)
(** ** Theorems *)
(* ================================================================== *)

(** Unlabelled data is never a flow: whatever the channel and the hold. *)
Theorem flow_empty_label_ok :
  forall low internal cap host covered,
    flow_decide low internal cap host [] covered = FOk.
Proof. reflexivity. Qed.

(** A directive on no low channel is never a flow. *)
Theorem flow_no_low_channel_ok :
  forall low internal cap host label covered,
    low_channel low internal cap host = None ->
    flow_decide low internal cap host label covered = FOk.
Proof.
  intros low internal cap host label covered H.
  destruct label as [| l rest]; [reflexivity |].
  simpl. rewrite H. reflexivity.
Qed.

(** An internal host is never a low channel. *)
Theorem flow_internal_host_never_low :
  forall low internal cap host,
    is_internal internal host = true ->
    low_channel low internal cap host = None.
Proof.
  intros low internal cap host H.
  unfold low_channel. destruct cap as [c |]; [| reflexivity].
  destruct (find_channel low c); [| reflexivity].
  rewrite H. reflexivity.
Qed.

(** So labelled data to an internal host is never refused or declassified. *)
Corollary flow_internal_host_ok :
  forall low internal cap host label covered,
    is_internal internal host = true ->
    flow_decide low internal cap host label covered = FOk.
Proof.
  intros. apply flow_no_low_channel_ok. apply flow_internal_host_never_low. assumption.
Qed.

(** A directive with no capability is on no channel. *)
Theorem flow_no_capability_ok :
  forall low internal host label covered,
    flow_decide low internal None host label covered = FOk.
Proof. intros. apply flow_no_low_channel_ok. reflexivity. Qed.

(** THE DENIAL, exactly: labelled data, a low channel, no hold. *)
Theorem flow_deny_iff :
  forall low internal cap host label covered ch,
    flow_decide low internal cap host label covered = FDeny ch <->
    label <> [] /\ low_channel low internal cap host = Some ch /\ covered = false.
Proof.
  intros low internal cap host label covered ch. split.
  - intro H. destruct label as [| l rest]; [discriminate H |].
    simpl in H. destruct (low_channel low internal cap host) as [ch' |] eqn:E;
      [| discriminate H].
    destruct covered; [discriminate H |].
    inversion H; subst. split; [discriminate | split; reflexivity].
  - intros [Hl [Hc Hcov]]. destruct label as [| l rest]; [contradiction Hl; reflexivity |].
    simpl. rewrite Hc, Hcov. reflexivity.
Qed.

(** Declassification happens only under a hold, and only for labelled data on a low channel. *)
Theorem flow_declassify_only_under_hold :
  forall low internal cap host label covered,
    flow_decide low internal cap host label covered = FDeclassify ->
    covered = true /\ label <> [] /\ exists ch, low_channel low internal cap host = Some ch.
Proof.
  intros low internal cap host label covered H.
  destruct label as [| l rest]; [discriminate H |].
  simpl in H. destruct (low_channel low internal cap host) as [ch |] eqn:E; [| discriminate H].
  destruct covered; [| discriminate H].
  split; [reflexivity |]. split; [discriminate | exists ch; reflexivity].
Qed.

(** A hold never yields a denial: under a hold, the approval decides. *)
Theorem flow_covered_never_denies :
  forall low internal cap host label ch,
    flow_decide low internal cap host label true <> FDeny ch.
Proof.
  intros low internal cap host label ch H.
  apply flow_deny_iff in H. destruct H as [_ [_ H]]. discriminate H.
Qed.

Lemma find_channel_sound :
  forall low cap ch, find_channel low cap = Some ch -> In ch low /\ flow_subsumes ch cap = true.
Proof.
  induction low as [| c rest IH]; intros cap ch H; [discriminate H |].
  simpl in H. destruct (flow_subsumes c cap) eqn:E.
  - inversion H; subst. split; [left; reflexivity | exact E].
  - destruct (IH cap ch H) as [Hin Hs]. split; [right; exact Hin | exact Hs].
Qed.

(** A denial names a channel entry of the policy, and that entry subsumes the directive's own
    capability: nothing is refused on a channel the policy did not name. *)
Theorem flow_deny_names_low_channel :
  forall low internal cap host label covered ch,
    flow_decide low internal cap host label covered = FDeny ch ->
    In ch low /\ exists c, cap = Some c /\ flow_subsumes ch c = true
                     /\ is_internal internal host = false.
Proof.
  intros low internal cap host label covered ch H.
  apply flow_deny_iff in H. destruct H as [_ [Hc _]].
  unfold low_channel in Hc. destruct cap as [c |]; [| discriminate Hc].
  destruct (find_channel low c) as [ch' |] eqn:E; [| discriminate Hc].
  destruct (is_internal internal host) eqn:I; [discriminate Hc |].
  inversion Hc; subst.
  destruct (find_channel_sound low c ch E) as [Hin Hs].
  split; [exact Hin |].
  exists c. split; [reflexivity |]. split; [exact Hs | first [reflexivity | exact I]].
Qed.

(** v1 is row-level: the decision reads only whether the label is empty, never which sources it
    names (the label is carried onto the record, not decided over). *)
Theorem flow_label_content_irrelevant :
  forall low internal cap host l1 l2 covered,
    l1 <> [] -> l2 <> [] ->
    flow_decide low internal cap host l1 covered = flow_decide low internal cap host l2 covered.
Proof.
  intros low internal cap host l1 l2 covered H1 H2.
  destruct l1 as [| a r1]; [contradiction H1; reflexivity |].
  destruct l2 as [| b r2]; [contradiction H2; reflexivity |].
  reflexivity.
Qed.

(** An empty low-channel list is a policy under which nothing is a flow. *)
Theorem flow_no_low_channels_ok :
  forall internal cap host label covered,
    flow_decide [] internal cap host label covered = FOk.
Proof.
  intros. apply flow_no_low_channel_ok. unfold low_channel.
  destruct cap; reflexivity.
Qed.

(** The admission condition of [NonInterference.kernel_admits], for one directive on this
    vocabulary: the flow is admitted (not denied) exactly when it is not a leak (high label to a
    low channel) or the leak is declassified by a hold. *)
Theorem flow_admits_iff_no_undeclassified_leak :
  forall low internal cap host label covered,
    (forall ch, flow_decide low internal cap host label covered <> FDeny ch) <->
    (label = [] \/ low_channel low internal cap host = None \/ covered = true).
Proof.
  intros low internal cap host label covered. split.
  - intro H. destruct label as [| l rest]; [left; reflexivity | right].
    destruct (low_channel low internal cap host) as [ch |] eqn:E; [| left; reflexivity].
    right. destruct covered; [reflexivity |].
    exfalso. apply (H ch). simpl. rewrite E. reflexivity.
  - intros Hcases ch Hd. apply flow_deny_iff in Hd. destruct Hd as [Hl [Hc Hcov]].
    destruct Hcases as [He | [Hn | Ht]].
    + contradiction.
    + rewrite Hn in Hc. discriminate Hc.
    + rewrite Ht in Hcov. discriminate Hcov.
Qed.

(** ** Witnesses (the default policy: low channel [network]; internal localhost, 127.0.0.1, ::1) *)

Definition default_low : list string := [ "network" ].
Definition default_internal : list string := [ "localhost"; "127.0.0.1"; "::1" ].

Example flow_witness_db_to_post_denied :
  flow_decide default_low default_internal (Some "network.http.post") (Some "x.example")
    [ "database.read" ] false = FDeny "network".
Proof. reflexivity. Qed.

Example flow_witness_db_to_post_held_declassified :
  flow_decide default_low default_internal (Some "network.http.post") (Some "x.example")
    [ "database.read" ] true = FDeclassify.
Proof. reflexivity. Qed.

Example flow_witness_loopback_ok :
  flow_decide default_low default_internal (Some "network.http.post") (Some "127.0.0.1")
    [ "database.read" ] false = FOk.
Proof. reflexivity. Qed.

Example flow_witness_remote_call_denied :
  flow_decide default_low default_internal (Some "network.kortex.call") (Some "peer.example")
    [ "database.read" ] false = FDeny "network".
Proof. reflexivity. Qed.

Example flow_witness_model_ok :
  flow_decide default_low default_internal (Some "model") None [ "database.read" ] false = FOk.
Proof. reflexivity. Qed.

Example flow_witness_prefix_is_not_a_child :
  flow_decide default_low default_internal (Some "networkx") (Some "x.example")
    [ "database.read" ] false = FOk.
Proof. reflexivity. Qed.
