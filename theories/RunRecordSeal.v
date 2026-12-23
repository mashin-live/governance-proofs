(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * RunRecordSeal: which record of a run is a complete record (Inv 0), and the one run that never started

    GAP-8014, founder ruling [queued-cancel-record:1] (a), 2026-10-28: "the verifier accepts
    exactly the record of a run cancelled before it started: no ExecStart, exactly one
    run_disposition.cancel decision naming who cancelled, the row pending to cancelled, nothing
    else; any other decision-only record stays incomplete; the open verifier, the Rust/WASM
    verifier and the Rocq record model agree".

    Inv 0 says every EXECUTION has an ExecStart and an ExecEnd. A run a person stopped while it
    was still queued never executed: no step ran, no effect was asked for, nothing opened. The
    one thing that happened is the person's decision to cancel it, and Inv 4 requires that
    decision to be recorded naming who made it. So the record of such a run is that decision and
    nothing else, and the run's row says it went from pending to cancelled without ever
    starting.

    This module is the record model the three verifiers are held to:

    - [bracketed]: the seal every execution owes. Only edge roots (a door's [SurfaceAccess], a
      door or perception admission) come before the [ExecStart]; the [ExecStart] is there; the
      last event is the [ExecEnd]. Exactly what [BehavioralLedgerVerifier]'s persisted and
      exported seals check.
    - [never_started_cancel]: the explicit clause the ruling adds. The record is ONE decision at
      stage [run_disposition] with policy ref [run_disposition.cancel], an allow, naming a
      non-empty canceller; the row is cancelled and was never started.
    - [sealed]: the law, the disjunction of the two. [seal_ok] is its checker, proved sound and
      complete ([seal_ok_iff]).

    What is proved besides: the new clause accepts nothing else that lacks an [ExecStart]
    ([no_exec_start_accepted_iff_cancel]); every fault the ruling names stays refused (two
    decisions, a step row beside the decision, a decision at another stage or with another
    ref, a deny, an unnamed canceller, a row that is not cancelled, a row that started); and on
    every record that has an [ExecStart] the law is exactly the old bracket law
    ([with_exec_start_law_unchanged]), so nothing bracketed is accepted that was refused
    before. Accepting the record keeps Inv 4: the accepted record names who cancelled
    ([accepted_cancel_names_canceller]).

    Dependencies: the Coq standard library only. Nothing here is extracted; the verifiers are
    held to the same case table by execution (gap_8014_queued_cancel_record_test in the
    Elixir tree, the [never_started_cancel] tests of tools/ledger-verifier). *)

From Coq Require Import Bool List String.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(* ================================================================= *)
(* The record                                                         *)
(* ================================================================= *)

(** One event of a run's hash-chained record, projected to what the seal reads. *)
Inductive Ev : Type :=
| EExecStart
| EExecEnd
(** A door's [SurfaceAccess], or an admission at a door or perception stage: the edge roots
    the seal accepts in front of [ExecStart] (GAP-4489, GAP-7460). *)
| EEdgeRoot
(** A governance decision: its stage, its policy ref, whether it allowed, and who it names. *)
| EDecision (stage : string) (ref : string) (allow : bool) (actor : option string)
(** Any other chained row: a step's start or end, an effect, a frame, a dispatch intent. *)
| EOther (kind : string).

(** The run row's state, as the run state machine records it. *)
Inductive RowState : Type :=
| RPending | RRunning | RWaiting | RCompleted | RFailed | RCancelled | RInterrupted.

(** A run's record: its chain in event order, and the facts of its row the seal reads. *)
Record RunRecord : Type := mkRecord {
  rr_events : list Ev;
  rr_row : RowState;
  (** The row's [started_at] is set: the run was started ([Run]'s [:start] transitions). *)
  rr_started : bool
}.

(* ================================================================= *)
(* The two shapes and the law                                         *)
(* ================================================================= *)

Definition is_exec_start (e : Ev) : bool :=
  match e with EExecStart => true | _ => false end.

Definition is_exec_end (e : Ev) : bool :=
  match e with EExecEnd => true | _ => false end.

Definition is_edge_root (e : Ev) : bool :=
  match e with EEdgeRoot => true | _ => false end.

(** The bracket every execution owes (Inv 0): edge roots only before the [ExecStart], the
    [ExecStart] present, the [ExecEnd] last. *)
Definition bracketed (evs : list Ev) : Prop :=
  exists pre post,
    evs = pre ++ EExecStart :: post /\
    Forall (fun e => is_edge_root e = true) pre /\
    last (EExecStart :: post) EExecStart = EExecEnd.

Definition cancel_stage : string := "run_disposition".
Definition cancel_ref : string := "run_disposition.cancel".

(** The record of a run cancelled before it started: one allow at [run_disposition.cancel]
    naming a non-empty canceller, nothing else, and the row pending to cancelled (cancelled,
    never started). *)
Definition never_started_cancel (r : RunRecord) : Prop :=
  exists who,
    who <> "" /\
    rr_events r = [EDecision cancel_stage cancel_ref true (Some who)] /\
    rr_row r = RCancelled /\
    rr_started r = false.

(** The law. *)
Definition sealed (r : RunRecord) : Prop :=
  bracketed (rr_events r) \/ never_started_cancel r.

(* ================================================================= *)
(* The checker                                                        *)
(* ================================================================= *)

Fixpoint bracket_ok (evs : list Ev) : bool :=
  match evs with
  | [] => false
  | EExecStart :: post => is_exec_end (last (EExecStart :: post) EExecStart)
  | EEdgeRoot :: rest => bracket_ok rest
  | _ :: _ => false
  end.

Definition row_state_eqb (a b : RowState) : bool :=
  match a, b with
  | RPending, RPending | RRunning, RRunning | RWaiting, RWaiting | RCompleted, RCompleted
  | RFailed, RFailed | RCancelled, RCancelled | RInterrupted, RInterrupted => true
  | _, _ => false
  end.

Definition cancel_ok (r : RunRecord) : bool :=
  match rr_events r with
  | [EDecision st ref true (Some who)] =>
      String.eqb st cancel_stage && String.eqb ref cancel_ref &&
      negb (String.eqb who "") &&
      row_state_eqb (rr_row r) RCancelled && negb (rr_started r)
  | _ => false
  end.

Definition seal_ok (r : RunRecord) : bool := bracket_ok (rr_events r) || cancel_ok r.

(* ================================================================= *)
(* Soundness and completeness                                         *)
(* ================================================================= *)

Lemma row_state_eqb_eq : forall a b, row_state_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; intro H; congruence. Qed.

Lemma is_exec_end_eq : forall e, is_exec_end e = true <-> e = EExecEnd.
Proof. destruct e; simpl; split; intro H; congruence. Qed.

Lemma bracket_ok_iff : forall evs, bracket_ok evs = true <-> bracketed evs.
Proof.
  induction evs as [| e rest IH].
  - simpl. split; [discriminate |].
    intros [pre [post [Heq _]]]. destruct pre; discriminate.
  - destruct e; simpl.
    + split.
      * intro H. exists [], rest. repeat split; auto.
        apply is_exec_end_eq. exact H.
      * intros [pre [post [Heq [Hpre Hlast]]]].
        destruct pre as [| p pre'].
        -- simpl in Heq. injection Heq as Hrest. subst rest.
           apply is_exec_end_eq. exact Hlast.
        -- simpl in Heq. injection Heq as Hp _. subst p.
           inversion Hpre; subst. discriminate.
    + split; [discriminate |].
      intros [pre [post [Heq [Hpre _]]]].
      destruct pre as [| p pre']; simpl in Heq; injection Heq as Hp _; [discriminate |].
      subst p. inversion Hpre; subst. discriminate.
    + rewrite IH. split.
      * intros [pre [post [Heq [Hpre Hlast]]]].
        exists (EEdgeRoot :: pre), post. repeat split.
        -- simpl. rewrite Heq. reflexivity.
        -- constructor; auto.
        -- exact Hlast.
      * intros [pre [post [Heq [Hpre Hlast]]]].
        destruct pre as [| p pre'].
        -- simpl in Heq. discriminate.
        -- simpl in Heq. injection Heq as _ Hrest.
           inversion Hpre; subst.
           exists pre', post. repeat split; auto.
    + split; [discriminate |].
      intros [pre [post [Heq [Hpre _]]]].
      destruct pre as [| p pre']; simpl in Heq; injection Heq as Hp _; [discriminate |].
      subst p. inversion Hpre; subst. discriminate.
    + split; [discriminate |].
      intros [pre [post [Heq [Hpre _]]]].
      destruct pre as [| p pre']; simpl in Heq; injection Heq as Hp _; [discriminate |].
      subst p. inversion Hpre; subst. discriminate.
Qed.

Lemma cancel_ok_iff : forall r, cancel_ok r = true <-> never_started_cancel r.
Proof.
  intros [evs row started]. unfold cancel_ok, never_started_cancel. simpl.
  split.
  - intro H.
    destruct evs as [| e [| e2 rest]]; [discriminate H | |
      destruct e as [| | | st ref allow actor | k]; try discriminate H;
      destruct allow; try discriminate H; destruct actor; discriminate H].
    destruct e; try discriminate H.
    destruct allow; try discriminate H.
    destruct actor as [who |]; try discriminate H.
    apply andb_prop in H. destruct H as [H Hstarted].
    apply andb_prop in H. destruct H as [H Hrow].
    apply andb_prop in H. destruct H as [H Hwho].
    apply andb_prop in H. destruct H as [Hst Href].
    apply String.eqb_eq in Hst. apply String.eqb_eq in Href.
    apply negb_true_iff in Hwho. apply row_state_eqb_eq in Hrow.
    apply negb_true_iff in Hstarted. subst.
    exists who. repeat split; auto.
    intro Hw. subst who. discriminate Hwho.
  - intros [who [Hwho [Hev [Hrow Hst]]]]. subst. simpl.
    destruct (String.eqb who "") eqn:Hw.
    + apply String.eqb_eq in Hw. contradiction.
    + reflexivity.
Qed.

(** The checker decides the law exactly. *)
Theorem seal_ok_iff : forall r, seal_ok r = true <-> sealed r.
Proof.
  intro r. unfold seal_ok, sealed. rewrite orb_true_iff.
  rewrite bracket_ok_iff, cancel_ok_iff. reflexivity.
Qed.

(* ================================================================= *)
(* The new clause, exactly                                            *)
(* ================================================================= *)

Lemma bracketed_has_exec_start : forall evs, bracketed evs -> In EExecStart evs.
Proof.
  intros evs [pre [post [Heq _]]]. subst evs.
  apply in_or_app. right. left. reflexivity.
Qed.

(** A record with no [ExecStart] is accepted exactly when it is the never-started cancel. *)
Theorem no_exec_start_accepted_iff_cancel :
  forall r, ~ In EExecStart (rr_events r) -> (sealed r <-> never_started_cancel r).
Proof.
  intros r Hno. unfold sealed. split.
  - intros [Hb | Hc]; [| exact Hc].
    exfalso. apply Hno. apply bracketed_has_exec_start. exact Hb.
  - intro Hc. right. exact Hc.
Qed.

(** The clause never touches a record that has an [ExecStart]: there the law is the old bracket
    law, so nothing bracketed is accepted that was refused before. *)
Theorem with_exec_start_law_unchanged :
  forall r, In EExecStart (rr_events r) -> (sealed r <-> bracketed (rr_events r)).
Proof.
  intros r Hin. unfold sealed. split.
  - intros [Hb | [who [_ [Hev _]]]]; [exact Hb |].
    rewrite Hev in Hin. destruct Hin as [H | H]; [discriminate | contradiction].
  - intro Hb. left. exact Hb.
Qed.

(** Accepting the record keeps Inv 4: it holds the decision, and the decision names who. *)
Theorem accepted_cancel_names_canceller :
  forall r, ~ In EExecStart (rr_events r) -> sealed r ->
    exists who, who <> "" /\ In (EDecision cancel_stage cancel_ref true (Some who)) (rr_events r).
Proof.
  intros r Hno Hs. apply (no_exec_start_accepted_iff_cancel r Hno) in Hs.
  destruct Hs as [who [Hw [Hev _]]]. exists who. split; [exact Hw |].
  rewrite Hev. left. reflexivity.
Qed.

(** The accepted record is ONE event. *)
Theorem accepted_cancel_is_one_event :
  forall r, never_started_cancel r -> List.length (rr_events r) = 1.
Proof. intros r [who [_ [Hev _]]]. rewrite Hev. reflexivity. Qed.

(* ================================================================= *)
(* Every other decision-only record stays incomplete                  *)
(* ================================================================= *)

(** Two or more events and no [ExecStart]: refused, whatever they are (two decisions, the
    decision and a step row, the decision and a frame). *)
Theorem no_exec_start_two_or_more_refused :
  forall r e1 e2 rest,
    rr_events r = e1 :: e2 :: rest -> ~ In EExecStart (rr_events r) -> ~ sealed r.
Proof.
  intros r e1 e2 rest Hev Hno Hs.
  apply (no_exec_start_accepted_iff_cancel r Hno) in Hs.
  destruct Hs as [who [_ [Hev' _]]]. rewrite Hev in Hev'. discriminate.
Qed.

(** Two cancel decisions, both naming the canceller: refused. *)
Corollary two_cancel_decisions_refused :
  forall who row started,
    ~ sealed (mkRecord [EDecision cancel_stage cancel_ref true (Some who);
                        EDecision cancel_stage cancel_ref true (Some who)] row started).
Proof.
  intros. eapply no_exec_start_two_or_more_refused; [reflexivity |].
  simpl. intros [Hi1 | [Hi2 | Hi3]]; [discriminate | discriminate | contradiction].
Qed.

(** The cancel decision with a step row beside it: refused. *)
Corollary cancel_with_step_row_refused :
  forall who kind row started,
    ~ sealed (mkRecord [EDecision cancel_stage cancel_ref true (Some who); EOther kind]
                       row started).
Proof.
  intros. eapply no_exec_start_two_or_more_refused; [reflexivity |].
  simpl. intros [Hi1 | [Hi2 | Hi3]]; [discriminate | discriminate | contradiction].
Qed.

(** The one decision, the row not cancelled: refused. *)
Corollary cancel_row_not_cancelled_refused :
  forall who row started,
    row <> RCancelled ->
    ~ sealed (mkRecord [EDecision cancel_stage cancel_ref true (Some who)] row started).
Proof.
  intros who row started Hrow Hs.
  apply no_exec_start_accepted_iff_cancel in Hs.
  - destruct Hs as [_ [_ [_ [Hr _]]]]. simpl in Hr. contradiction.
  - simpl. intros [Hi1 | Hi2]; [discriminate | contradiction].
Qed.

(** The one decision, the row cancelled but started: refused (it was not pending). *)
Corollary cancel_row_started_refused :
  forall who row,
    ~ sealed (mkRecord [EDecision cancel_stage cancel_ref true (Some who)] row true).
Proof.
  intros who row Hs.
  apply no_exec_start_accepted_iff_cancel in Hs.
  - destruct Hs as [_ [_ [_ [_ Hst]]]]. simpl in Hst. discriminate.
  - simpl. intros [Hi1 | Hi2]; [discriminate | contradiction].
Qed.

(** The one decision naming nobody: refused (Inv 4 asks who cancelled). *)
Corollary cancel_unnamed_refused :
  forall row started,
    ~ sealed (mkRecord [EDecision cancel_stage cancel_ref true None] row started)
    /\ ~ sealed (mkRecord [EDecision cancel_stage cancel_ref true (Some "")] row started).
Proof.
  intros row started. split; intro Hs;
    (apply no_exec_start_accepted_iff_cancel in Hs;
     [ destruct Hs as [w [Hw [Hev _]]]; simpl in Hev; injection Hev as Hw'; try congruence
     | simpl; intros [Hi1 | Hi2]; [discriminate | contradiction] ]).
Qed.

(** One decision at any other stage, under any other ref, or a deny: refused. *)
Corollary other_single_decision_refused :
  forall st ref allow actor row started,
    (st <> cancel_stage \/ ref <> cancel_ref \/ allow = false) ->
    ~ sealed (mkRecord [EDecision st ref allow actor] row started).
Proof.
  intros st ref allow actor row started Hdiff Hs.
  apply no_exec_start_accepted_iff_cancel in Hs.
  - destruct Hs as [w [_ [Hev _]]]. simpl in Hev. injection Hev as Hst Href Hal _.
    destruct Hdiff as [H | [H | H]]; congruence.
  - simpl. intros [Hi1 | Hi2]; [discriminate | contradiction].
Qed.

(** The empty record: refused (a run with no record at all has not recorded its cancel). *)
Corollary empty_record_refused : forall row started, ~ sealed (mkRecord [] row started).
Proof.
  intros row started Hs. apply no_exec_start_accepted_iff_cancel in Hs.
  - destruct Hs as [w [_ [Hev _]]]. discriminate.
  - simpl. auto.
Qed.

(* ================================================================= *)
(* The case table the verifiers are held to                           *)
(* ================================================================= *)

(** The executed cases of gap_8014_queued_cancel_record_test and the open verifier's tests, in
    the model's terms. Each is decided by the checker, so the table is computed, not asserted. *)
Example case_queued_cancel_accepted :
  seal_ok (mkRecord [EDecision cancel_stage cancel_ref true (Some "usr_1")] RCancelled false)
  = true.
Proof. reflexivity. Qed.

Example case_two_decisions_refused :
  seal_ok (mkRecord [EDecision cancel_stage cancel_ref true (Some "usr_1");
                     EDecision cancel_stage cancel_ref true (Some "usr_1")] RCancelled false)
  = false.
Proof. reflexivity. Qed.

Example case_step_row_refused :
  seal_ok (mkRecord [EDecision cancel_stage cancel_ref true (Some "usr_1"); EOther "StepStart"]
                    RCancelled false)
  = false.
Proof. reflexivity. Qed.

Example case_row_not_cancelled_refused :
  seal_ok (mkRecord [EDecision cancel_stage cancel_ref true (Some "usr_1")] RPending false)
  = false.
Proof. reflexivity. Qed.

Example case_bracketed_cancel_accepted :
  seal_ok (mkRecord [EExecStart; EDecision cancel_stage cancel_ref true (Some "usr_1"); EExecEnd]
                    RCancelled true)
  = true.
Proof. reflexivity. Qed.

Example case_decision_before_exec_start_refused :
  seal_ok (mkRecord [EDecision cancel_stage cancel_ref true (Some "usr_1"); EExecStart; EExecEnd]
                    RCancelled true)
  = false.
Proof. reflexivity. Qed.
