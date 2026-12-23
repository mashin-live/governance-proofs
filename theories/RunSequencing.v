(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * RunSequencing: the run semantics of the engine's step sequencing, and its checker

    GAP-7821 (rung 1 of docs/plans/2026-10-25_ENGINE_AND_EVALUATOR_PROOF_PLAN.md). Values are
    certified where a machine computes them and every effect is decided by the extracted kernel.
    WHICH step runs WHEN (data dependencies, [together], [for each], [decide], [on failure],
    flow transfers, calls, [wait for] and resume) is the Elixir engine. This file states what a
    run of a plan is ALLOWED to look like, as laws over the run's own record, and defines the
    checker [valid_run] that the runtime runs at every ExecEnd and the open verifier runs
    offline. The checker is proved SOUND and COMPLETE against the laws ([valid_run_ok_iff]) and a
    violation it reports names a law the record really breaks ([valid_run_violation_breaks]).
    Nothing is admitted and nothing is assumed: the module is in the [certified] tier.

    ** The two inputs

    A [Plan] is the compiled definition the run pinned, projected by
    [MashinCore.Runtime.RunSequence]: one [PStep] per step name, with the step names it reads,
    the loops around it, the [on failure] that catches its failure and the one whose handler it
    is in, the decide arms it sits in, its chain and the chain a flow transfer enters, a decide's
    declared arms and a [together]'s branch heads. Its [pl_pin] is the plan's content hash.

    A [Rec] is the run's hash-chained record in event order, projected to six event forms: a
    step start and end (joined by the step's id, with its status and recorded arm), a governance
    decision, an effect, a resumption, and a decision slip the kernel issued for an effect
    (L2230, projected from the dispatch row the slip is issued at). [rc_pin] is [ExecStart.machine_version_hash];
    [rc_outcome] is the outcome the seal records.

    ** What a container's record means

    A control construct (a decide, an [on failure], a loop, a [together], a flow transfer) writes
    its own start and end BEFORE the steps it governs run: the end row is the construct's
    DECISION (the arm taken, the guarded body entered), not a bracket around its children
    (measured on the shipped runtime, lane L1005). The laws read it that way: a decide's arm, a
    try's window and a loop's entry all begin at the construct's end row.

    ** The laws (one constructor of [Law] each)

    - [LPin]: the plan is the plan the run pinned (the two hashes are present and equal).
    - [LKind]: every step's kind is in the vocabulary [step_kinds] (derived from the compiler's
      [Lang.StepType.builtins/0] plus [custom], held there by the population gate).
    - [LPlanned]: every step that started is a step of the plan.
    - [LOneStart], [LOneEnd], [LClosed]: each step instance starts once, ends at most once and
      only after it started, and in a successful run every started step ended.
    - [LInputBound]: a step starts only after every value it reads is bound: no instance of a
      step it reads is still running when it starts, and (outside a loop they share) none starts
      after it.
    - [LBranchArm], [LDeclaredArm]: a step inside a decide arm starts only under a decision of
      that decide whose recorded arm contains it, and a decide records only an arm it declares.
      Which arm the predicate selects is a VALUE, certified by the evaluator's control-flow
      fence; this law is that the engine followed the recorded selection and nothing else.
    - [LFlowEntered], [LLoopEntered]: a step of another chain runs only after a transfer into
      that chain, and a loop body runs only after its loop was entered.
    - [LOnFailure]: an [on failure] handler runs exactly when a step it guards fails: every
      handler start follows a guarded failure in the same window, and in a successful run every
      guarded failure is followed by its handler.
    - [LFailureHalts]: an unguarded failure does not end in a successful run.
    - [LGoverned]: every effect in the record happens inside its step's open bracket, and the
      last governance decision recorded for that step before it is an allow (the trace-level
      [trace_governed] of TraceSemantics.v, restated over the full step vocabulary; a retried
      directive stays in its step's one bracket, each attempt under its own decision).
    - [LAwaitResume]: a resumption follows a suspension of that step, and a suspended step that
      is never resumed leaves the run suspended.
    - [LBranchesRun]: in a successful run every branch of an entered [together] runs.
    - [LSlipClosed] (the seventeenth law, GAP-10880,
      lane L2230): every decision slip the kernel issued for a step's effect follows a recorded
      allow for that step, and is closed later in the record by that step's effect outcome (any
      status, so a failure or a timeout closes it) or by a refusal: a decision for that step that
      is not an allow, or the step's end with status "denied" (a refusal made in a called run's
      chain ends the calling step "denied" here). A "failed" end is NOT a closure: a performer
      that dropped its outcome and then failed stays refused. It holds whatever the run's
      outcome: a receipt in which a slipped effect has no outcome is incomplete, and the checker
      names it. With [LGoverned] it makes the
      receipt complete in both directions: every recorded effect was decided, and every effect
      the kernel admitted is closed in the record.

    A call and a [launch many] are one step each here; the child run is its own record and is
    checked at its own ExecEnd.

    Dependencies: the Coq standard library only. *)

From Coq Require Import Bool List String Arith Lia.
Import ListNotations.
Open Scope string_scope.

(* ================================================================= *)
(* The vocabulary                                                     *)
(* ================================================================= *)

(** The class a step kind belongs to. The laws care about decides, tries, loops and
    [together]; every other kind is one bracketed step. *)
Inductive KindClass : Type :=
| KLeaf | KDecide | KTry | KLoop | KParallel | KFlow | KCall | KAwait | KSpawn.

(** The step kinds the compiler emits ([MashinCore.Lang.StepType.builtins/0], 26 kinds) and
    [custom], the wire kind of a user effect name. A kind outside this list is refused by name
    ([LKind]); [run_sequencing_population_test] holds this list to the compiler's in both
    directions. *)
Definition step_kinds : list (string * KindClass) :=
  [ ("compute", KLeaf); ("reason", KLeaf); ("call", KCall); ("remember", KLeaf);
    ("recall", KLeaf); ("save", KLeaf); ("query", KLeaf); ("spawn", KSpawn);
    ("spawn_many", KSpawn); ("await", KAwait); ("http", KLeaf); ("file", KLeaf);
    ("exec", KLeaf); ("graphql", KLeaf); ("mcp", KLeaf); ("image", KLeaf);
    ("publish", KLeaf); ("parallel", KParallel); ("decide", KDecide);
    ("run_chain", KFlow); ("goto_chain", KFlow); ("for_each", KLoop); ("while", KLoop);
    ("until", KLoop); ("try_catch", KTry); ("native", KLeaf); ("custom", KLeaf) ].

(** The kind names alone, in vocabulary order: what the population gate reads. *)
Definition step_kind_names : list string := map fst step_kinds.

Definition kind_class (k : string) : option KindClass :=
  match find (fun kc => String.eqb (fst kc) k) step_kinds with
  | Some (_, c) => Some c
  | None => None
  end.

Definition kclass_eqb (a b : KindClass) : bool :=
  match a, b with
  | KLeaf, KLeaf | KDecide, KDecide | KTry, KTry | KLoop, KLoop | KParallel, KParallel
  | KFlow, KFlow | KCall, KCall | KAwait, KAwait | KSpawn, KSpawn => true
  | _, _ => false
  end.

Lemma kclass_eqb_eq : forall a b, kclass_eqb a b = true <-> a = b.
Proof. destruct a, b; simpl; split; intro H; congruence. Qed.

(* ================================================================= *)
(* Plans and records                                                  *)
(* ================================================================= *)

Record PStep : Type := mkPStep {
  ps_name : string;
  ps_kind : string;
  ps_reads : list string;
  ps_loops : list string;
  ps_iter : list string;
  ps_catch : list string;
  ps_handler : list string;
  ps_arms : list (string * string);
  ps_chain : string;
  ps_target : option string;
  ps_decide_arms : list string;
  ps_heads : list string
}.

Record Plan : Type := mkPlan {
  pl_pin : option string;
  pl_steps : list PStep
}.

Inductive Ev : Type :=
| EStart (sid name : string)
| EEnd (sid name status : string) (arm : option string)
| EGov (name decision : string)
| EEffect (name status : string)
| EResume (name : string)
(** L2230: the kernel issued a decision slip for step [name]'s effect (projected from the
    dispatch row the slip is issued at). *)
| ESlip (name : string).

Record Rec : Type := mkRec {
  rc_pin : option string;
  rc_outcome : string;
  rc_events : list Ev
}.

(** The plan entry for a step name. *)
Definition lookup (p : Plan) (n : string) : option PStep :=
  find (fun s => String.eqb (ps_name s) n) (pl_steps p).

Definition field {A} (f : PStep -> list A) (p : Plan) (n : string) : list A :=
  match lookup p n with Some s => f s | None => [] end.

Definition reads_of := field ps_reads.
Definition loops_of := field ps_loops.
Definition iter_of := field ps_iter.
Definition catch_of := field ps_catch.
Definition handler_of := field ps_handler.
Definition arms_of := field ps_arms.

(** The decides whose arms a step sits in. *)
Definition arm_decides (p : Plan) (n : string) : list string := map fst (arms_of p n).

Definition mem (x : string) (l : list string) : bool := existsb (String.eqb x) l.

Lemma mem_spec : forall x l, mem x l = true <-> In x l.
Proof.
  intros x l. unfold mem. rewrite existsb_exists. split.
  - intros [y [Hy Heq]]. apply String.eqb_eq in Heq. subst. exact Hy.
  - intros H. exists x. split; [exact H | apply String.eqb_refl].
Qed.

Definition pair_eqb (a b : string * string) : bool :=
  String.eqb (fst a) (fst b) && String.eqb (snd a) (snd b).

Definition mem_pair (x : string * string) (l : list (string * string)) : bool :=
  existsb (pair_eqb x) l.

Lemma mem_pair_spec : forall x l, mem_pair x l = true <-> In x l.
Proof.
  intros [a b] l. unfold mem_pair. rewrite existsb_exists. split.
  - intros [[c d] [Hy Heq]]. unfold pair_eqb in Heq. simpl in Heq.
    apply andb_true_iff in Heq. destruct Heq as [H1 H2].
    apply String.eqb_eq in H1. apply String.eqb_eq in H2. subst. exact Hy.
  - intros H. exists (a, b). split; [exact H|]. unfold pair_eqb. simpl.
    rewrite !String.eqb_refl. reflexivity.
Qed.

(** Two steps share a loop (or are the same step): an instance of one may legitimately start
    after an instance of the other in a later iteration. *)
Definition loop_related (p : Plan) (n r : string) : bool :=
  String.eqb n r || existsb (fun l => mem l (iter_of p r)) (iter_of p n).

(** The chain the run entered: the chain of the first step it started. *)
Fixpoint first_start (l : list Ev) : option string :=
  match l with
  | [] => None
  | EStart _ n :: _ => Some n
  | _ :: t => first_start t
  end.

Definition entry_chain (p : Plan) (r : Rec) : option string :=
  match first_start (rc_events r) with
  | Some n => match lookup p n with Some s => Some (ps_chain s) | None => None end
  | None => None
  end.

(** A failing end status. *)
Definition is_failure (st : string) : bool := String.eqb st "failed" || String.eqb st "denied".

(* ================================================================= *)
(* Positions                                                          *)
(* ================================================================= *)

(** [at_ r i e]: the record's event at position [i] is [e]. Every law is stated over positions
    with this one predicate. *)
Definition at_ (r : Rec) (i : nat) (e : Ev) : Prop := nth_error (rc_events r) i = Some e.

Fixpoint idx_from (k : nat) (l : list Ev) : list (nat * Ev) :=
  match l with
  | [] => []
  | e :: t => (k, e) :: idx_from (S k) t
  end.

Definition indexed (r : Rec) : list (nat * Ev) := idx_from 0 (rc_events r).

Lemma idx_from_spec : forall l k i e,
  In (i, e) (idx_from k l) <-> k <= i /\ nth_error l (i - k) = Some e.
Proof.
  induction l as [|x t IH]; intros k i e; simpl.
  - split; [contradiction|]. intros [_ H]. destruct (i - k); discriminate.
  - split.
    + intros [H | H].
      * inversion H; subst. split; [lia|]. rewrite Nat.sub_diag. reflexivity.
      * apply IH in H. destruct H as [Hle Hn]. split; [lia|].
        replace (i - k) with (S (i - S k)) by lia. exact Hn.
    + intros [Hle Hn]. destruct (Nat.eq_dec i k) as [Heq|Hne].
      * subst. rewrite Nat.sub_diag in Hn. simpl in Hn. inversion Hn. left. reflexivity.
      * right. apply IH. split; [lia|].
        replace (i - k) with (S (i - S k)) in Hn by lia. exact Hn.
Qed.

Lemma indexed_spec : forall r i e, In (i, e) (indexed r) <-> at_ r i e.
Proof.
  intros r i e. unfold indexed, at_. rewrite idx_from_spec. rewrite Nat.sub_0_r.
  split; [intros [_ H]; exact H | intros H; split; [lia | exact H]].
Qed.

(** Some position satisfies [f]. *)
Definition ex_ev (r : Rec) (f : nat -> Ev -> bool) : bool :=
  existsb (fun pe => f (fst pe) (snd pe)) (indexed r).

(** Every position satisfies [f]. *)
Definition all_ev (r : Rec) (f : nat -> Ev -> bool) : bool :=
  forallb (fun pe => f (fst pe) (snd pe)) (indexed r).

Lemma ex_ev_spec : forall r f,
  ex_ev r f = true <-> exists i e, at_ r i e /\ f i e = true.
Proof.
  intros r f. unfold ex_ev. rewrite existsb_exists. split.
  - intros [[i e] [Hin Hf]]. apply indexed_spec in Hin. exists i, e. auto.
  - intros [i [e [Hat Hf]]]. exists (i, e). split; [apply indexed_spec; exact Hat | exact Hf].
Qed.

Lemma all_ev_spec : forall r f,
  all_ev r f = true <-> forall i e, at_ r i e -> f i e = true.
Proof.
  intros r f. unfold all_ev. rewrite forallb_forall. split.
  - intros H i e Hat. apply (H (i, e)). apply indexed_spec. exact Hat.
  - intros H [i e] Hin. apply indexed_spec in Hin. apply H. exact Hin.
Qed.

Lemma ex_ev_false : forall r f,
  ex_ev r f = false <-> forall i e, at_ r i e -> f i e = false.
Proof.
  intros r f. split.
  - intros H i e Hat. destruct (f i e) eqn:E; [|reflexivity].
    assert (ex_ev r f = true) by (apply ex_ev_spec; eauto). congruence.
  - intros H. destruct (ex_ev r f) eqn:E; [|reflexivity].
    apply ex_ev_spec in E. destruct E as [i [e [Hat Hf]]]. rewrite (H i e Hat) in Hf.
    discriminate.
Qed.

(** The first position violating [ok], if any. *)
Definition first_bad (r : Rec) (ok : nat -> Ev -> bool) : option (nat * Ev) :=
  find (fun pe => negb (ok (fst pe) (snd pe))) (indexed r).

Lemma first_bad_none : forall r ok,
  first_bad r ok = None <-> forall i e, at_ r i e -> ok i e = true.
Proof.
  intros r ok. unfold first_bad. split.
  - intros H i e Hat. apply indexed_spec in Hat.
    pose proof (find_none _ _ H (i, e) Hat) as Hn. simpl in Hn.
    apply negb_false_iff in Hn. exact Hn.
  - intros H. destruct (find _ _) as [[i e]|] eqn:E; [|reflexivity].
    apply find_some in E. destruct E as [Hin Hneg]. simpl in Hneg.
    apply indexed_spec in Hin. rewrite (H i e Hin) in Hneg. discriminate.
Qed.

(* Small boolean facts the per-law proofs lean on. *)
Ltac bsimpl :=
  repeat match goal with
  | H : _ && _ = true |- _ => apply andb_true_iff in H; destruct H
  | H : _ || _ = true |- _ => apply orb_true_iff in H
  | H : negb _ = true |- _ => apply negb_true_iff in H
  | H : negb _ = false |- _ => apply negb_false_iff in H
  | H : String.eqb _ _ = true |- _ => apply String.eqb_eq in H; subst
  | H : Nat.ltb _ _ = true |- _ => apply Nat.ltb_lt in H
  | H : Nat.ltb _ _ = false |- _ => apply Nat.ltb_ge in H
  | H : Nat.eqb _ _ = true |- _ => apply Nat.eqb_eq in H; subst
  | H : mem _ _ = true |- _ => apply mem_spec in H
  | H : mem_pair _ _ = true |- _ => apply mem_pair_spec in H
  end.

(* ================================================================= *)
(* The laws                                                           *)
(* ================================================================= *)

Definition law_pin (p : Plan) (r : Rec) : Prop :=
  exists h, pl_pin p = Some h /\ rc_pin r = Some h.

Definition law_kind (p : Plan) : Prop :=
  forall s, In s (pl_steps p) -> kind_class (ps_kind s) <> None.

Definition law_planned (p : Plan) (r : Rec) : Prop :=
  forall i sid n, at_ r i (EStart sid n) -> lookup p n <> None.

Definition law_one_start (r : Rec) : Prop :=
  forall i j sid n m, at_ r i (EStart sid n) -> at_ r j (EStart sid m) -> i = j.

Definition law_one_end (r : Rec) : Prop :=
  forall i sid n st a, at_ r i (EEnd sid n st a) ->
    (exists j, j < i /\ at_ r j (EStart sid n)) /\
    (forall k n' st' a', at_ r k (EEnd sid n' st' a') -> k = i).

Definition law_closed (r : Rec) : Prop :=
  rc_outcome r = "success" ->
  forall i sid n, at_ r i (EStart sid n) ->
    exists j n' st a, i < j /\ at_ r j (EEnd sid n' st a).

Definition law_input_bound (p : Plan) (r : Rec) : Prop :=
  forall i sid n, at_ r i (EStart sid n) -> forall x, In x (reads_of p n) ->
    (forall j sid', j < i -> at_ r j (EStart sid' x) ->
       exists k n' st a, j < k /\ k < i /\ at_ r k (EEnd sid' n' st a)) /\
    (loop_related p n x = false -> forall j sid', i < j -> ~ at_ r j (EStart sid' x)).

Definition law_branch_arm (p : Plan) (r : Rec) : Prop :=
  forall i sid n, at_ r i (EStart sid n) -> forall d, In d (arm_decides p n) ->
    exists j sid' st a, j < i /\ at_ r j (EEnd sid' d st (Some a)) /\ In (d, a) (arms_of p n) /\
      (forall k sid'' st' a', j < k -> k < i -> ~ at_ r k (EEnd sid'' d st' a')).

Definition law_declared_arm (p : Plan) (r : Rec) : Prop :=
  forall i sid d st a s, at_ r i (EEnd sid d st (Some a)) -> lookup p d = Some s ->
    kind_class (ps_kind s) = Some KDecide -> In a (ps_decide_arms s).

Definition law_flow_entered (p : Plan) (r : Rec) : Prop :=
  forall i sid n s, at_ r i (EStart sid n) -> lookup p n = Some s ->
    entry_chain p r <> Some (ps_chain s) ->
    exists j sid' m s', j < i /\ at_ r j (EStart sid' m) /\ lookup p m = Some s' /\
      ps_target s' = Some (ps_chain s).

Definition law_loop_entered (p : Plan) (r : Rec) : Prop :=
  forall i sid n, at_ r i (EStart sid n) -> forall l, In l (loops_of p n) ->
    exists j sid' st a, j < i /\ at_ r j (EEnd sid' l st a).

(** No end row of construct [t] strictly between positions [a] and [b]: [a] and [b] are in the
    same window of [t]. *)
Definition no_end_between (r : Rec) (t : string) (a b : nat) : Prop :=
  forall m s st x, a < m -> m < b -> ~ at_ r m (EEnd s t st x).

Definition law_on_failure (p : Plan) (r : Rec) : Prop :=
  (forall k sid h, at_ r k (EStart sid h) -> forall t, In t (handler_of p h) ->
     exists w sw stw aw, w < k /\ at_ r w (EEnd sw t stw aw) /\ no_end_between r t w k /\
       exists f sf g stf af, w < f /\ f < k /\ at_ r f (EEnd sf g stf af) /\
         is_failure stf = true /\ In t (catch_of p g)) /\
  (rc_outcome r = "success" ->
   forall f sf g st a, at_ r f (EEnd sf g st a) -> is_failure st = true ->
     forall t, In t (catch_of p g) ->
       exists k sid h, f < k /\ at_ r k (EStart sid h) /\ In t (handler_of p h) /\
         no_end_between r t f k).

Definition law_failure_halts (p : Plan) (r : Rec) : Prop :=
  rc_outcome r = "success" ->
  forall f sf g a, at_ r f (EEnd sf g "failed" a) -> catch_of p g <> [].

Definition law_governed (r : Rec) : Prop :=
  forall x n st, at_ r x (EEffect n st) ->
    (exists i sid, i < x /\ at_ r i (EStart sid n) /\
      (forall j n' st' a, i < j -> j < x -> ~ at_ r j (EEnd sid n' st' a))) /\
    (exists g, g < x /\ at_ r g (EGov n "allow") /\
      (forall m d, g < m -> m < x -> ~ at_ r m (EGov n d)) /\
      (forall m s st' a, g < m -> m < x -> ~ at_ r m (EEnd s n st' a))).

Definition law_await_resume (r : Rec) : Prop :=
  forall k n, at_ r k (EResume n) ->
    exists i sid, i < k /\ at_ r i (EStart sid n) /\
      (forall j n' st a, i < j -> j < k -> ~ at_ r j (EEnd sid n' st a)) /\
      (exists g, i < g /\ g < k /\ at_ r g (EGov n "allow")) /\
      (exists g d, k < g /\ at_ r g (EGov n d) /\
         (forall j n' st a, k < j -> j < g -> ~ at_ r j (EEnd sid n' st a))).

(** L2230: every slip follows a recorded allow for its step and is closed later by that step's
    effect outcome or by a refusal (a non-allow decision, or a "denied" end of the step). *)
Definition law_slip_closed (r : Rec) : Prop :=
  forall k n, at_ r k (ESlip n) ->
    (exists g, g < k /\ at_ r g (EGov n "allow")) /\
    (exists j, k < j /\ ((exists st, at_ r j (EEffect n st)) \/
                         (exists d, at_ r j (EGov n d) /\ d <> "allow") \/
                         (exists sid a, at_ r j (EEnd sid n "denied" a)))).

Definition law_branches_run (p : Plan) (r : Rec) : Prop :=
  rc_outcome r = "success" ->
  forall w sid q st a s, at_ r w (EEnd sid q st a) -> lookup p q = Some s ->
    kind_class (ps_kind s) = Some KParallel ->
    forall h, In h (ps_heads s) -> exists k sid', w < k /\ at_ r k (EStart sid' h).

Inductive Law : Type :=
| LPin | LKind | LPlanned | LOneStart | LOneEnd | LClosed | LInputBound | LBranchArm
| LDeclaredArm | LFlowEntered | LLoopEntered | LOnFailure | LFailureHalts | LGoverned
| LAwaitResume | LBranchesRun | LSlipClosed.

(** Every law, in the order the checker tries them. *)
Definition all_laws : list Law :=
  [LPin; LKind; LPlanned; LOneStart; LOneEnd; LClosed; LInputBound; LBranchArm; LDeclaredArm;
   LFlowEntered; LLoopEntered; LOnFailure; LFailureHalts; LGoverned; LAwaitResume;
   LBranchesRun; LSlipClosed].

Definition law_holds (l : Law) (p : Plan) (r : Rec) : Prop :=
  match l with
  | LPin => law_pin p r
  | LKind => law_kind p
  | LPlanned => law_planned p r
  | LOneStart => law_one_start r
  | LOneEnd => law_one_end r
  | LClosed => law_closed r
  | LInputBound => law_input_bound p r
  | LBranchArm => law_branch_arm p r
  | LDeclaredArm => law_declared_arm p r
  | LFlowEntered => law_flow_entered p r
  | LLoopEntered => law_loop_entered p r
  | LOnFailure => law_on_failure p r
  | LFailureHalts => law_failure_halts p r
  | LGoverned => law_governed r
  | LAwaitResume => law_await_resume r
  | LBranchesRun => law_branches_run p r
  | LSlipClosed => law_slip_closed r
  end.

(** A run is LAWFUL for its plan when every law holds. *)
Definition lawful (p : Plan) (r : Rec) : Prop := forall l, law_holds l p r.

(* ================================================================= *)
(* The checks                                                         *)
(* ================================================================= *)

(** Each check answers [None] when its law holds, or the first position (and the step it is
    about) that breaks it. *)
Definition Witness := option (nat * string).

Definition ev_name (e : Ev) : string :=
  match e with
  | EStart _ n | EEnd _ n _ _ | EGov n _ | EEffect n _ | EResume n | ESlip n => n
  end.

Definition witness_of (o : option (nat * Ev)) : Witness :=
  match o with Some (i, e) => Some (i, ev_name e) | None => None end.

Definition opt_eqb (a b : option string) : bool :=
  match a, b with
  | Some x, Some y => String.eqb x y
  | None, None => true
  | _, _ => false
  end.

Definition check_pin (p : Plan) (r : Rec) : Witness :=
  match pl_pin p, rc_pin r with
  | Some a, Some b => if String.eqb a b then None else Some (0, a)
  | Some a, None => Some (0, a)
  | None, _ => Some (0, "")
  end.

Definition check_kind (p : Plan) : Witness :=
  match find (fun s => match kind_class (ps_kind s) with Some _ => false | None => true end)
             (pl_steps p) with
  | Some s => Some (0, ps_name s ++ ":" ++ ps_kind s)
  | None => None
  end.

Definition ok_planned (p : Plan) (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n => match lookup p n with Some _ => true | None => false end
  | _ => true
  end.

Definition ok_one_start (r : Rec) (i : nat) (e : Ev) : bool :=
  match e with
  | EStart sid _ =>
      negb (ex_ev r (fun j e' => match e' with
                                 | EStart sid' _ => String.eqb sid sid' && negb (Nat.eqb i j)
                                 | _ => false end))
  | _ => true
  end.

Definition ok_one_end (r : Rec) (i : nat) (e : Ev) : bool :=
  match e with
  | EEnd sid n _ _ =>
      ex_ev r (fun j e' => match e' with
                           | EStart sid' n' => Nat.ltb j i && String.eqb sid sid' && String.eqb n n'
                           | _ => false end) &&
      negb (ex_ev r (fun k e' => match e' with
                                 | EEnd sid' _ _ _ => String.eqb sid sid' && negb (Nat.eqb k i)
                                 | _ => false end))
  | _ => true
  end.

Definition ok_closed (r : Rec) (i : nat) (e : Ev) : bool :=
  match e with
  | EStart sid _ =>
      negb (String.eqb (rc_outcome r) "success") ||
      ex_ev r (fun j e' => match e' with
                           | EEnd sid' _ _ _ => Nat.ltb i j && String.eqb sid sid'
                           | _ => false end)
  | _ => true
  end.

(** Some instance of [x] that started before [i] has not ended before [i]. *)
Definition inflight_at (r : Rec) (x : string) (i : nat) : bool :=
  ex_ev r (fun j e' => match e' with
    | EStart sid' x' =>
        String.eqb x x' && Nat.ltb j i &&
        negb (ex_ev r (fun k e'' => match e'' with
                                    | EEnd s'' _ _ _ => String.eqb sid' s'' && Nat.ltb j k && Nat.ltb k i
                                    | _ => false end))
    | _ => false end).

(** Some instance of [x] starts after [i]. *)
Definition starts_after (r : Rec) (x : string) (i : nat) : bool :=
  ex_ev r (fun j e' => match e' with
    | EStart _ x' => String.eqb x x' && Nat.ltb i j
    | _ => false end).

Definition ok_input_bound (p : Plan) (r : Rec) (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n =>
      forallb (fun x => negb (inflight_at r x i) &&
                        (loop_related p n x || negb (starts_after r x i)))
              (reads_of p n)
  | _ => true
  end.

(** No end row of [t] strictly between [a] and [b]. *)
Definition no_end_between_b (r : Rec) (t : string) (a b : nat) : bool :=
  negb (ex_ev r (fun m e => match e with
                            | EEnd _ t' _ _ => String.eqb t t' && Nat.ltb a m && Nat.ltb m b
                            | _ => false end)).

Definition ok_branch_arm (p : Plan) (r : Rec) (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n =>
      forallb (fun d =>
        ex_ev r (fun j e' => match e' with
          | EEnd _ d' _ (Some a) =>
              String.eqb d d' && Nat.ltb j i && mem_pair (d, a) (arms_of p n) &&
              no_end_between_b r d j i
          | _ => false end))
        (arm_decides p n)
  | _ => true
  end.

Definition ok_declared_arm (p : Plan) (i : nat) (e : Ev) : bool :=
  match e with
  | EEnd _ d _ (Some a) =>
      match lookup p d with
      | Some s => match kind_class (ps_kind s) with
                  | Some KDecide => mem a (ps_decide_arms s)
                  | _ => true end
      | None => true
      end
  | _ => true
  end.

Definition ok_flow_entered (p : Plan) (r : Rec) (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n =>
      match lookup p n with
      | Some s =>
          opt_eqb (entry_chain p r) (Some (ps_chain s)) ||
          ex_ev r (fun j e' => match e' with
            | EStart _ m => Nat.ltb j i &&
                match lookup p m with
                | Some s' => opt_eqb (ps_target s') (Some (ps_chain s))
                | None => false end
            | _ => false end)
      | None => true
      end
  | _ => true
  end.

Definition ok_loop_entered (p : Plan) (r : Rec) (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n =>
      forallb (fun l => ex_ev r (fun j e' => match e' with
                                             | EEnd _ l' _ _ => String.eqb l l' && Nat.ltb j i
                                             | _ => false end))
              (loops_of p n)
  | _ => true
  end.

(** A guarded failure of [t] strictly between [w] and [k]. *)
Definition failure_between (p : Plan) (r : Rec) (t : string) (w k : nat) : bool :=
  ex_ev r (fun f e => match e with
    | EEnd _ g stf _ => Nat.ltb w f && Nat.ltb f k && is_failure stf && mem t (catch_of p g)
    | _ => false end).

Definition ok_handler (p : Plan) (r : Rec) (k : nat) (e : Ev) : bool :=
  match e with
  | EStart _ h =>
      forallb (fun t =>
        ex_ev r (fun w e' => match e' with
          | EEnd _ t' _ _ => String.eqb t t' && Nat.ltb w k && no_end_between_b r t w k &&
                             failure_between p r t w k
          | _ => false end))
        (handler_of p h)
  | _ => true
  end.

Definition ok_handled (p : Plan) (r : Rec) (f : nat) (e : Ev) : bool :=
  match e with
  | EEnd _ g st _ =>
      negb (String.eqb (rc_outcome r) "success") || negb (is_failure st) ||
      forallb (fun t =>
        ex_ev r (fun k e' => match e' with
          | EStart _ h => Nat.ltb f k && mem t (handler_of p h) && no_end_between_b r t f k
          | _ => false end))
        (catch_of p g)
  | _ => true
  end.

Definition ok_on_failure (p : Plan) (r : Rec) (i : nat) (e : Ev) : bool :=
  ok_handler p r i e && ok_handled p r i e.

Definition ok_failure_halts (p : Plan) (r : Rec) (i : nat) (e : Ev) : bool :=
  match e with
  | EEnd _ g st _ =>
      negb (String.eqb (rc_outcome r) "success") || negb (String.eqb st "failed") ||
      negb (match catch_of p g with [] => true | _ => false end)
  | _ => true
  end.

(** No end row of the instance [sid] strictly between [a] and [b]: it is open throughout. *)
Definition no_sid_end_b (r : Rec) (sid : string) (a b : nat) : bool :=
  negb (ex_ev r (fun j e => match e with
                            | EEnd s _ _ _ => String.eqb sid s && Nat.ltb a j && Nat.ltb j b
                            | _ => false end)).

(** No governance decision for step [n] strictly between [a] and [b]. *)
Definition no_gov_between_b (r : Rec) (n : string) (a b : nat) : bool :=
  negb (ex_ev r (fun m e => match e with
                            | EGov n' _ => String.eqb n n' && Nat.ltb a m && Nat.ltb m b
                            | _ => false end)).

Definition ok_governed (r : Rec) (x : nat) (e : Ev) : bool :=
  match e with
  | EEffect n _ =>
      ex_ev r (fun i e' => match e' with
        | EStart sid n' => String.eqb n n' && Nat.ltb i x && no_sid_end_b r sid i x
        | _ => false end) &&
      ex_ev r (fun g e' => match e' with
        | EGov n' d => String.eqb n n' && String.eqb d "allow" && Nat.ltb g x &&
                       no_gov_between_b r n g x && no_end_between_b r n g x
        | _ => false end)
  | _ => true
  end.

Definition ok_await_resume (r : Rec) (k : nat) (e : Ev) : bool :=
  match e with
  | EResume n =>
      ex_ev r (fun i e' => match e' with
        | EStart sid n' =>
            String.eqb n n' && Nat.ltb i k && no_sid_end_b r sid i k &&
            ex_ev r (fun g e'' => match e'' with
              | EGov n'' d => String.eqb n n'' && String.eqb d "allow" && Nat.ltb i g && Nat.ltb g k
              | _ => false end) &&
            ex_ev r (fun g e'' => match e'' with
              | EGov n'' _ => String.eqb n n'' && Nat.ltb k g && no_sid_end_b r sid k g
              | _ => false end)
        | _ => false end)
  | _ => true
  end.

Definition ok_branches_run (p : Plan) (r : Rec) (w : nat) (e : Ev) : bool :=
  match e with
  | EEnd _ q _ _ =>
      negb (String.eqb (rc_outcome r) "success") ||
      match lookup p q with
      | Some s => match kind_class (ps_kind s) with
                  | Some KParallel =>
                      forallb (fun h => ex_ev r (fun k e' => match e' with
                                                             | EStart _ h' => String.eqb h h' && Nat.ltb w k
                                                             | _ => false end))
                              (ps_heads s)
                  | _ => true end
      | None => true
      end
  | _ => true
  end.

(** L2230: the slip at [k] follows an allow for its step and is closed after it. *)
Definition ok_slip_closed (r : Rec) (k : nat) (e : Ev) : bool :=
  match e with
  | ESlip n =>
      ex_ev r (fun g e' => match e' with
        | EGov n' d => String.eqb n n' && String.eqb d "allow" && Nat.ltb g k
        | _ => false end) &&
      ex_ev r (fun j e' => match e' with
        | EEffect n' _ => String.eqb n n' && Nat.ltb k j
        | EGov n' d => String.eqb n n' && negb (String.eqb d "allow") && Nat.ltb k j
        | EEnd _ n' st _ => String.eqb n n' && String.eqb st "denied" && Nat.ltb k j
        | _ => false end)
  | _ => true
  end.

Definition check (l : Law) (p : Plan) (r : Rec) : Witness :=
  match l with
  | LPin => check_pin p r
  | LKind => check_kind p
  | LPlanned => witness_of (first_bad r (ok_planned p))
  | LOneStart => witness_of (first_bad r (ok_one_start r))
  | LOneEnd => witness_of (first_bad r (ok_one_end r))
  | LClosed => witness_of (first_bad r (ok_closed r))
  | LInputBound => witness_of (first_bad r (ok_input_bound p r))
  | LBranchArm => witness_of (first_bad r (ok_branch_arm p r))
  | LDeclaredArm => witness_of (first_bad r (ok_declared_arm p))
  | LFlowEntered => witness_of (first_bad r (ok_flow_entered p r))
  | LLoopEntered => witness_of (first_bad r (ok_loop_entered p r))
  | LOnFailure => witness_of (first_bad r (ok_on_failure p r))
  | LFailureHalts => witness_of (first_bad r (ok_failure_halts p r))
  | LGoverned => witness_of (first_bad r (ok_governed r))
  | LAwaitResume => witness_of (first_bad r (ok_await_resume r))
  | LBranchesRun => witness_of (first_bad r (ok_branches_run p r))
  | LSlipClosed => witness_of (first_bad r (ok_slip_closed r))
  end.

(** The checker's answer: the run is lawful, or the first law (in [all_laws] order) it breaks,
    with the position and the step name that break it. *)
Inductive Verdict : Type :=
| VOk
| VViolation (law : Law) (index : nat) (step : string).

Fixpoint run_checks (ls : list Law) (p : Plan) (r : Rec) : Verdict :=
  match ls with
  | [] => VOk
  | l :: rest =>
      match check l p r with
      | None => run_checks rest p r
      | Some (i, n) => VViolation l i n
      end
  end.

Definition valid_run (p : Plan) (r : Rec) : Verdict := run_checks all_laws p r.

(* ================================================================= *)
(* Each check decides its law                                         *)
(* ================================================================= *)

Lemma witness_of_none : forall o, witness_of o = None <-> o = None.
Proof. intros [[i e]|]; simpl; split; congruence. Qed.

Lemma check_pin_spec : forall p r, check_pin p r = None <-> law_pin p r.
Proof.
  intros p r. unfold check_pin, law_pin.
  destruct (pl_pin p) as [a|]; destruct (rc_pin r) as [b|].
  - destruct (String.eqb a b) eqn:E.
    + apply String.eqb_eq in E. subst. split; [eauto | reflexivity].
    + split; [discriminate|]. intros [h [H1 H2]]. inversion H1; inversion H2; subst.
      rewrite String.eqb_refl in E. discriminate.
  - split; [discriminate|]. intros [h [_ H]]. discriminate.
  - split; [discriminate|]. intros [h [H _]]. discriminate.
  - split; [discriminate|]. intros [h [H _]]. discriminate.
Qed.

Lemma check_kind_spec : forall p, check_kind p = None <-> law_kind p.
Proof.
  intros p. unfold check_kind, law_kind.
  destruct (find _ _) as [s|] eqn:E.
  - split; [discriminate|]. intros H. apply find_some in E. destruct E as [Hin Hk].
    specialize (H s Hin). destruct (kind_class (ps_kind s)); [discriminate | contradiction].
  - split; [|reflexivity]. intros _ s Hin Hk.
    pose proof (find_none _ _ E s Hin) as Hn. cbv beta in Hn. rewrite Hk in Hn. discriminate.
Qed.

Lemma planned_spec : forall p r,
  first_bad r (ok_planned p) = None <-> law_planned p r.
Proof.
  intros p r. rewrite first_bad_none. unfold law_planned. split.
  - intros H i sid n Hat. specialize (H _ _ Hat). simpl in H.
    destruct (lookup p n); [discriminate | discriminate].
  - intros H i e Hat. destruct e; simpl; auto.
    specialize (H _ _ _ Hat). destruct (lookup p name); [reflexivity | contradiction].
Qed.

Lemma one_start_spec : forall r,
  first_bad r (ok_one_start r) = None <-> law_one_start r.
Proof.
  intros r. rewrite first_bad_none. unfold law_one_start. split.
  - intros H i j sid n m Hi Hj. specialize (H _ _ Hi). simpl in H. bsimpl.
    destruct (Nat.eq_dec i j) as [|Hne]; [assumption|]. exfalso.
    rewrite ex_ev_false in H. specialize (H _ _ Hj). simpl in H.
    rewrite String.eqb_refl in H. simpl in H. apply negb_false_iff in H.
    apply Nat.eqb_eq in H. contradiction.
  - intros H i e Hat. destruct e; simpl; auto. apply negb_true_iff. apply ex_ev_false.
    intros j e' Hj. destruct e'; auto. destruct (String.eqb sid sid0) eqn:E; [|reflexivity].
    apply String.eqb_eq in E. subst. simpl. apply negb_false_iff. apply Nat.eqb_eq.
    eapply H; eauto.
Qed.

Lemma one_end_spec : forall r,
  first_bad r (ok_one_end r) = None <-> law_one_end r.
Proof.
  intros r. rewrite first_bad_none. unfold law_one_end. split.
  - intros H i sid n st a Hat. specialize (H _ _ Hat). simpl in H. bsimpl. split.
    + apply ex_ev_spec in H. destruct H as [j [e [Hj He]]].
      destruct e; try discriminate. bsimpl. exists j. split; assumption.
    + intros k n' st' a' Hk. rewrite ex_ev_false in H0. specialize (H0 _ _ Hk). simpl in H0.
      rewrite String.eqb_refl in H0. simpl in H0. apply negb_false_iff in H0.
      apply Nat.eqb_eq in H0. assumption.
  - intros H i e Hat. destruct e; simpl; auto. destruct (H _ _ _ _ _ Hat) as [[j [Hj Hs]] Hu].
    apply andb_true_iff. split.
    + apply ex_ev_spec. exists j, (EStart sid name). split; [assumption|]. simpl.
      rewrite !String.eqb_refl. apply Nat.ltb_lt in Hj. rewrite Hj. reflexivity.
    + apply negb_true_iff. apply ex_ev_false. intros k e' Hk. destruct e'; auto.
      destruct (String.eqb sid sid0) eqn:E; [|reflexivity]. apply String.eqb_eq in E. subst.
      simpl. apply negb_false_iff. apply Nat.eqb_eq. eapply Hu; eauto.
Qed.

Lemma closed_spec : forall r,
  first_bad r (ok_closed r) = None <-> law_closed r.
Proof.
  intros r. rewrite first_bad_none. unfold law_closed. split.
  - intros H Hs i sid n Hat. specialize (H _ _ Hat). simpl in H. rewrite Hs in H. simpl in H.
    apply ex_ev_spec in H. destruct H as [j [e [Hj He]]]. destruct e; try discriminate. bsimpl.
    exists j, name, status, arm. split; assumption.
  - intros H i e Hat. destruct e; simpl; auto.
    destruct (String.eqb (rc_outcome r) "success") eqn:E; simpl; [|reflexivity].
    apply String.eqb_eq in E. destruct (H E _ _ _ Hat) as [j [n' [st [a [Hlt Hj]]]]].
    apply ex_ev_spec. exists j, (EEnd sid n' st a). split; [assumption|]. simpl.
    rewrite String.eqb_refl. apply Nat.ltb_lt in Hlt. rewrite Hlt. reflexivity.
Qed.

Lemma inflight_at_false : forall r x i,
  inflight_at r x i = false <->
  (forall j sid', j < i -> at_ r j (EStart sid' x) ->
     exists k n' st a, j < k /\ k < i /\ at_ r k (EEnd sid' n' st a)).
Proof.
  intros r x i. unfold inflight_at. rewrite ex_ev_false. split.
  - intros H j sid' Hj Hat. specialize (H _ _ Hat). simpl in H.
    rewrite String.eqb_refl in H. apply Nat.ltb_lt in Hj. rewrite Hj in H. simpl in H.
    apply negb_false_iff in H. apply ex_ev_spec in H. destruct H as [k [e [Hk He]]].
    destruct e; try discriminate. bsimpl. exists k, name, status, arm. auto.
  - intros H j e Hat. destruct e; auto. destruct (String.eqb x name) eqn:E; [|reflexivity].
    apply String.eqb_eq in E. subst. simpl. destruct (Nat.ltb j i) eqn:Hl; [|reflexivity].
    apply Nat.ltb_lt in Hl. simpl. apply negb_false_iff. apply ex_ev_spec.
    destruct (H _ _ Hl Hat) as [k [n' [st [a [H1 [H2 Hk]]]]]].
    exists k, (EEnd sid n' st a). split; [assumption|]. simpl. rewrite String.eqb_refl.
    apply Nat.ltb_lt in H1. apply Nat.ltb_lt in H2. rewrite H1, H2. reflexivity.
Qed.

Lemma starts_after_false : forall r x i,
  starts_after r x i = false <-> (forall j sid', i < j -> ~ at_ r j (EStart sid' x)).
Proof.
  intros r x i. unfold starts_after. rewrite ex_ev_false. split.
  - intros H j sid' Hj Hat. specialize (H _ _ Hat). simpl in H. rewrite String.eqb_refl in H.
    apply Nat.ltb_lt in Hj. rewrite Hj in H. discriminate.
  - intros H j e Hat. destruct e; auto. destruct (String.eqb x name) eqn:E; [|reflexivity].
    apply String.eqb_eq in E. subst. simpl. destruct (Nat.ltb i j) eqn:Hl; [|reflexivity].
    apply Nat.ltb_lt in Hl. exfalso. eapply H; eauto.
Qed.

Lemma input_bound_spec : forall p r,
  first_bad r (ok_input_bound p r) = None <-> law_input_bound p r.
Proof.
  intros p r. rewrite first_bad_none. unfold law_input_bound. split.
  - intros H i sid n Hat x Hx. specialize (H _ _ Hat). simpl in H.
    rewrite forallb_forall in H. specialize (H x Hx). bsimpl. split.
    + apply inflight_at_false. assumption.
    + intros Hl. destruct H0 as [H0|H0]; [congruence|].
      apply negb_true_iff in H0. apply starts_after_false. assumption.
  - intros H i e Hat. destruct e; simpl; auto. apply forallb_forall. intros x Hx.
    destruct (H _ _ _ Hat x Hx) as [Ha Hb]. apply andb_true_iff. split.
    + apply negb_true_iff. apply inflight_at_false. assumption.
    + destruct (loop_related p name x) eqn:E; simpl; [reflexivity|].
      apply negb_true_iff. apply starts_after_false. apply Hb. reflexivity.
Qed.

Lemma no_end_between_spec : forall r t a b,
  no_end_between_b r t a b = true <-> no_end_between r t a b.
Proof.
  intros r t a b. unfold no_end_between_b, no_end_between. rewrite negb_true_iff, ex_ev_false.
  split.
  - intros H m s st x Ham Hmb Hat. specialize (H _ _ Hat). simpl in H.
    rewrite String.eqb_refl in H. apply Nat.ltb_lt in Ham. apply Nat.ltb_lt in Hmb.
    rewrite Ham, Hmb in H. discriminate.
  - intros H m e Hat. destruct e; auto. destruct (String.eqb t name) eqn:E; [|reflexivity].
    apply String.eqb_eq in E. subst. simpl.
    destruct (Nat.ltb a m) eqn:H1; [|reflexivity]. destruct (Nat.ltb m b) eqn:H2; [|reflexivity].
    apply Nat.ltb_lt in H1. apply Nat.ltb_lt in H2. exfalso. eapply H; eauto.
Qed.

Lemma branch_arm_spec : forall p r,
  first_bad r (ok_branch_arm p r) = None <-> law_branch_arm p r.
Proof.
  intros p r. rewrite first_bad_none. unfold law_branch_arm. split.
  - intros H i sid n Hat d Hd. specialize (H _ _ Hat). simpl in H. rewrite forallb_forall in H.
    specialize (H d Hd). apply ex_ev_spec in H. destruct H as [j [e [Hj He]]].
    destruct e; try discriminate. destruct arm as [a|]; try discriminate. bsimpl.
    apply no_end_between_spec in H0.
    exists j, sid0, status, a. repeat split; auto.
  - intros H i e Hat. destruct e; simpl; auto. apply forallb_forall. intros d Hd.
    destruct (H _ _ _ Hat d Hd) as [j [s [st [a [Hj [Hatj [Hin Hno]]]]]]].
    apply ex_ev_spec. exists j, (EEnd s d st (Some a)). split; [assumption|]. simpl.
    rewrite String.eqb_refl. apply Nat.ltb_lt in Hj. rewrite Hj. simpl.
    assert (mem_pair (d, a) (arms_of p name) = true) as Hm by (apply mem_pair_spec; exact Hin).
    rewrite Hm. simpl. apply no_end_between_spec. intros m s' st' x H1 H2 Hm'. eapply Hno; eauto.
Qed.

Lemma declared_arm_spec : forall p r,
  first_bad r (ok_declared_arm p) = None <-> law_declared_arm p r.
Proof.
  intros p r. rewrite first_bad_none. unfold law_declared_arm. split.
  - intros H i sid d st a s Hat Hl Hk. specialize (H _ _ Hat). simpl in H.
    rewrite Hl, Hk in H. apply mem_spec. exact H.
  - intros H i e Hat. destruct e; simpl; auto. destruct arm as [a|]; auto.
    destruct (lookup p name) as [s|] eqn:Hl; auto.
    destruct (kind_class (ps_kind s)) as [c|] eqn:Hk; auto. destruct c; auto.
    apply mem_spec. eapply H; eauto.
Qed.

Lemma opt_eqb_spec : forall a b, opt_eqb a b = true <-> a = b.
Proof.
  intros [x|] [y|]; simpl; split; intro H; try congruence.
  - apply String.eqb_eq in H. subst. reflexivity.
  - inversion H. apply String.eqb_refl.
Qed.

Lemma flow_entered_spec : forall p r,
  first_bad r (ok_flow_entered p r) = None <-> law_flow_entered p r.
Proof.
  intros p r. rewrite first_bad_none. unfold law_flow_entered. split.
  - intros H i sid n s Hat Hl Hne. specialize (H _ _ Hat). simpl in H. rewrite Hl in H.
    apply orb_true_iff in H. destruct H as [H|H].
    + apply opt_eqb_spec in H. contradiction.
    + apply ex_ev_spec in H. destruct H as [j [e [Hj He]]]. destruct e; try discriminate.
      apply andb_true_iff in He. destruct He as [Hlt He]. apply Nat.ltb_lt in Hlt.
      destruct (lookup p name) as [s'|] eqn:Hm; try discriminate.
      apply opt_eqb_spec in He. exists j, sid0, name, s'. auto.
  - intros H i e Hat. destruct e; simpl; auto. destruct (lookup p name) as [s|] eqn:Hl; auto.
    destruct (opt_eqb (entry_chain p r) (Some (ps_chain s))) eqn:E; simpl; [reflexivity|].
    assert (entry_chain p r <> Some (ps_chain s)) as Hne.
    { intro Heq. apply opt_eqb_spec in Heq. congruence. }
    destruct (H _ _ _ _ Hat Hl Hne) as [j [sid' [m [s' [Hj [Hatj [Hm Ht]]]]]]].
    apply ex_ev_spec. exists j, (EStart sid' m). split; [assumption|]. simpl.
    apply Nat.ltb_lt in Hj. rewrite Hj, Hm. simpl. apply opt_eqb_spec. exact Ht.
Qed.

Lemma loop_entered_spec : forall p r,
  first_bad r (ok_loop_entered p r) = None <-> law_loop_entered p r.
Proof.
  intros p r. rewrite first_bad_none. unfold law_loop_entered. split.
  - intros H i sid n Hat l Hl. specialize (H _ _ Hat). simpl in H. rewrite forallb_forall in H.
    specialize (H l Hl). apply ex_ev_spec in H. destruct H as [j [e [Hj He]]].
    destruct e; try discriminate. bsimpl. exists j, sid0, status, arm. auto.
  - intros H i e Hat. destruct e; simpl; auto. apply forallb_forall. intros l Hl.
    destruct (H _ _ _ Hat l Hl) as [j [s [st [a [Hj Hatj]]]]].
    apply ex_ev_spec. exists j, (EEnd s l st a). split; [assumption|]. simpl.
    rewrite String.eqb_refl. apply Nat.ltb_lt in Hj. rewrite Hj. reflexivity.
Qed.

Lemma failure_between_spec : forall p r t w k,
  failure_between p r t w k = true <->
  exists f sf g stf af, w < f /\ f < k /\ at_ r f (EEnd sf g stf af) /\
    is_failure stf = true /\ In t (catch_of p g).
Proof.
  intros p r t w k. unfold failure_between. rewrite ex_ev_spec. split.
  - intros [f [e [Hf He]]]. destruct e; try discriminate. bsimpl.
    exists f, sid, name, status, arm. auto.
  - intros [f [sf [g [stf [af [H1 [H2 [Hat [Hfail Hin]]]]]]]]].
    exists f, (EEnd sf g stf af). split; [assumption|]. simpl.
    apply Nat.ltb_lt in H1. apply Nat.ltb_lt in H2. rewrite H1, H2, Hfail. simpl.
    apply mem_spec. exact Hin.
Qed.

Lemma on_failure_spec : forall p r,
  first_bad r (ok_on_failure p r) = None <-> law_on_failure p r.
Proof.
  intros p r. rewrite first_bad_none. unfold law_on_failure, ok_on_failure. split.
  - intros H. split.
    + intros k sid h Hat t Ht. specialize (H _ _ Hat). simpl in H. bsimpl.
      rewrite forallb_forall in H. specialize (H t Ht). apply ex_ev_spec in H.
      destruct H as [w [e [Hw He]]]. destruct e; try discriminate. bsimpl.
      apply no_end_between_spec in H2. apply failure_between_spec in H1.
      exists w, sid0, status, arm. auto.
    + intros Hs f sf g st a Hat Hfail t Ht. specialize (H _ _ Hat). simpl in H.
      rewrite Hs, Hfail in H. simpl in H.
      rewrite forallb_forall in H. specialize (H t Ht). apply ex_ev_spec in H.
      destruct H as [k [e [Hk He]]]. destruct e; try discriminate.
      apply andb_true_iff in He. destruct He as [He Hn]. apply andb_true_iff in He.
      destruct He as [Hlt Hm]. apply Nat.ltb_lt in Hlt. apply mem_spec in Hm.
      apply no_end_between_spec in Hn. exists k, sid, name. auto.
  - intros [Ha Hb] i e Hat. apply andb_true_iff. split.
    + destruct e; simpl; auto. apply forallb_forall. intros t Ht.
      destruct (Ha _ _ _ Hat t Ht) as [w [sw [stw [aw [Hw [Hatw [Hno Hf]]]]]]].
      apply ex_ev_spec. exists w, (EEnd sw t stw aw). split; [assumption|]. simpl.
      rewrite String.eqb_refl. apply Nat.ltb_lt in Hw. rewrite Hw. simpl.
      apply no_end_between_spec in Hno. rewrite Hno. simpl. apply failure_between_spec. exact Hf.
    + destruct e; simpl; auto.
      destruct (String.eqb (rc_outcome r) "success") eqn:Es; simpl; [|reflexivity].
      destruct (is_failure status) eqn:Ef; simpl; [|reflexivity].
      apply String.eqb_eq in Es. apply forallb_forall. intros t Ht.
      destruct (Hb Es _ _ _ _ _ Hat Ef t Ht) as [k [sid' [h [Hk [Hatk [Hh Hno]]]]]].
      apply ex_ev_spec. exists k, (EStart sid' h). split; [assumption|]. simpl.
      apply Nat.ltb_lt in Hk. rewrite Hk. simpl.
      assert (mem t (handler_of p h) = true) as Hm by (apply mem_spec; exact Hh). rewrite Hm.
      simpl. apply no_end_between_spec. exact Hno.
Qed.

Lemma failure_halts_spec : forall p r,
  first_bad r (ok_failure_halts p r) = None <-> law_failure_halts p r.
Proof.
  intros p r. rewrite first_bad_none. unfold law_failure_halts. split.
  - intros H Hs f sf g a Hat Hnil. specialize (H _ _ Hat). simpl in H. rewrite Hs in H.
    simpl in H. rewrite Hnil in H. discriminate.
  - intros H i e Hat. destruct e; simpl; auto.
    destruct (String.eqb (rc_outcome r) "success") eqn:Es; simpl; [|reflexivity].
    destruct (String.eqb status "failed") eqn:Ef; simpl; [|reflexivity].
    apply String.eqb_eq in Es. apply String.eqb_eq in Ef. subst.
    destruct (catch_of p name) eqn:Ec; [|reflexivity].
    exfalso. eapply H; eauto.
Qed.

Lemma no_sid_end_spec : forall r sid a b,
  no_sid_end_b r sid a b = true <->
  (forall j n st x, a < j -> j < b -> ~ at_ r j (EEnd sid n st x)).
Proof.
  intros r sid a b. unfold no_sid_end_b. rewrite negb_true_iff, ex_ev_false. split.
  - intros H j n st x Haj Hjb Hat. specialize (H _ _ Hat). simpl in H.
    rewrite String.eqb_refl in H. apply Nat.ltb_lt in Haj. apply Nat.ltb_lt in Hjb.
    rewrite Haj, Hjb in H. discriminate.
  - intros H j e Hat. destruct e; auto. destruct (String.eqb sid sid0) eqn:E; [|reflexivity].
    apply String.eqb_eq in E. subst. simpl.
    destruct (Nat.ltb a j) eqn:H1; [|reflexivity]. destruct (Nat.ltb j b) eqn:H2; [|reflexivity].
    apply Nat.ltb_lt in H1. apply Nat.ltb_lt in H2. exfalso. eapply H; eauto.
Qed.

Lemma no_gov_between_spec : forall r n a b,
  no_gov_between_b r n a b = true <->
  (forall m d, a < m -> m < b -> ~ at_ r m (EGov n d)).
Proof.
  intros r n a b. unfold no_gov_between_b. rewrite negb_true_iff, ex_ev_false. split.
  - intros H m d Ham Hmb Hat. specialize (H _ _ Hat). simpl in H.
    rewrite String.eqb_refl in H. apply Nat.ltb_lt in Ham. apply Nat.ltb_lt in Hmb.
    rewrite Ham, Hmb in H. discriminate.
  - intros H m e Hat. destruct e; auto. destruct (String.eqb n name) eqn:E; [|reflexivity].
    apply String.eqb_eq in E. subst. simpl.
    destruct (Nat.ltb a m) eqn:H1; [|reflexivity]. destruct (Nat.ltb m b) eqn:H2; [|reflexivity].
    apply Nat.ltb_lt in H1. apply Nat.ltb_lt in H2. exfalso. eapply H; eauto.
Qed.

Lemma governed_spec : forall r,
  first_bad r (ok_governed r) = None <-> law_governed r.
Proof.
  intros r. rewrite first_bad_none. unfold law_governed. split.
  - intros H x n st Hat. specialize (H _ _ Hat). simpl in H.
    apply andb_true_iff in H. destruct H as [Hs Hg]. split.
    + apply ex_ev_spec in Hs. destruct Hs as [i [e [Hi He]]]. destruct e; try discriminate.
      apply andb_true_iff in He. destruct He as [He Hno]. apply andb_true_iff in He.
      destruct He as [Hn Hlt]. apply String.eqb_eq in Hn. subst. apply Nat.ltb_lt in Hlt.
      rewrite no_sid_end_spec in Hno. exists i, sid. auto.
    + apply ex_ev_spec in Hg. destruct Hg as [g [e [Hgi He]]]. destruct e; try discriminate.
      apply andb_true_iff in He. destruct He as [He Hne]. apply andb_true_iff in He.
      destruct He as [He Hng]. apply andb_true_iff in He. destruct He as [He Hlt].
      apply andb_true_iff in He. destruct He as [Hn Hd]. apply String.eqb_eq in Hn.
      apply String.eqb_eq in Hd. subst. apply Nat.ltb_lt in Hlt.
      rewrite no_gov_between_spec in Hng. apply no_end_between_spec in Hne.
      exists g. repeat split; auto.
  - intros H x e Hat. destruct e; simpl; auto.
    destruct (H _ _ _ Hat) as [[i [sid [Hix [Hati Hopen]]]] [g [Hgx [Hatg [Hng Hne]]]]].
    apply andb_true_iff. split.
    + apply ex_ev_spec. exists i, (EStart sid name). split; [assumption|]. simpl.
      rewrite String.eqb_refl. apply Nat.ltb_lt in Hix. rewrite Hix. simpl.
      apply no_sid_end_spec. exact Hopen.
    + apply ex_ev_spec. exists g, (EGov name "allow"). split; [assumption|]. simpl.
      rewrite String.eqb_refl. simpl. apply Nat.ltb_lt in Hgx. rewrite Hgx. simpl.
      apply andb_true_iff. split; [apply no_gov_between_spec; exact Hng|].
      apply no_end_between_spec. exact Hne.
Qed.

Lemma await_resume_spec : forall r,
  first_bad r (ok_await_resume r) = None <-> law_await_resume r.
Proof.
  intros r. rewrite first_bad_none. unfold law_await_resume. split.
  - intros H k n Hat. specialize (H _ _ Hat). simpl in H. apply ex_ev_spec in H.
    destruct H as [i [e [Hi He]]]. destruct e; try discriminate.
    apply andb_true_iff in He. destruct He as [He Hans]. apply andb_true_iff in He.
    destruct He as [He Hadm]. apply andb_true_iff in He. destruct He as [He Hno].
    apply andb_true_iff in He. destruct He as [Hn Hlt]. apply String.eqb_eq in Hn. subst.
    apply Nat.ltb_lt in Hlt. rewrite no_sid_end_spec in Hno.
    exists i, sid. split; [assumption|]. split; [assumption|]. split; [assumption|]. split.
    + apply ex_ev_spec in Hadm. destruct Hadm as [g [e [Hg He]]]. destruct e; try discriminate.
      bsimpl. exists g. auto.
    + apply ex_ev_spec in Hans. destruct Hans as [g [e [Hg He]]]. destruct e; try discriminate.
      apply andb_true_iff in He. destruct He as [He Hno2]. apply andb_true_iff in He.
      destruct He as [Hn2 Hlt2]. apply String.eqb_eq in Hn2. subst. apply Nat.ltb_lt in Hlt2.
      rewrite no_sid_end_spec in Hno2. exists g, decision. auto.
  - intros H k e Hat. destruct e; simpl; auto.
    destruct (H _ _ Hat) as [i [sid [Hik [Hati [Hopen [[g [Hig [Hgk Hatg]]] [g' [d [Hkg' [Hatg' Hno']]]]]]]]]].
    apply ex_ev_spec. exists i, (EStart sid name). split; [assumption|]. simpl.
    rewrite String.eqb_refl. apply Nat.ltb_lt in Hik. rewrite Hik. simpl.
    assert (no_sid_end_b r sid i k = true) as Hn by (apply no_sid_end_spec; exact Hopen).
    rewrite Hn. simpl. apply andb_true_iff. split.
    + apply ex_ev_spec. exists g, (EGov name "allow"). split; [assumption|]. simpl.
      rewrite String.eqb_refl. simpl. apply Nat.ltb_lt in Hig. apply Nat.ltb_lt in Hgk.
      rewrite Hig, Hgk. reflexivity.
    + apply ex_ev_spec. exists g', (EGov name d). split; [assumption|]. simpl.
      rewrite String.eqb_refl. apply Nat.ltb_lt in Hkg'. rewrite Hkg'. simpl.
      apply no_sid_end_spec. exact Hno'.
Qed.

Lemma branches_run_spec : forall p r,
  first_bad r (ok_branches_run p r) = None <-> law_branches_run p r.
Proof.
  intros p r. rewrite first_bad_none. unfold law_branches_run. split.
  - intros H Hs w sid q st a s Hat Hl Hk h Hh. specialize (H _ _ Hat). simpl in H.
    rewrite Hs in H. simpl in H. rewrite Hl, Hk in H. rewrite forallb_forall in H.
    specialize (H h Hh). apply ex_ev_spec in H. destruct H as [k [e [Hk' He]]].
    destruct e; try discriminate. bsimpl. exists k, sid0. auto.
  - intros H w e Hat. destruct e; simpl; auto.
    destruct (String.eqb (rc_outcome r) "success") eqn:Es; simpl; [|reflexivity].
    apply String.eqb_eq in Es. destruct (lookup p name) as [s|] eqn:Hl; auto.
    destruct (kind_class (ps_kind s)) as [c|] eqn:Hk; auto. destruct c; auto.
    apply forallb_forall. intros h Hh.
    destruct (H Es _ _ _ _ _ _ Hat Hl Hk h Hh) as [k [sid' [Hwk Hatk]]].
    apply ex_ev_spec. exists k, (EStart sid' h). split; [assumption|]. simpl.
    rewrite String.eqb_refl. apply Nat.ltb_lt in Hwk. rewrite Hwk. reflexivity.
Qed.

Lemma slip_closed_spec : forall r,
  first_bad r (ok_slip_closed r) = None <-> law_slip_closed r.
Proof.
  intros r. rewrite first_bad_none. unfold law_slip_closed. split.
  - intros H k n Hat. specialize (H _ _ Hat). simpl in H. apply andb_true_iff in H.
    destruct H as [Ha Hc]. split.
    + apply ex_ev_spec in Ha. destruct Ha as [g [e [Hg He]]]. destruct e; try discriminate.
      bsimpl. exists g. split; [assumption|]. subst. assumption.
    + apply ex_ev_spec in Hc. destruct Hc as [j [e [Hj He]]]. destruct e; try discriminate.
      * bsimpl. subst. exists j. split; [assumption|]. right. right. exists sid, arm.
        assumption.
      * bsimpl. subst. exists j. split; [assumption|]. right. left. exists decision.
        split; [assumption|]. intros Hd. subst. rewrite String.eqb_refl in *. discriminate.
      * bsimpl. subst. exists j. split; [assumption|]. left. exists status. assumption.
  - intros H k e Hat. destruct e; simpl; auto.
    destruct (H _ _ Hat) as [[g [Hg Hatg]] [j [Hj Hcl]]]. apply andb_true_iff. split.
    + apply ex_ev_spec. exists g, (EGov name "allow"). split; [assumption|]. simpl.
      rewrite !String.eqb_refl. apply Nat.ltb_lt in Hg. rewrite Hg. reflexivity.
    + apply ex_ev_spec. apply Nat.ltb_lt in Hj.
      destruct Hcl as [[st Hatj] | [[d [Hatj Hd]] | [sid [a Hatj]]]].
      * exists j, (EEffect name st). split; [assumption|]. simpl.
        rewrite String.eqb_refl. rewrite Hj. reflexivity.
      * exists j, (EGov name d). split; [assumption|]. simpl.
        rewrite String.eqb_refl. rewrite Hj.
        destruct (String.eqb d "allow") eqn:E; [apply String.eqb_eq in E; contradiction|].
        reflexivity.
      * exists j, (EEnd sid name "denied" a). split; [assumption|]. simpl.
        rewrite !String.eqb_refl. rewrite Hj. reflexivity.
Qed.

(** THE PER-LAW THEOREM: each check answers [None] exactly when its law holds. *)
Theorem check_spec : forall l p r, check l p r = None <-> law_holds l p r.
Proof.
  intros l p r. destruct l; simpl;
    try (rewrite witness_of_none);
    first [ apply check_pin_spec | apply check_kind_spec | apply planned_spec
          | apply one_start_spec | apply one_end_spec | apply closed_spec
          | apply input_bound_spec | apply branch_arm_spec | apply declared_arm_spec
          | apply flow_entered_spec | apply loop_entered_spec | apply on_failure_spec
          | apply failure_halts_spec | apply governed_spec | apply await_resume_spec
          | apply branches_run_spec | apply slip_closed_spec ].
Qed.

(* ================================================================= *)
(* The checker decides lawfulness                                     *)
(* ================================================================= *)

Lemma all_laws_complete : forall l, In l all_laws.
Proof. destruct l; simpl; tauto. Qed.

Lemma run_checks_ok : forall ls p r,
  run_checks ls p r = VOk <-> (forall l, In l ls -> check l p r = None).
Proof.
  induction ls as [|l rest IH]; intros p r; simpl.
  - split; [contradiction | reflexivity].
  - destruct (check l p r) as [[i n]|] eqn:E.
    + split; [discriminate|]. intros H. specialize (H l (or_introl eq_refl)). congruence.
    + rewrite IH. split.
      * intros H l' [Heq|Hin]; [subst; exact E | apply H; exact Hin].
      * intros H l' Hin. apply H. right. exact Hin.
Qed.

Lemma run_checks_violation : forall ls p r l i n,
  run_checks ls p r = VViolation l i n -> In l ls /\ check l p r = Some (i, n).
Proof.
  induction ls as [|l0 rest IH]; intros p r l i n H; simpl in H; [discriminate|].
  destruct (check l0 p r) as [[i0 n0]|] eqn:E.
  - inversion H; subst. split; [left; reflexivity | exact E].
  - apply IH in H. destruct H as [Hin Hc]. split; [right; exact Hin | exact Hc].
Qed.

(** SOUND AND COMPLETE: the checker answers [VOk] exactly for the runs that are lawful for
    their plan. *)
Theorem valid_run_ok_iff : forall p r, valid_run p r = VOk <-> lawful p r.
Proof.
  intros p r. unfold valid_run, lawful. rewrite run_checks_ok. split.
  - intros H l. apply check_spec. apply H. apply all_laws_complete.
  - intros H l _. apply check_spec. apply H.
Qed.

Corollary valid_run_sound : forall p r, valid_run p r = VOk -> lawful p r.
Proof. intros p r H. apply valid_run_ok_iff. exact H. Qed.

Corollary valid_run_complete : forall p r, lawful p r -> valid_run p r = VOk.
Proof. intros p r H. apply valid_run_ok_iff. exact H. Qed.

(** A reported violation is never spurious: the law it names is broken by the record. *)
Theorem valid_run_violation_breaks : forall p r l i n,
  valid_run p r = VViolation l i n -> ~ law_holds l p r.
Proof.
  intros p r l i n H Hl. apply run_checks_violation in H. destruct H as [_ Hc].
  apply check_spec in Hl. congruence.
Qed.

(** The verdict is one of the two answers, and a run that is not lawful is never [VOk]. *)
Corollary unlawful_never_ok : forall p r, ~ lawful p r -> valid_run p r <> VOk.
Proof. intros p r Hn Hok. apply Hn. apply valid_run_ok_iff. exact Hok. Qed.

(* ================================================================= *)
(* The laws the plan names, read off an accepted run                   *)
(* ================================================================= *)

(** A step starts only after every value it reads is bound. *)
Theorem accepted_input_bound : forall p r, valid_run p r = VOk -> law_input_bound p r.
Proof. intros p r H. exact (valid_run_sound p r H LInputBound). Qed.

(** Each step instance has exactly one start, and at most one end, which follows it; in a
    successful run it has exactly one end. *)
Theorem accepted_one_start_one_end : forall p r, valid_run p r = VOk ->
  law_one_start r /\ law_one_end r /\ law_closed r.
Proof.
  intros p r H. pose proof (valid_run_sound p r H) as L.
  exact (conj (L LOneStart) (conj (L LOneEnd) (L LClosed))).
Qed.

(** A branch takes the arm its decision recorded, and that arm is one the decide declares. *)
Theorem accepted_branch_arm : forall p r, valid_run p r = VOk ->
  law_branch_arm p r /\ law_declared_arm p r.
Proof.
  intros p r H. pose proof (valid_run_sound p r H) as L. exact (conj (L LBranchArm) (L LDeclaredArm)).
Qed.

(** [on failure] runs exactly when a step it guards fails. *)
Theorem accepted_on_failure : forall p r, valid_run p r = VOk -> law_on_failure p r.
Proof. intros p r H. exact (valid_run_sound p r H LOnFailure). Qed.

(** Every directive in the record is governed: it happens inside its step's open bracket and
    the last decision recorded for that step before it is an allow. *)
Theorem accepted_governed : forall p r, valid_run p r = VOk -> law_governed r.
Proof. intros p r H. exact (valid_run_sound p r H LGoverned). Qed.

(** The run's plan is the plan it pinned. *)
Theorem accepted_pinned : forall p r, valid_run p r = VOk ->
  exists h, pl_pin p = Some h /\ rc_pin r = Some h.
Proof. intros p r H. exact (valid_run_sound p r H LPin). Qed.

(** A kind outside the vocabulary is refused: no run of a plan carrying one is accepted. *)
Theorem unknown_kind_refused : forall p r s,
  In s (pl_steps p) -> kind_class (ps_kind s) = None -> valid_run p r <> VOk.
Proof.
  intros p r s Hin Hk Hok. pose proof (valid_run_sound p r Hok LKind) as L. simpl in L.
  exact (L s Hin Hk).
Qed.

(** Every vocabulary kind is classified, and only vocabulary kinds are. *)
Theorem kind_class_vocabulary : forall k, kind_class k <> None <-> In k step_kind_names.
Proof.
  intros k. unfold kind_class, step_kind_names. split.
  - destruct (find _ _) as [[k' c]|] eqn:E; [|congruence]. intros _.
    apply find_some in E. destruct E as [Hin Heq]. simpl in Heq. apply String.eqb_eq in Heq.
    subst. apply in_map_iff. exists (k, c). auto.
  - intros Hin. apply in_map_iff in Hin. destruct Hin as [[k' c] [Heq Hin]]. simpl in Heq.
    subst. destruct (find _ _) as [[k'' c']|] eqn:E; [congruence|].
    pose proof (find_none _ _ E _ Hin) as Hn. simpl in Hn.
    rewrite String.eqb_refl in Hn. discriminate.
Qed.

(** An injected engine fault of the first gate shape: a step that reads [x] starts while an
    instance of [x] is still running. The checker refuses it under [LInputBound] or an
    earlier law. *)
Theorem started_before_input_bound_refused : forall p r i sid n j sid' x,
  at_ r i (EStart sid n) -> In x (reads_of p n) -> j < i -> at_ r j (EStart sid' x) ->
  (forall k n' st a, j < k -> k < i -> ~ at_ r k (EEnd sid' n' st a)) ->
  valid_run p r <> VOk.
Proof.
  intros p r i sid n j sid' x Hi Hx Hj Hatj Hno Hok.
  pose proof (accepted_input_bound p r Hok) as L.
  destruct (L i sid n Hi x Hx) as [Ha _].
  destruct (Ha j sid' Hj Hatj) as [k [n' [st [a [H1 [H2 Hk]]]]]].
  exact (Hno k n' st a H1 H2 Hk).
Qed.

(** An injected engine fault of the second gate shape: a guarded step fails, the run succeeds,
    and no handler of its [on failure] runs after the failure in its window. Refused. *)
Theorem skipped_on_failure_refused : forall p r f sf g st a t,
  rc_outcome r = "success" -> at_ r f (EEnd sf g st a) -> is_failure st = true ->
  In t (catch_of p g) ->
  (forall k sid h, f < k -> at_ r k (EStart sid h) -> In t (handler_of p h) ->
     ~ no_end_between r t f k) ->
  valid_run p r <> VOk.
Proof.
  intros p r f sf g st a t Hs Hat Hf Ht Hno Hok.
  pose proof (accepted_on_failure p r Hok) as [_ Hb].
  destruct (Hb Hs f sf g st a Hat Hf t Ht) as [k [sid [h [Hk [Hatk [Hh Hn]]]]]].
  exact (Hno k sid h Hk Hatk Hh Hn).
Qed.

(** L2230: an accepted run's receipt is complete for every slipped effect: the slip follows a
    recorded allow for its step, and the record closes it with that step's outcome or a refusal. *)
Theorem accepted_slip_closed : forall p r, valid_run p r = VOk -> law_slip_closed r.
Proof. intros p r H. exact (valid_run_sound p r H LSlipClosed). Qed.

(** L2230: a dropped outcome is refused. A slip with no later effect outcome, no later non-allow
    decision and no later "denied" end for its step is never accepted, whatever the run's
    outcome. A "failed" end does not close it. *)
Theorem dropped_outcome_refused : forall p r k n,
  at_ r k (ESlip n) ->
  (forall j st, k < j -> ~ at_ r j (EEffect n st)) ->
  (forall j d, k < j -> at_ r j (EGov n d) -> d = "allow") ->
  (forall j sid a, k < j -> ~ at_ r j (EEnd sid n "denied" a)) ->
  valid_run p r <> VOk.
Proof.
  intros p r k n Hat Hno Hd Hde Hok.
  destruct (accepted_slip_closed p r Hok k n Hat) as [_ [j [Hj Hc]]].
  destruct Hc as [[st Hatj] | [[d [Hatj Hne]] | [sid [a Hatj]]]].
  - exact (Hno j st Hj Hatj).
  - exact (Hne (Hd j d Hj Hatj)).
  - exact (Hde j sid a Hj Hatj).
Qed.
