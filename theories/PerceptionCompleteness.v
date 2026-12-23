(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * PerceptionCompleteness: Invariant 9, every sense is in the record

    Governed perception, step 5b. The twin of [LedgerCompleteness] for the
    inbound half of the boundary. Invariant 9 (Perception Completeness,
    ruled 2026-10-05): every sense that influenced a run is in the
    hash-chained record with provenance and the record's timestamp; a sense
    that arrived while the machine could not run is recorded as late, never
    as absent; a refused sense is recorded as refused with its reason.

    Four groups of results over the reference fold of PerceptionMediation.v:

    1. No silent outcome ([perception_completeness]): the fold writes
       EXACTLY ONE row per input, and every row is a sense row -- the shape
       of [ledger_completeness] (every directive evaluation is StepOk or
       StepDenied, never nothing).

    2. Each outcome is a row with what the verifier needs: an admitted
       envelope is one [SenseAdmitted received_at late] row carrying the
       record's clock and the lateness against the kind's grade
       ([admitted_recorded]); a refused envelope is one [SenseRefused r] row
       with the kernel's reason ([refused_recorded]); on wake, a late sense
       is a [SenseLate] row (delivered, run_on_wake or the latest under
       coalesce), a skipped one a [SenseSkipped] row, a coalesced one a
       [SenseCoalesced into_seq] row ([late_recorded], [skipped_recorded],
       [coalesced_recorded]).

    3. The verifier's two cardinalities, as corollaries of
       [mediated_perception]: (a) every delivered sense has a preceding
       admission row for the same envelope ([every_delivery_has_admission]);
       (b) every delivery of a Granted kind has a preceding grant decision
       for that subscriber ([every_granted_delivery_has_grant]).

    4. The chain, and DETECTABLE ABSENCE (the P21 pattern of
       GrantLedgerCompleteness.v): the rows hash-chain through
       [LedgerConnection.trace_to_ledger] and every row has its entry
       ([perception_rows_chained]); a writer that SWALLOWS one row leaves a
       chain that still verifies ([suppressed_row_chain_verifies]) -- the
       integrity verifier cannot see the omission -- but the
       execution-derived expectation (the fold re-run over the inputs)
       differs from the record by count ([suppressed_row_detected]) and
       names the missing row at its position ([suppressed_row_named]).
       Only a verifier whose expectation is not the record can catch it;
       that is why CompletenessVerifier's cardinalities are derived from
       the run, never read back from the record.

    Dependencies: Prelude, Directives, TraceSemantics, RuntimeVocab,
    PerceptionMediation, LedgerConnection. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import TraceSemantics.
From MashinGov Require Import RuntimeVocab.
From MashinGov Require Import PerceptionMediation.
From MashinGov Require Import LedgerConnection.

From Coq Require Import List Bool Arith Lia String.
Import ListNotations.
(* string_scope is CLOSED here (Prelude opens it): [List.length] and [++] must be the list ones. *)
Close Scope string_scope.

Section PerceptionCompleteness.

  Variable latency_grade : string -> nat.
  Variable declared : list (string * SenseClass).

  Local Notation step := (perception_step latency_grade declared).
  Local Notation fold := (perception_fold latency_grade declared).
  Local Notation rows := (perception_rows latency_grade declared).
  Local Notation late_of := (is_late latency_grade).

  (* =============================================================== *)
  (* 1. No silent outcome                                             *)
  (* =============================================================== *)

  (** Exactly one row per input. *)
  Theorem perception_rows_length :
    forall inputs st, List.length (rows st inputs) = List.length inputs.
  Proof.
    induction inputs as [| i rest IH]; intros st.
    - reflexivity.
    - unfold perception_rows. cbn.
      destruct (step st i) as [se st'] eqn:Es.
      destruct (fold st' rest) as [tr st''] eqn:Ef. cbn.
      f_equal. specialize (IH st'). unfold perception_rows in IH. rewrite Ef in IH. exact IH.
  Qed.

  (** Every row is a sense row. *)
  Theorem perception_rows_all_sense :
    forall inputs st e, In e (rows st inputs) -> exists se, e = TE_Sense se.
  Proof.
    induction inputs as [| i rest IH]; intros st e Hin.
    - cbn in Hin. contradiction.
    - unfold perception_rows in Hin. cbn in Hin.
      destruct (step st i) as [se st'] eqn:Es.
      destruct (fold st' rest) as [tr st''] eqn:Ef. cbn in Hin.
      destruct Hin as [<- | Hin].
      + exists se. reflexivity.
      + apply (IH st'). unfold perception_rows. rewrite Ef. exact Hin.
  Qed.

  (** THE COMPLETENESS STATEMENT (the twin of [ledger_completeness]): a
      perception input produces exactly one recorded outcome -- there is no
      input on which the fold writes nothing, and nothing it writes is not
      a sense row. *)
  Theorem perception_completeness :
    forall inputs st,
      List.length (rows st inputs) = List.length inputs
      /\ (forall e, In e (rows st inputs) -> exists se, e = TE_Sense se).
  Proof.
    intros inputs st. split.
    - apply perception_rows_length.
    - intros e. apply perception_rows_all_sense.
  Qed.

  (* =============================================================== *)
  (* 2. Each outcome is a row carrying what the verifier needs        *)
  (* =============================================================== *)

  (** An admitted envelope is recorded as ONE admission row with the
      record's clock at arrival and its lateness against the kind's grade;
      the fold also remembers it (duplicate key and admitted identity). *)
  Theorem admitted_recorded :
    forall st ra env,
      RuntimeVocab.rv_admit_sense declared (ps_registry st) ra (ps_window st) (ps_seen st) env = Admit ->
      fst (step st (PIArrive ra env))
        = mk_sense_event (env_kind env) (env_sensor env) (env_seq env)
            (SenseAdmitted ra (late_of ra env))
      /\ ps_seen (snd (step st (PIArrive ra env))) = (env_sensor env, env_seq env) :: ps_seen st
      /\ ps_admitted (snd (step st (PIArrive ra env))) = env_id env :: ps_admitted st.
  Proof.
    intros st ra env Had. cbn. rewrite Had. cbn. auto.
  Qed.

  (** A refused envelope is recorded as ONE refusal row with the kernel's
      reason; the state is untouched (a refused sense is never "seen"). *)
  Theorem refused_recorded :
    forall st ra env r,
      RuntimeVocab.rv_admit_sense declared (ps_registry st) ra (ps_window st) (ps_seen st) env = Refuse r ->
      fst (step st (PIArrive ra env))
        = mk_sense_event (env_kind env) (env_sensor env) (env_seq env) (SenseRefused r)
      /\ snd (step st (PIArrive ra env)) = st.
  Proof.
    intros st ra env r Href. cbn. rewrite Href. cbn. auto.
  Qed.

  (** Every arrival is one of the two: the kernel's totality
      ([rv_admit_sense_total]) carried onto the record. *)
  Theorem arrival_recorded :
    forall st ra env,
      (fst (step st (PIArrive ra env))
         = mk_sense_event (env_kind env) (env_sensor env) (env_seq env)
             (SenseAdmitted ra (late_of ra env)))
      \/ (exists r, fst (step st (PIArrive ra env))
            = mk_sense_event (env_kind env) (env_sensor env) (env_seq env) (SenseRefused r)).
  Proof.
    intros st ra env.
    destruct (RuntimeVocab.rv_admit_sense_total declared (ps_registry st) ra (ps_window st) (ps_seen st) env)
      as [Had | [r Href]].
    - left. apply admitted_recorded. exact Had.
    - right. exists r. apply refused_recorded. exact Href.
  Qed.

  (** A sense that arrived beyond its kind's latency grade is recorded as
      LATE on its admission row -- never as absent. *)
  Theorem late_arrival_flagged :
    forall st ra env,
      RuntimeVocab.rv_admit_sense declared (ps_registry st) ra (ps_window st) (ps_seen st) env = Admit ->
      env_source_time env + latency_grade (env_kind env) < ra ->
      fst (step st (PIArrive ra env))
        = mk_sense_event (env_kind env) (env_sensor env) (env_seq env) (SenseAdmitted ra true).
  Proof.
    intros st ra env Had Hlate.
    destruct (admitted_recorded st ra env Had) as [Hrow _]. rewrite Hrow.
    unfold is_late. f_equal. f_equal.
    apply negb_true_iff. apply Nat.leb_gt. exact Hlate.
  Qed.

  (** A delivery to ANOTHER organization's subscriber is recorded as a
      delivery row with [granted = false] (GAP-6369): a refusal, never
      silence, whatever the fold's grant for that subscriber says. *)
  Theorem delivery_tenant_mismatch_recorded :
    forall st s k sn q ta tb,
      ta <> tb ->
      fst (step st (PIDeliver s (k, sn, q) ta tb))
        = mk_sense_event k sn q (SenseDelivered s false).
  Proof.
    intros st s k sn q ta tb Hne.
    change (fst (step st (PIDeliver s (k, sn, q) ta tb)))
      with (mk_sense_event k sn q
              (SenseDelivered s
                 (RuntimeVocab.rv_sense_delivery_allowed ta tb (deliverable st s (k, sn, q))))).
    rewrite (RuntimeVocab.rv_sense_delivery_mismatch_never_delivers ta tb _ Hne). reflexivity.
  Qed.

  (** Within ONE organization the delivery row's bit is exactly the fold's
      grant: the tenant check neither narrows nor widens it. *)
  Theorem delivery_in_tenant_recorded :
    forall st s k sn q t,
      fst (step st (PIDeliver s (k, sn, q) t t))
        = mk_sense_event k sn q (SenseDelivered s (deliverable st s (k, sn, q))).
  Proof.
    intros st s k sn q t.
    change (fst (step st (PIDeliver s (k, sn, q) t t)))
      with (mk_sense_event k sn q
              (SenseDelivered s
                 (RuntimeVocab.rv_sense_delivery_allowed t t (deliverable st s (k, sn, q))))).
    rewrite RuntimeVocab.rv_sense_delivery_match_is_grant. reflexivity.
  Qed.

  (** On wake under run_on_wake, each late sense is a delivery row marked
      late, under the grant decision. *)
  Theorem late_recorded :
    forall st s k sn q latest,
      fst (step st (PICatchUp s (k, sn, q) RunOnWake latest))
        = mk_sense_event k sn q (SenseLate s (deliverable st s (k, sn, q))).
  Proof. intros. reflexivity. Qed.

  (** Under skip, each late sense is a row saying the machine was not run
      for it. *)
  Theorem skipped_recorded :
    forall st s k sn q latest,
      fst (step st (PICatchUp s (k, sn, q) Skip latest))
        = mk_sense_event k sn q (SenseSkipped s).
  Proof. intros. reflexivity. Qed.

  (** Under coalesce, each replaced individual is a row naming the seq that
      replaced it, and the latest is delivered late. *)
  Theorem coalesced_recorded :
    forall st s k sn q latest,
      q <> latest ->
      fst (step st (PICatchUp s (k, sn, q) Coalesce latest))
        = mk_sense_event k sn q (SenseCoalesced s latest).
  Proof.
    intros st s k sn q latest Hne. cbn.
    destruct (Nat.eqb q latest) eqn:E.
    - apply Nat.eqb_eq in E. contradiction.
    - reflexivity.
  Qed.

  Theorem coalesce_latest_delivered :
    forall st s k sn latest,
      fst (step st (PICatchUp s (k, sn, latest) Coalesce latest))
        = mk_sense_event k sn latest (SenseLate s (deliverable st s (k, sn, latest))).
  Proof. intros. cbn. rewrite Nat.eqb_refl. reflexivity. Qed.

  (** Catch-up never loses a sense silently: whatever the policy, one late
      sense is exactly one of the three catch-up rows. *)
  Theorem catch_up_recorded :
    forall st s k sn q policy latest,
      exists outcome,
        fst (step st (PICatchUp s (k, sn, q) policy latest)) = mk_sense_event k sn q outcome
        /\ match outcome with
           | SenseLate _ _ | SenseSkipped _ | SenseCoalesced _ _ => True
           | _ => False
           end.
  Proof.
    intros st s k sn q policy latest. destruct policy; cbn.
    - eexists. split; [reflexivity | exact I].
    - destruct (Nat.eqb q latest); eexists; split; try reflexivity; exact I.
    - eexists. split; [reflexivity | exact I].
  Qed.

  (* =============================================================== *)
  (* 3. The verifier's two cardinalities                              *)
  (* =============================================================== *)

  (** (a) Every delivered sense has a preceding ingress decision: an
      admission row for exactly its (kind, sensor, seq), written because the
      kernel admitted that envelope. Timely deliveries and late (on-wake)
      deliveries alike. *)
  Theorem every_delivery_has_admission :
    forall registry window inputs (l1 l2 : list TraceEvent) se s,
      rows (initial_state registry window) inputs = (l1 ++ TE_Sense se :: l2)%list ->
      (se_outcome se = SenseDelivered s true \/ se_outcome se = SenseLate s true) ->
      exists ra late env seen,
        In (admission_row (sense_id se) ra late) l1
        /\ env_id env = sense_id se
        /\ RuntimeVocab.rv_admit_sense declared registry ra window seen env = Admit.
  Proof.
    intros registry window inputs l1 l2 se s Hrows Hout.
    assert (Hcons : consumer_of se = Some s).
    { unfold consumer_of. destruct Hout as [H | H]; rewrite H; reflexivity. }
    exact (proj1 (mediated_perception latency_grade declared registry window inputs l1 l2 se s Hrows Hcons)).
  Qed.

  (** (b) Every delivery of a GRANTED kind has a preceding grant decision
      for that subscriber: a subscription row for that kind granting that
      machine, written because the kernel's effective-capability gate on
      the `sense.<kind>` verb answered true for the machine's declared and
      denied sets. *)
  Theorem every_granted_delivery_has_grant :
    forall registry window inputs (l1 l2 : list TraceEvent) se s,
      rows (initial_state registry window) inputs = (l1 ++ TE_Sense se :: l2)%list ->
      (se_outcome se = SenseDelivered s true \/ se_outcome se = SenseLate s true) ->
      RuntimeVocab.rv_kind_class declared (se_kind se) = Some Granted ->
      exists sn q allowed denied,
        In (TE_Sense (mk_sense_event (se_kind se) sn q (SenseSubscribed s true))) l1
        /\ RuntimeVocab.rv_cap_effective (RuntimeVocab.rv_sense_verb (se_kind se)) allowed denied = true.
  Proof.
    intros registry window inputs l1 l2 se s Hrows Hout Hclass.
    assert (Hcons : consumer_of se = Some s).
    { unfold consumer_of. destruct Hout as [H | H]; rewrite H; reflexivity. }
    destruct (proj2 (mediated_perception latency_grade declared registry window inputs l1 l2 se s Hrows Hcons))
      as [sn [q [al [dn [Hin Hg]]]]].
    exists sn, q, al, dn. split; [exact Hin |].
    unfold RuntimeVocab.rv_sense_subscription_allowed in Hg. rewrite Hclass in Hg. exact Hg.
  Qed.

  (* =============================================================== *)
  (* 4. The chain, and detectable absence                             *)
  (* =============================================================== *)

  Variable Hash : Type.
  Variable genesis_hash : Hash.
  Variable EventData : Type.
  Variable compute_hash : EventData -> Hash -> Hash.
  Variable encode_event : TraceEvent -> EventData.

  Local Notation ledger_of :=
    (trace_to_ledger Hash genesis_hash EventData compute_hash encode_event).
  Local Notation valid :=
    (ledger_valid Hash genesis_hash EventData compute_hash encode_event).

  (** The rows hash-chain, and every row has its entry (Invariant 9 on the
      honest record: every sense outcome is in the hash-chained record). *)
  Theorem perception_rows_chained :
    forall inputs st,
      valid (ledger_of (rows st inputs))
      /\ (forall e, In e (rows st inputs) ->
            exists entry, In entry (ledger_of (rows st inputs))
                          /\ le_event Hash EventData entry = e).
  Proof.
    intros inputs st. split.
    - apply trace_to_ledger_valid.
    - intros e Hin. apply ledger_complete. exact Hin.
  Qed.

  (** The ORACLE: the execution-derived expectation is the fold re-run over
      the inputs from the run's start; the record-under-test is whatever was
      persisted. The two must coincide. *)
  Definition expected_rows (registry : list SensorScope) (window : nat)
    (inputs : list PerceptionInput) : list TraceEvent :=
    rows (initial_state registry window) inputs.

  Definition perception_record_complete (registry : list SensorScope) (window : nat)
    (inputs : list PerceptionInput) (record : list TraceEvent) : Prop :=
    record = expected_rows registry window inputs.

  (** GREEN: the honest writer passes. *)
  Theorem perception_oracle_green :
    forall registry window inputs,
      perception_record_complete registry window inputs (expected_rows registry window inputs).
  Proof. intros. reflexivity. Qed.

  (** The faithful shape of a swallowed write: the fold ran (the input was
      decided, the state advanced), but the writer never emitted the n-th
      row; the record it leaves is the other rows, hash-linked straight
      over the gap. *)
  Definition suppressed_record (registry : list SensorScope) (window : nat)
    (inputs : list PerceptionInput) (n : nat) : list TraceEvent :=
    firstn n (expected_rows registry window inputs)
    ++ skipn (S n) (expected_rows registry window inputs).

  (** 1. The chain over what WAS recorded still verifies: an integrity
      verifier holding only the record reports VALID. *)
  Theorem suppressed_row_chain_verifies :
    forall registry window inputs n,
      valid (ledger_of (suppressed_record registry window inputs n)).
  Proof. intros. apply trace_to_ledger_valid. Qed.

  Lemma firstn_skipn_S_length :
    forall (l : list TraceEvent) n,
      n < List.length l ->
      List.length (firstn n l ++ skipn (S n) l) = List.length l - 1.
  Proof.
    intros l n Hn. rewrite app_length, firstn_length, skipn_length. lia.
  Qed.

  (** 2. The oracle goes red: the expectation has one MORE row than the
      record (count-based, robust to duplicate rows). *)
  Theorem suppressed_row_detected :
    forall registry window inputs n,
      n < List.length inputs ->
      ~ perception_record_complete registry window inputs
          (suppressed_record registry window inputs n).
  Proof.
    intros registry window inputs n Hn Hcomplete.
    unfold perception_record_complete, suppressed_record in Hcomplete.
    apply (f_equal (@List.length TraceEvent)) in Hcomplete.
    assert (Hlen : n < List.length (expected_rows registry window inputs)).
    { unfold expected_rows. rewrite perception_rows_length. exact Hn. }
    rewrite firstn_skipn_S_length in Hcomplete by exact Hlen.
    lia.
  Qed.

  (** 3. The oracle NAMES the omission: the n-th expected row exists (it is
      a sense row the fold wrote for the n-th input) and the record
      decomposes around exactly it. *)
  Theorem suppressed_row_named :
    forall registry window inputs n,
      n < List.length inputs ->
      exists se,
        nth_error (expected_rows registry window inputs) n = Some (TE_Sense se)
        /\ expected_rows registry window inputs
           = firstn n (expected_rows registry window inputs)
             ++ TE_Sense se :: skipn (S n) (expected_rows registry window inputs).
  Proof.
    intros registry window inputs n Hn.
    assert (Hlen : n < List.length (expected_rows registry window inputs)).
    { unfold expected_rows. rewrite perception_rows_length. exact Hn. }
    destruct (nth_error (expected_rows registry window inputs) n) as [e |] eqn:He.
    - assert (Hin : In e (expected_rows registry window inputs)).
      { eapply nth_error_In. exact He. }
      destruct (perception_rows_all_sense inputs (initial_state registry window) e Hin) as [se ->].
      exists se. split; [reflexivity |].
      rewrite <- (firstn_skipn n (expected_rows registry window inputs)) at 1.
      f_equal.
      destruct (skipn n (expected_rows registry window inputs)) as [| x tl] eqn:Esk.
      + exfalso.
        pose proof (skipn_length n (expected_rows registry window inputs)) as Hsl.
        rewrite Esk in Hsl. cbn in Hsl. lia.
      + assert (Hx : nth_error (expected_rows registry window inputs) n = Some x).
        { rewrite <- (firstn_skipn n (expected_rows registry window inputs)).
          rewrite nth_error_app2 by (rewrite firstn_length; lia).
          rewrite firstn_length. rewrite Nat.min_l by lia. rewrite Nat.sub_diag.
          rewrite Esk. reflexivity. }
        rewrite He in Hx. injection Hx as ->.
        f_equal.
        rewrite <- (firstn_skipn n (expected_rows registry window inputs)) at 1.
        rewrite skipn_app. rewrite firstn_length. rewrite Nat.min_l by lia.
        replace (S n - n) with 1 by lia.
        rewrite skipn_all2 by (rewrite firstn_length; lia). cbn.
        rewrite Esk. reflexivity.
    - exfalso. apply nth_error_None in He. lia.
  Qed.

  (** THE BUNDLE (the G12 shape for perception): the honest record is
      complete; a suppressed row leaves a record whose chain still
      verifies, which the execution-derived oracle nonetheless detects and
      names. Intact-but-incomplete is caught here by the independent
      expectation; complete-but-tampered is caught by the chain
      ([ledger_tamper_detected]). *)
  Theorem perception_oracle :
    forall registry window inputs n,
      n < List.length inputs ->
      perception_record_complete registry window inputs (expected_rows registry window inputs)
      /\ valid (ledger_of (suppressed_record registry window inputs n))
      /\ ~ perception_record_complete registry window inputs
             (suppressed_record registry window inputs n)
      /\ exists se, nth_error (expected_rows registry window inputs) n = Some (TE_Sense se).
  Proof.
    intros registry window inputs n Hn. repeat split.
    - apply suppressed_row_chain_verifies.
    - apply suppressed_row_detected. exact Hn.
    - destruct (suppressed_row_named registry window inputs n Hn) as [se [He _]].
      exists se. exact He.
  Qed.

End PerceptionCompleteness.

(* ================================================================= *)
(* Invariant 9, combined statement                                     *)
(* ================================================================= *)

(** ** Invariant 9 (Perception Completeness)

    Every perception input is exactly one recorded sense row; an admitted
    envelope's row carries the record's clock and its lateness; a refused
    envelope's row carries the reason; late, skipped and coalesced senses
    are rows; a delivery across an organization boundary is a refused row;
    every delivery has its admission row and every granted
    delivery its grant row earlier in the record; the rows chain; and a
    swallowed row is detected and named against the execution. *)
Theorem invariant_9_perception_completeness :
  forall (latency_grade : string -> nat) (declared : list (string * SenseClass)) inputs st,
    List.length (perception_rows latency_grade declared st inputs) = List.length inputs
    /\ (forall e, In e (perception_rows latency_grade declared st inputs) -> exists se, e = TE_Sense se).
Proof. intros. apply perception_completeness. Qed.

(* ================================================================= *)
(* Summary                                                             *)
(* ================================================================= *)

(** ** Summary

    | Result                              | What It Says                                                 |
    |-------------------------------------|--------------------------------------------------------------|
    | perception_completeness             | One row per input, every row a sense row (no silence)        |
    | admitted_recorded                   | An admitted envelope: one row with received_at + late flag   |
    | refused_recorded                    | Refused: one row with the kernel's reason                    |
    | arrival_recorded                    | Every arrival is one of the two (totality on the record)     |
    | late_arrival_flagged                | Beyond the grade: recorded late, never absent                |
    | delivery_tenant_mismatch_recorded   | Another organization's subscriber: a granted=false row       |
    | delivery_in_tenant_recorded         | Same organization: the row's bit is the fold's grant         |
    | late/skipped/coalesced_recorded     | Catch-up outcomes are rows                                   |
    | catch_up_recorded                   | No policy loses a sense silently                             |
    | every_delivery_has_admission        | Cardinality (a): delivery -> prior admission row (Admit)     |
    | every_granted_delivery_has_grant    | Cardinality (b): granted delivery -> prior grant row (true)  |
    | perception_rows_chained             | The rows chain and every row has its entry                   |
    | suppressed_row_chain_verifies       | Swallowed row: the chain STILL verifies                      |
    | suppressed_row_detected             | ...and the execution-derived oracle goes red                 |
    | suppressed_row_named                | ...and names WHAT is missing and WHERE                       |
    | perception_oracle                   | The bundle                                                   |
    | invariant_9_perception_completeness | Combined Inv 9 statement                                     | *)
