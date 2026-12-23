(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * PerceptionMediation: every consumed sense was admitted first

    Governed perception, step 5b (docs/architecture/2026-10-05_ADR_GOVERNED_PERCEPTION.md,
    docs/plans/2026-10-05_GOVERNED_PERCEPTION_PLAN.md). The inbound twin of
    [IntentEffectCorrespondence]: where that module proves every EFFECT in a
    mediated trace is preceded by a passing governance check, this one proves
    every SENSE a machine consumes is preceded by an ADMITTING decision for
    that very envelope -- a [SenseAdmitted] row produced by
    [RuntimeVocab.rv_admit_sense] answering [Admit] -- and by a granting
    subscription row for the consuming machine.

    THE MODEL (the smallest the completeness fold already implies).

    The trace model of TraceSemantics.v has no notion of a step consuming an
    input value: a machine's inputs arrive through the environment choices
    implicit in [trace_of]. So "consumed" is defined here the way the fold
    records it: a sense is consumed by subscriber [s] exactly when the bus
    DELIVERED it to [s] under a positive grant decision -- a
    [SenseDelivered s true] row (timely) or a [SenseLate s true] row (on
    wake). That row is what the runtime writes at the moment the handler's
    [event] binding is populated (ADR runtime row "EventBus: at delivery:
    the existing decision gains sense_id"), so it is the consumption point
    the record already carries; nothing weaker would be visible to the
    verifier and nothing stronger exists in the record.

    The perception fold [perception_fold] is the reference ingress-and-bus
    loop: it consumes a stream of [PerceptionInput]s (an envelope arriving,
    a machine subscribing, the bus delivering, catch-up on wake) against a
    state (sensor registry, freshness window, accepted (sensor, seq) pairs,
    the admitted sense identities, the granted subscriptions) and emits
    EXACTLY ONE [TE_Sense] row per input. The admission decision inside it is
    the extracted [RuntimeVocab.rv_admit_sense]; the grant decision is the
    extracted [RuntimeVocab.rv_sense_subscription_allowed]. Fail-closed by
    construction: a delivery for an identity the fold never admitted, or to
    a machine it never granted, is recorded with [granted = false] and is
    therefore not a consumption.

    Two layers, as in IntentEffectCorrespondence:

    - [perception_mediated]: the TRACE-LEVEL discipline (a fixpoint that
      tracks the admitted identities and the granted subscriptions seen so
      far, and demands both at every consumption row). Pure list predicate;
      no fold involved.
    - [perception_fold_mediated]: the fold only ever produces mediated
      traces (the bridge), and [admission_row_from_admit]: an admission row
      in a fold-produced trace exists only because [rv_admit_sense] answered
      [Admit] on that envelope.

    [mediated_perception] composes them: in the trace the reference fold
    produces, every consumed sense has, EARLIER in the same trace, an
    admission row for its identity whose decision was [Admit], and a
    subscription row granting its consumer that kind.

    Dependencies: Prelude, Directives, Governance, TraceSemantics, RuntimeVocab. *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import TraceSemantics.
From MashinGov Require Import RuntimeVocab.

From Coq Require Import List Bool Arith String.
Import ListNotations.
Open Scope string_scope.

(* ================================================================= *)
(* Sense identity                                                      *)
(* ================================================================= *)

(** The identity of a sense in the record: (kind, sensor, seq). Contract
    section 7: senses from one sensor are ordered by seq, and (sensor, seq)
    is the duplicate key; the kind completes the identity the verifier
    counts on. *)
Definition SenseId : Type := (string * string * nat)%type.

Definition sense_id (se : SenseEvent) : SenseId :=
  (se_kind se, se_sensor se, se_seq se).

Definition env_id (env : SenseEnvelope) : SenseId :=
  (env_kind env, env_sensor env, env_seq env).

Definition sense_id_eqb (a b : SenseId) : bool :=
  match a, b with
  | (k1, s1, q1), (k2, s2, q2) =>
      andb (String.eqb k1 k2) (andb (String.eqb s1 s2) (Nat.eqb q1 q2))
  end.

Lemma sense_id_eqb_eq : forall a b, sense_id_eqb a b = true <-> a = b.
Proof.
  intros [[k1 s1] q1] [[k2 s2] q2]. unfold sense_id_eqb. split.
  - intros H.
    apply andb_true_iff in H. destruct H as [Hk H].
    apply andb_true_iff in H. destruct H as [Hs Hq].
    apply String.eqb_eq in Hk. apply String.eqb_eq in Hs. apply Nat.eqb_eq in Hq.
    subst. reflexivity.
  - intros H. injection H as -> -> ->.
    rewrite String.eqb_refl, String.eqb_refl, Nat.eqb_refl. reflexivity.
Qed.

(** Membership in the admitted set / the granted-subscription set. *)
Definition admitted (adm : list SenseId) (id : SenseId) : bool :=
  existsb (sense_id_eqb id) adm.

Definition subscribed (subs : list (string * string)) (s k : string) : bool :=
  existsb (fun p => andb (String.eqb (fst p) s) (String.eqb (snd p) k)) subs.

Lemma admitted_cons :
  forall x adm id, admitted (x :: adm) id = orb (sense_id_eqb id x) (admitted adm id).
Proof. reflexivity. Qed.

Lemma subscribed_cons :
  forall s' k' subs s k,
    subscribed ((s', k') :: subs) s k
      = orb (andb (String.eqb s' s) (String.eqb k' k)) (subscribed subs s k).
Proof. reflexivity. Qed.

(** Every record is its own constructor application (eta). *)
Lemma sense_event_eta :
  forall se, se = mk_sense_event (se_kind se) (se_sensor se) (se_seq se) (se_outcome se).
Proof. destruct se; reflexivity. Qed.

(* ================================================================= *)
(* Consumption                                                         *)
(* ================================================================= *)

(** A sense is CONSUMED by a subscriber when the bus delivered it under a
    positive grant decision, timely or on wake. A [granted = false] delivery
    row is a recorded refusal (contract section 13), not a consumption. *)
Definition consumer_of (se : SenseEvent) : option string :=
  match se_outcome se with
  | SenseDelivered s true => Some s
  | SenseLate s true => Some s
  | _ => None
  end.

Definition is_consumption (se : SenseEvent) : bool :=
  match consumer_of se with Some _ => true | None => false end.

(** A late row with [granted = false] is NOT a consumption: the sense it
    names was not consumed by that row. This is also the row the runtime
    writes for a delivered sense that reached a subscriber which could not
    run (paused, released, the server paused: GAP-6370, ruled 2026-10-06,
    the hold reuses [SenseLate] with a reason field rather than an eighth
    kind). The sense stays pending, and its consumption, when the subscriber
    wakes, is its own [SenseLate s true] row, which [mediated_perception]
    then holds to an admission and a grant like any other. *)
Theorem late_ungranted_not_consumed :
  forall k sn q s, consumer_of (mk_sense_event k sn q (SenseLate s false)) = None.
Proof. reflexivity. Qed.

(* ================================================================= *)
(* The trace-level discipline                                          *)
(* ================================================================= *)

(** [trace_perception_mediated adm subs trace]: walking the trace with the
    admitted identities and granted subscriptions seen so far, every
    consumption row names an identity already admitted AND a (subscriber,
    kind) already granted. Admission rows extend [adm]; granting
    subscription rows extend [subs]; every other event (governance checks,
    effects, refusals, skips, coalescences, refused deliveries) is
    transparent. The perception twin of [IntentEffectCorrespondence.trace_mediated]. *)
Fixpoint trace_perception_mediated
  (adm : list SenseId) (subs : list (string * string)) (trace : list TraceEvent) : Prop :=
  match trace with
  | nil => True
  | TE_Sense se :: rest =>
      match se_outcome se with
      | SenseAdmitted _ _ => trace_perception_mediated (sense_id se :: adm) subs rest
      | SenseSubscribed s true =>
          trace_perception_mediated adm ((s, se_kind se) :: subs) rest
      | SenseDelivered s true =>
          admitted adm (sense_id se) = true /\ subscribed subs s (se_kind se) = true
          /\ trace_perception_mediated adm subs rest
      | SenseLate s true =>
          admitted adm (sense_id se) = true /\ subscribed subs s (se_kind se) = true
          /\ trace_perception_mediated adm subs rest
      | _ => trace_perception_mediated adm subs rest
      end
  | _ :: rest => trace_perception_mediated adm subs rest
  end.

Definition perception_mediated (trace : list TraceEvent) : Prop :=
  trace_perception_mediated nil nil trace.

Lemma perception_mediated_nil : perception_mediated nil.
Proof. exact I. Qed.

(** The admission row for an identity, as the trace carries it. *)
Definition admission_row (id : SenseId) (ra : nat) (late : bool) : TraceEvent :=
  match id with
  | (k, s, q) => TE_Sense (mk_sense_event k s q (SenseAdmitted ra late))
  end.

(** A granting subscription row for subscriber [s] and kind [k]. The fold
    writes the inapplicable sensor / seq as "" / 0; the trace-level fact
    quantifies over them so it does not depend on that convention. *)
Definition subscription_row_in (s k : string) (l : list TraceEvent) : Prop :=
  exists sn q, In (TE_Sense (mk_sense_event k sn q (SenseSubscribed s true))) l.

(** In a mediated trace, every consumption row is preceded by an admission
    row for its identity (or the identity was admitted before the trace
    began) and by a granting subscription row for its consumer and kind (or
    the subscription was granted before the trace began). Pure list fact. *)
Theorem mediated_consumption_has_admission :
  forall l1 se l2 adm subs,
    trace_perception_mediated adm subs (l1 ++ TE_Sense se :: l2) ->
    is_consumption se = true ->
    (admitted adm (sense_id se) = true \/
     exists ra late, In (admission_row (sense_id se) ra late) l1).
Proof.
  induction l1 as [| ev l1' IH]; intros se l2 adm subs H Hcons.
  - (* the consumption row heads the trace *)
    cbn in H. unfold is_consumption, consumer_of in Hcons.
    destruct (se_outcome se) as [| | s g | s g | s g | s | s n] eqn:Eo; try discriminate Hcons.
    + destruct g; [| discriminate Hcons]. destruct H as [Ha _]. left. exact Ha.
    + destruct g; [| discriminate Hcons]. destruct H as [Ha _]. left. exact Ha.
  - (* an earlier event *)
    destruct ev as [stage b | tag | se'].
    + cbn in H. destruct (IH se l2 adm subs H Hcons) as [Ha | [ra [late Hin]]].
      * left. exact Ha.
      * right. exists ra, late. right. exact Hin.
    + cbn in H. destruct (IH se l2 adm subs H Hcons) as [Ha | [ra [late Hin]]].
      * left. exact Ha.
      * right. exists ra, late. right. exact Hin.
    + cbn in H.
      destruct (se_outcome se') as [ra' late' | r | s' g' | s' g' | s' g' | s' | s' n'] eqn:Eo'.
      * (* an admission row heads: the admitted set grew *)
        destruct (IH se l2 (sense_id se' :: adm) subs H Hcons) as [Ha | [ra [late Hin]]].
        -- rewrite admitted_cons in Ha. apply orb_true_iff in Ha.
           destruct Ha as [Heq | Ha].
           ++ (* this very row is the admission of our identity *)
              apply sense_id_eqb_eq in Heq. right. exists ra', late'. left.
              rewrite Heq. unfold admission_row, sense_id. cbn.
              rewrite <- Eo'. rewrite <- (sense_event_eta se'). reflexivity.
           ++ left. exact Ha.
        -- right. exists ra, late. right. exact Hin.
      * destruct (IH se l2 adm subs H Hcons) as [Ha | [ra [late Hin]]];
          [left; exact Ha | right; exists ra, late; right; exact Hin].
      * destruct g'.
        -- destruct (IH se l2 adm ((s', se_kind se') :: subs) H Hcons) as [Ha | [ra [late Hin]]];
             [left; exact Ha | right; exists ra, late; right; exact Hin].
        -- destruct (IH se l2 adm subs H Hcons) as [Ha | [ra [late Hin]]];
             [left; exact Ha | right; exists ra, late; right; exact Hin].
      * destruct g'.
        -- destruct H as [_ [_ H]].
           destruct (IH se l2 adm subs H Hcons) as [Ha | [ra [late Hin]]];
             [left; exact Ha | right; exists ra, late; right; exact Hin].
        -- destruct (IH se l2 adm subs H Hcons) as [Ha | [ra [late Hin]]];
             [left; exact Ha | right; exists ra, late; right; exact Hin].
      * destruct g'.
        -- destruct H as [_ [_ H]].
           destruct (IH se l2 adm subs H Hcons) as [Ha | [ra [late Hin]]];
             [left; exact Ha | right; exists ra, late; right; exact Hin].
        -- destruct (IH se l2 adm subs H Hcons) as [Ha | [ra [late Hin]]];
             [left; exact Ha | right; exists ra, late; right; exact Hin].
      * destruct (IH se l2 adm subs H Hcons) as [Ha | [ra [late Hin]]];
          [left; exact Ha | right; exists ra, late; right; exact Hin].
      * destruct (IH se l2 adm subs H Hcons) as [Ha | [ra [late Hin]]];
          [left; exact Ha | right; exists ra, late; right; exact Hin].
Qed.

Theorem mediated_consumption_has_subscription :
  forall l1 se l2 adm subs s,
    trace_perception_mediated adm subs (l1 ++ TE_Sense se :: l2) ->
    consumer_of se = Some s ->
    (subscribed subs s (se_kind se) = true \/
     subscription_row_in s (se_kind se) l1).
Proof.
  induction l1 as [| ev l1' IH]; intros se l2 adm subs s H Hcons.
  - cbn in H. unfold consumer_of in Hcons.
    destruct (se_outcome se) as [| | s' g | s' g | s' g | s' | s' n] eqn:Eo; try discriminate Hcons.
    + destruct g; [| discriminate Hcons]. injection Hcons as ->. destruct H as [_ [Hs _]]. left. exact Hs.
    + destruct g; [| discriminate Hcons]. injection Hcons as ->. destruct H as [_ [Hs _]]. left. exact Hs.
  - destruct ev as [stage b | tag | se'].
    + cbn in H. destruct (IH se l2 adm subs s H Hcons) as [Hs | Hin];
        [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
    + cbn in H. destruct (IH se l2 adm subs s H Hcons) as [Hs | Hin];
        [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
    + cbn in H.
      destruct (se_outcome se') as [ra' late' | r | s' g' | s' g' | s' g' | s' | s' n'] eqn:Eo'.
      * destruct (IH se l2 (sense_id se' :: adm) subs s H Hcons) as [Hs | Hin];
          [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
      * destruct (IH se l2 adm subs s H Hcons) as [Hs | Hin];
          [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
      * destruct g'.
        -- destruct (IH se l2 adm ((s', se_kind se') :: subs) s H Hcons) as [Hs | Hin].
           ++ rewrite subscribed_cons in Hs. apply orb_true_iff in Hs.
              destruct Hs as [Heq | Hs].
              ** apply andb_true_iff in Heq. destruct Heq as [H1 H2].
                 apply String.eqb_eq in H1. apply String.eqb_eq in H2.
                 right. exists (se_sensor se'), (se_seq se'). left.
                 rewrite <- H2, <- H1, <- Eo'. rewrite <- (sense_event_eta se'). reflexivity.
              ** left. exact Hs.
           ++ right. destruct Hin as [sn [q Hin]]. exists sn, q. right. exact Hin.
        -- destruct (IH se l2 adm subs s H Hcons) as [Hs | Hin];
             [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
      * destruct g'.
        -- destruct H as [_ [_ H]].
           destruct (IH se l2 adm subs s H Hcons) as [Hs | Hin];
             [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
        -- destruct (IH se l2 adm subs s H Hcons) as [Hs | Hin];
             [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
      * destruct g'.
        -- destruct H as [_ [_ H]].
           destruct (IH se l2 adm subs s H Hcons) as [Hs | Hin];
             [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
        -- destruct (IH se l2 adm subs s H Hcons) as [Hs | Hin];
             [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
      * destruct (IH se l2 adm subs s H Hcons) as [Hs | Hin];
          [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
      * destruct (IH se l2 adm subs s H Hcons) as [Hs | Hin];
          [left; exact Hs | right; destruct Hin as [sn [q Hin]]; exists sn, q; right; exact Hin].
Qed.

(* ================================================================= *)
(* The perception fold: the reference ingress-and-bus loop             *)
(* ================================================================= *)

(** The inputs the loop consumes. [PIArrive] is an envelope at the door
    with the record's clock reading; [PISubscribe] a machine subscribing to
    a kind under its document's allowed / denied sets; [PIDeliver] the bus
    attempting a timely delivery of an admitted identity to a subscriber,
    carrying the ADMISSION's organization and the SUBSCRIBER's (GAP-6369:
    the row's granted bit is [RuntimeVocab.rv_sense_delivery_allowed] over
    the two tenants and the grant, so another organization's subscriber is
    a recorded refusal); [PICatchUp] the scheduler handling, on wake, one
    sense that arrived while the subscriber could not run, under the
    subscription's policy and with the latest seq of the burst (for
    coalesce). The wake's inbox is filtered by organization before it is
    asked (ruling 2026-10-06, bus door lane item 7), so [PICatchUp] carries
    no tenant: a sense of another organization is never pending for it. *)
Inductive PerceptionInput :=
  | PIArrive    (received_at : nat) (env : SenseEnvelope)
  | PISubscribe (subscriber kind : string) (allowed denied : list string)
  | PIDeliver   (subscriber : string) (id : SenseId) (env_tenant sub_tenant : string)
  | PICatchUp   (subscriber : string) (id : SenseId) (policy : CatchUpPolicy) (latest_seq : nat).

(** The loop state. Registry and window are read by the admission
    decision and never written by the fold (registration, rotation and
    revocation are chain events of their own: SensorAuthenticity.v). *)
Record PState := mk_pstate {
  ps_registry : list SensorScope;
  ps_window   : nat;
  ps_seen     : list (string * nat);
  ps_admitted : list SenseId;
  ps_subs     : list (string * string);
}.

Section PerceptionFold.

  (** The latency grade of a kind, in record-clock ticks (the population
      registry carries it beside the kind; the model abstracts it). A sense
      is LATE against its grade when it arrives after source_time + grade. *)
  Variable latency_grade : string -> nat.

  (** The declared vocabulary the host holds for the kits installed during the
      run (ADR 2026-10-23): the kernel's admission and grant decisions read a
      kit-declared [app.*] kind's class from it. Like the registry it is an
      input the fold never writes. *)
  Variable declared : list (string * SenseClass).

  Definition is_late (received_at : nat) (env : SenseEnvelope) : bool :=
    negb (Nat.leb received_at (env_source_time env + latency_grade (env_kind env))).

  (** The row for a subscription decision: identity is the kind. *)
  Definition subscribe_row (s k : string) (g : bool) : SenseEvent :=
    mk_sense_event k "" 0 (SenseSubscribed s g).

  Definition deliverable (st : PState) (s : string) (id : SenseId) : bool :=
    match id with
    | (k, _, _) => andb (admitted (ps_admitted st) id) (subscribed (ps_subs st) s k)
    end.

  (** ONE step of the loop: exactly one row and the successor state. *)
  Definition perception_step (st : PState) (i : PerceptionInput) : SenseEvent * PState :=
    match i with
    | PIArrive ra env =>
        match RuntimeVocab.rv_admit_sense declared (ps_registry st) ra (ps_window st) (ps_seen st) env with
        | Admit =>
            (mk_sense_event (env_kind env) (env_sensor env) (env_seq env)
               (SenseAdmitted ra (is_late ra env)),
             mk_pstate (ps_registry st) (ps_window st)
               ((env_sensor env, env_seq env) :: ps_seen st)
               (env_id env :: ps_admitted st)
               (ps_subs st))
        | Refuse r =>
            (mk_sense_event (env_kind env) (env_sensor env) (env_seq env) (SenseRefused r), st)
        end
    | PISubscribe s k allowed denied =>
        let g := RuntimeVocab.rv_sense_subscription_allowed declared k allowed denied in
        (subscribe_row s k g,
         if g then mk_pstate (ps_registry st) (ps_window st) (ps_seen st) (ps_admitted st)
                     ((s, k) :: ps_subs st)
              else st)
    | PIDeliver s id ta tb =>
        match id with
        | (k, sn, q) =>
            (mk_sense_event k sn q
               (SenseDelivered s (RuntimeVocab.rv_sense_delivery_allowed ta tb (deliverable st s id))),
             st)
        end
    | PICatchUp s id policy latest =>
        match id with
        | (k, sn, q) =>
            match policy with
            | RunOnWake => (mk_sense_event k sn q (SenseLate s (deliverable st s id)), st)
            | Coalesce =>
                if Nat.eqb q latest
                then (mk_sense_event k sn q (SenseLate s (deliverable st s id)), st)
                else (mk_sense_event k sn q (SenseCoalesced s latest), st)
            | Skip => (mk_sense_event k sn q (SenseSkipped s), st)
            end
        end
    end.

  (** The fold: one [TE_Sense] per input, state threaded. *)
  Fixpoint perception_fold (st : PState) (inputs : list PerceptionInput)
    : list TraceEvent * PState :=
    match inputs with
    | nil => (nil, st)
    | i :: rest =>
        let (se, st') := perception_step st i in
        let (tr, st'') := perception_fold st' rest in
        (TE_Sense se :: tr, st'')
    end.

  Definition perception_rows (st : PState) (inputs : list PerceptionInput) : list TraceEvent :=
    fst (perception_fold st inputs).

  (* --------------------------------------------------------------- *)
  (* The step never touches the registry or the window.               *)
  (* --------------------------------------------------------------- *)

  Lemma step_preserves_registry :
    forall st i, ps_registry (snd (perception_step st i)) = ps_registry st
              /\ ps_window (snd (perception_step st i)) = ps_window st.
  Proof.
    intros st i. destruct i as [ra env | s k al dn | s [[k sn] q] ta tb | s [[k sn] q] pol latest]; cbn.
    - destruct (RuntimeVocab.rv_admit_sense declared (ps_registry st) ra (ps_window st) (ps_seen st) env);
        cbn; auto.
    - destruct (RuntimeVocab.rv_sense_subscription_allowed declared k al dn); cbn; auto.
    - auto.
    - destruct pol; cbn; auto. destruct (Nat.eqb q latest); cbn; auto.
  Qed.

  Lemma fold_preserves_registry :
    forall inputs st,
      ps_registry (snd (perception_fold st inputs)) = ps_registry st
      /\ ps_window (snd (perception_fold st inputs)) = ps_window st.
  Proof.
    induction inputs as [| i rest IH]; intros st.
    - cbn. auto.
    - cbn. destruct (perception_step st i) as [se st'] eqn:Es.
      destruct (perception_fold st' rest) as [tr st''] eqn:Ef. cbn.
      pose proof (step_preserves_registry st i) as [Hr Hw]. rewrite Es in Hr, Hw. cbn in Hr, Hw.
      specialize (IH st'). rewrite Ef in IH. cbn in IH. destruct IH as [IHr IHw].
      split; congruence.
  Qed.

  (* --------------------------------------------------------------- *)
  (* The fold only produces mediated traces (the bridge).             *)
  (* --------------------------------------------------------------- *)

  (** [deliverable] is exactly the conjunction the discipline demands. *)
  Lemma deliverable_true :
    forall st s k sn q,
      deliverable st s (k, sn, q) = true ->
      admitted (ps_admitted st) (k, sn, q) = true /\ subscribed (ps_subs st) s k = true.
  Proof.
    intros st s k sn q H. unfold deliverable in H. apply andb_true_iff in H. exact H.
  Qed.

  (* Keep [deliverable] and the kernel's delivery decision folded under cbn
     so the row's granted bit is one term the proofs can case on. *)
  Local Opaque deliverable.
  Local Opaque RuntimeVocab.rv_sense_delivery_allowed.

  Theorem perception_fold_mediated :
    forall inputs st,
      trace_perception_mediated (ps_admitted st) (ps_subs st) (perception_rows st inputs).
  Proof.
    induction inputs as [| i rest IH]; intros st.
    - exact I.
    - unfold perception_rows. cbn.
      destruct i as [ra env | s k al dn | s [[k sn] q] ta tb | s [[k sn] q] pol latest]; cbn.
      + (* arrival *)
        destruct (RuntimeVocab.rv_admit_sense declared (ps_registry st) ra (ps_window st) (ps_seen st) env)
          as [| r] eqn:Ead.
        * destruct (perception_fold
                      (mk_pstate (ps_registry st) (ps_window st)
                         ((env_sensor env, env_seq env) :: ps_seen st)
                         (env_id env :: ps_admitted st) (ps_subs st)) rest) as [tr st''] eqn:Ef.
          cbn. unfold sense_id, env_id. cbn.
          specialize (IH (mk_pstate (ps_registry st) (ps_window st)
                            ((env_sensor env, env_seq env) :: ps_seen st)
                            (env_id env :: ps_admitted st) (ps_subs st))).
          unfold perception_rows in IH. rewrite Ef in IH. cbn in IH. exact IH.
        * destruct (perception_fold st rest) as [tr st''] eqn:Ef. cbn.
          specialize (IH st). unfold perception_rows in IH. rewrite Ef in IH. cbn in IH. exact IH.
      + (* subscription *)
        destruct (RuntimeVocab.rv_sense_subscription_allowed declared k al dn) eqn:Eg.
        * destruct (perception_fold
                      (mk_pstate (ps_registry st) (ps_window st) (ps_seen st) (ps_admitted st)
                         ((s, k) :: ps_subs st)) rest) as [tr st''] eqn:Ef.
          cbn.
          specialize (IH (mk_pstate (ps_registry st) (ps_window st) (ps_seen st) (ps_admitted st)
                            ((s, k) :: ps_subs st))).
          unfold perception_rows in IH. rewrite Ef in IH. cbn in IH. exact IH.
        * destruct (perception_fold st rest) as [tr st''] eqn:Ef. cbn.
          specialize (IH st). unfold perception_rows in IH. rewrite Ef in IH. cbn in IH. exact IH.
      + (* delivery: granted only when the kernel's delivery decision is true,
           which (no amplification) needs the fold's own grant *)
        destruct (perception_fold st rest) as [tr st''] eqn:Ef. cbn.
        specialize (IH st). unfold perception_rows in IH. rewrite Ef in IH. cbn in IH.
        destruct (RuntimeVocab.rv_sense_delivery_allowed ta tb (deliverable st s (k, sn, q))) eqn:Ed.
        * apply RuntimeVocab.rv_sense_delivery_allowed_no_amplification in Ed.
          destruct Ed as [Ed _].
          apply deliverable_true in Ed. destruct Ed as [Ha Hs].
          unfold sense_id. cbn. split; [exact Ha | split; [exact Hs | exact IH]].
        * exact IH.
      + (* catch-up *)
        destruct pol.
        * destruct (perception_fold st rest) as [tr st''] eqn:Ef. cbn.
          specialize (IH st). unfold perception_rows in IH. rewrite Ef in IH. cbn in IH.
          destruct (deliverable st s (k, sn, q)) eqn:Ed.
          -- apply deliverable_true in Ed. destruct Ed as [Ha Hs].
             unfold sense_id. cbn. split; [exact Ha | split; [exact Hs | exact IH]].
          -- exact IH.
        * destruct (Nat.eqb q latest).
          -- destruct (perception_fold st rest) as [tr st''] eqn:Ef. cbn.
             specialize (IH st). unfold perception_rows in IH. rewrite Ef in IH. cbn in IH.
             destruct (deliverable st s (k, sn, q)) eqn:Ed.
             ++ apply deliverable_true in Ed. destruct Ed as [Ha Hs].
                unfold sense_id. cbn. split; [exact Ha | split; [exact Hs | exact IH]].
             ++ exact IH.
          -- destruct (perception_fold st rest) as [tr st''] eqn:Ef. cbn.
             specialize (IH st). unfold perception_rows in IH. rewrite Ef in IH. cbn in IH. exact IH.
        * destruct (perception_fold st rest) as [tr st''] eqn:Ef. cbn.
          specialize (IH st). unfold perception_rows in IH. rewrite Ef in IH. cbn in IH. exact IH.
  Qed.

  (* --------------------------------------------------------------- *)
  (* An admission row exists only because the kernel said Admit.      *)
  (* --------------------------------------------------------------- *)

  (** Every [SenseAdmitted] row in a fold-produced trace was written for an
      envelope on which [rv_admit_sense] answered [Admit] -- against the
      fold's registry and window (invariant) and the accepted set at that
      point -- with the row's received_at the arrival clock and its late
      flag the grade comparison. No other input writes that row kind. *)
  Theorem admission_row_from_admit :
    forall inputs st k sn q ra late,
      In (TE_Sense (mk_sense_event k sn q (SenseAdmitted ra late))) (perception_rows st inputs) ->
      exists env seen,
        In (PIArrive ra env) inputs
        /\ env_kind env = k /\ env_sensor env = sn /\ env_seq env = q
        /\ late = is_late ra env
        /\ RuntimeVocab.rv_admit_sense declared (ps_registry st) ra (ps_window st) seen env = Admit.
  Proof.
    induction inputs as [| i rest IH]; intros st k sn q ra late Hin.
    - cbn in Hin. contradiction.
    - unfold perception_rows in Hin. cbn in Hin.
      destruct (perception_step st i) as [se st'] eqn:Es.
      destruct (perception_fold st' rest) as [tr st''] eqn:Ef. cbn in Hin.
      destruct Hin as [Hhead | Htail].
      + (* the head row *)
        injection Hhead as Hse.
        destruct i as [ra' env | s k' al dn | s [[k' sn'] q'] ta tb | s [[k' sn'] q'] pol latest];
          cbn in Es.
        * destruct (RuntimeVocab.rv_admit_sense declared (ps_registry st) ra' (ps_window st) (ps_seen st) env)
            as [| r] eqn:Ead; injection Es as Hse' Hst'; subst se.
          -- injection Hse as Hk Hs Hq Hra Hl. subst ra' late.
             exists env, (ps_seen st). repeat split; try assumption; try reflexivity.
             left. reflexivity.
          -- discriminate Hse.
        * destruct (RuntimeVocab.rv_sense_subscription_allowed declared k' al dn);
            injection Es as Hse' Hst'; subst se; discriminate Hse.
        * injection Es as Hse' Hst'; subst se; discriminate Hse.
        * destruct pol; [| destruct (Nat.eqb q' latest) |];
            injection Es as Hse' Hst'; subst se; discriminate Hse.
      + (* in the tail: the registry / window are the same *)
        specialize (IH st' k sn q ra late).
        unfold perception_rows in IH. rewrite Ef in IH. cbn in IH.
        destruct (IH Htail) as [env [seen [Hi [Hk [Hs [Hq [Hl Had]]]]]]].
        pose proof (step_preserves_registry st i) as [Hr Hw]. rewrite Es in Hr, Hw. cbn in Hr, Hw.
        exists env, seen. repeat split; try assumption.
        * right. exact Hi.
        * rewrite <- Hr, <- Hw. exact Had.
  Qed.

  (** Every granting [SenseSubscribed] row was written for a subscription on
      which [rv_sense_subscription_allowed] answered true for that kind. *)
  Theorem subscription_row_from_grant :
    forall inputs st s k sn q,
      In (TE_Sense (mk_sense_event k sn q (SenseSubscribed s true))) (perception_rows st inputs) ->
      exists allowed denied,
        In (PISubscribe s k allowed denied) inputs
        /\ RuntimeVocab.rv_sense_subscription_allowed declared k allowed denied = true.
  Proof.
    induction inputs as [| i rest IH]; intros st s k sn q Hin.
    - cbn in Hin. contradiction.
    - unfold perception_rows in Hin. cbn in Hin.
      destruct (perception_step st i) as [se st'] eqn:Es.
      destruct (perception_fold st' rest) as [tr st''] eqn:Ef. cbn in Hin.
      destruct Hin as [Hhead | Htail].
      + injection Hhead as Hse.
        destruct i as [ra' env | s' k' al dn | s' [[k' sn'] q'] ta tb | s' [[k' sn'] q'] pol latest];
          cbn in Es.
        * destruct (RuntimeVocab.rv_admit_sense declared (ps_registry st) ra' (ps_window st) (ps_seen st) env);
            injection Es as Hse' Hst'; subst se; discriminate Hse.
        * destruct (RuntimeVocab.rv_sense_subscription_allowed declared k' al dn) eqn:Eg;
            injection Es as Hse' Hst'; subst se; unfold subscribe_row in Hse.
          -- injection Hse as Hk Hsn Hq Hs. subst k' s'.
             exists al, dn. split; [left; reflexivity | exact Eg].
          -- discriminate Hse.
        * injection Es as Hse' Hst'; subst se; discriminate Hse.
        * destruct pol; [| destruct (Nat.eqb q' latest) |];
            injection Es as Hse' Hst'; subst se; discriminate Hse.
      + specialize (IH st' s k sn q).
        unfold perception_rows in IH. rewrite Ef in IH. cbn in IH.
        destruct (IH Htail) as [al [dn [Hi Hg]]].
        exists al, dn. split; [right; exact Hi | exact Hg].
  Qed.

  (* --------------------------------------------------------------- *)
  (* THE THEOREM: mediated perception                                  *)
  (* --------------------------------------------------------------- *)

  (** The initial state of a run: nothing admitted, nothing subscribed. *)
  Definition initial_state (registry : list SensorScope) (window : nat) : PState :=
    mk_pstate registry window nil nil nil.

  (** In the trace the reference fold produces from a run's start, every
      sense CONSUMED by a subscriber is preceded, earlier in the same trace,
      by (1) an admission row for exactly that identity, written because
      [rv_admit_sense] answered [Admit] on that envelope against the run's
      registry and window, and (2) a subscription row granting that
      subscriber that kind, written because [rv_sense_subscription_allowed]
      answered true. The inbound twin of
      [IntentEffectCorrespondence.mediated_trace_effect_has_pass]. *)
  Theorem mediated_perception :
    forall registry window inputs (l1 l2 : list TraceEvent) se s,
      perception_rows (initial_state registry window) inputs = (l1 ++ TE_Sense se :: l2)%list ->
      consumer_of se = Some s ->
      (exists ra late env seen,
          In (admission_row (sense_id se) ra late) l1
          /\ env_id env = sense_id se
          /\ RuntimeVocab.rv_admit_sense declared registry ra window seen env = Admit)
      /\
      (exists sn q allowed denied,
          In (TE_Sense (mk_sense_event (se_kind se) sn q (SenseSubscribed s true))) l1
          /\ RuntimeVocab.rv_sense_subscription_allowed declared (se_kind se) allowed denied = true).
  Proof.
    intros registry window inputs l1 l2 se s Hrows Hcons.
    pose proof (perception_fold_mediated inputs (initial_state registry window)) as Hmed.
    rewrite Hrows in Hmed. cbn in Hmed.
    assert (Hc : is_consumption se = true).
    { unfold is_consumption. rewrite Hcons. reflexivity. }
    split.
    - destruct (mediated_consumption_has_admission l1 se l2 nil nil Hmed Hc) as [Habs | [ra [late Hin]]].
      + discriminate Habs.
      + (* the admission row is in l1, hence in the whole trace, hence from Admit *)
        assert (Hin' : In (admission_row (sense_id se) ra late)
                          (perception_rows (initial_state registry window) inputs)).
        { rewrite Hrows. apply in_or_app. left. exact Hin. }
        unfold admission_row, sense_id in Hin'.
        destruct (admission_row_from_admit inputs (initial_state registry window)
                    (se_kind se) (se_sensor se) (se_seq se) ra late Hin')
          as [env [seen [_ [Hk [Hsn [Hq [_ Had]]]]]]].
        exists ra, late, env, seen. repeat split.
        * exact Hin.
        * unfold env_id, sense_id. rewrite Hk, Hsn, Hq. reflexivity.
        * exact Had.
    - destruct (mediated_consumption_has_subscription l1 se l2 nil nil s Hmed Hcons)
        as [Habs | [sn [q Hin]]].
      + discriminate Habs.
      + assert (Hin' : In (TE_Sense (mk_sense_event (se_kind se) sn q (SenseSubscribed s true)))
                          (perception_rows (initial_state registry window) inputs)).
        { rewrite Hrows. apply in_or_app. left. exact Hin. }
        destruct (subscription_row_from_grant inputs (initial_state registry window) s (se_kind se) sn q Hin')
          as [al [dn [_ Hg]]].
        exists sn, q, al, dn. split; [exact Hin | exact Hg].
  Qed.

  (** Fail-closed corollary: the fold never delivers an identity it did not
      admit, nor to a machine it did not grant. A consumption row for an
      unadmitted identity or an ungranted subscriber does not exist. *)
  Theorem no_unadmitted_consumption :
    forall registry window inputs se s,
      In (TE_Sense se) (perception_rows (initial_state registry window) inputs) ->
      consumer_of se = Some s ->
      exists ra late, In (admission_row (sense_id se) ra late)
                         (perception_rows (initial_state registry window) inputs).
  Proof.
    intros registry window inputs se s Hin Hcons.
    apply in_split in Hin. destruct Hin as [l1 [l2 Hrows]].
    destruct (mediated_perception registry window inputs l1 l2 se s Hrows Hcons)
      as [[ra [late [env [seen [Hin _]]]]] _].
    exists ra, late. rewrite Hrows. apply in_or_app. left. exact Hin.
  Qed.

End PerceptionFold.

(* ================================================================= *)
(* Summary                                                             *)
(* ================================================================= *)

(** ** Summary

    | Result                                  | What It Says                                                    |
    |-----------------------------------------|-----------------------------------------------------------------|
    | trace_perception_mediated               | Trace discipline: consumption needs prior admission + grant     |
    | mediated_consumption_has_admission      | In a mediated trace the admission row precedes the consumption  |
    | mediated_consumption_has_subscription   | ...and so does the granting subscription row                    |
    | late_ungranted_not_consumed             | A SenseLate s false row (incl. the GAP-6370 hold) consumes nothing|
    | perception_step / perception_fold       | The reference ingress-and-bus loop: one row per input           |
    | (delivery row)                          | granted = rv_sense_delivery_allowed tenants grant (GAP-6369)    |
    | perception_fold_mediated                | The fold only produces mediated traces                          |
    | admission_row_from_admit                | An admission row exists only because rv_admit_sense said Admit  |
    | subscription_row_from_grant             | A granting row exists only because the kernel granted the kind  |
    | mediated_perception                     | THE TWIN: every consumed sense was admitted and granted first   |
    | no_unadmitted_consumption               | Fail-closed: no consumption without an admission row            | *)
