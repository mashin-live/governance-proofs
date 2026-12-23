(** * Quorum: the multi-approval decision, proved (GAP-1579)

    An approval gate has two jobs and only one of them belongs in the kernel.

    RESOLUTION - who is this principal and what roles do they hold - is a lookup against a
    mutable external world (org membership, SSO groups, an approver directory). It is I/O, it
    cannot be proved, and it stays outside: [MashinCore.Governance.ApproverIdentity] and
    [MashinCore.Kernel.ApproverPolicy] do that job in Elixir.

    DECISION - given bound roles, an allowlist, a threshold and the approvals already
    accumulated, may this approval count and is the quorum satisfied - is a pure function over
    finite lists. That is this file. It is structurally the same kind of decision as
    [capability_allowed?] in [TrustSpec.v], and until now it was the one governance decision
    made entirely in ordinary Elixir, in TWO places that spelled it differently
    ([Governance.MultiApproval] for machine-declared [collect:] gates and
    [Kernel.ApprovalInbox] for org-policy groups).

    The three properties that matter, stated as theorems below:

      - a threshold is never satisfied by fewer than N DISTINCT admitted approvers
        ([quorum_needs_distinct], [run_gate_quorum_sound]);
      - a principal holding no allowed role never counts ([admit_requires_allowed_role],
        [run_gate_only_allowed]);
      - the same approver never counts twice ([no_double_count], [run_gate_nodup]).

    The decision is parameterised over the identifier type and its boolean equality, so the
    theory says nothing about how ids are spelled. [MashinCore.Kernel.Quorum] is the Elixir
    mirror, function for function, over binaries. *)

Require Import Coq.Lists.List.
Require Import Coq.Arith.Arith.
Require Import Coq.Bool.Bool.
Require Coq.Strings.String.
Import ListNotations.

(** The threshold comparison over a bare count. The accumulated list lives in the
    runtime (a list of receipt records); what crosses the NIF boundary is its
    LENGTH, so the extracted decision takes the count directly.
    [satisfied_count_eq] inside the section is what makes passing the length the
    same decision as passing the list. *)
Definition satisfied_count (threshold count : nat) : bool :=
  Nat.leb threshold count.

(** Threshold-correctness, both directions: satisfied EXACTLY when the count has
    reached the threshold. *)
Theorem satisfied_count_iff :
  forall threshold count,
    satisfied_count threshold count = true <-> threshold <= count.
Proof.
  intros threshold count. unfold satisfied_count. split; apply Nat.leb_le.
Qed.

Section Quorum.

  (** Approver ids and role names live in one type with a decidable equality; the runtime uses
      strings for both. *)
  Variable A : Type.
  Variable eqb : A -> A -> bool.
  Hypothesis eqb_true : forall x y, eqb x y = true -> x = y.
  Hypothesis eqb_refl : forall x, eqb x x = true.

  Definition memb (x : A) (l : list A) : bool := existsb (eqb x) l.

  Lemma memb_true_In : forall x l, memb x l = true -> In x l.
  Proof.
    intros x l H. unfold memb in H.
    apply existsb_exists in H. destruct H as [y [Hin Heq]].
    apply eqb_true in Heq. subst. exact Hin.
  Qed.

  Lemma In_memb_true : forall x l, In x l -> memb x l = true.
  Proof.
    intros x l H. unfold memb. apply existsb_exists.
    exists x. split; [exact H | apply eqb_refl].
  Qed.

  Lemma memb_false_not_In : forall x l, memb x l = false -> ~ In x l.
  Proof.
    intros x l Hf Hin. rewrite (In_memb_true x l Hin) in Hf. discriminate.
  Qed.

  (** ** The gate *)

  (** An EMPTY allowlist means the gate restricts nobody, which is what a machine that declares
      a count but no [approver_roles] means. A non-empty allowlist admits a principal only when
      one of the roles the DIRECTORY says they hold is in it - never a role the request claimed,
      which is a property of the caller ([ApproverIdentity.bind/2]) and not of this decision. *)
  Definition role_allowed (held allowed : list A) : bool :=
    match allowed with
    | [] => true
    | _ :: _ => existsb (fun r => memb r allowed) held
    end.

  (** The role that actually opened the gate: the first held role the gate allows. A receipt
      should name the authority that was exercised, not the whole set the principal holds. *)
  Fixpoint matched_role (held allowed : list A) : option A :=
    match held with
    | [] => None
    | r :: rest => if memb r allowed then Some r else matched_role rest allowed
    end.

  Definition duplicate (id : A) (accumulated : list A) : bool := memb id accumulated.

  Inductive refusal : Type :=
  | DuplicateApprover : refusal
  | RoleNotAllowed : refusal.

  Inductive verdict : Type :=
  | Admit : verdict
  | Refuse : refusal -> verdict.

  (** The whole decision. Duplicate first: a second click from someone already counted is not a
      role problem, and the receipt should say which it was. *)
  Definition admit_approval (id : A) (held allowed accumulated : list A) : verdict :=
    if duplicate id accumulated then Refuse DuplicateApprover
    else if role_allowed held allowed then Admit
    else Refuse RoleNotAllowed.

  Definition accumulate (id : A) (accumulated : list A) : list A := accumulated ++ [id].

  (** Satisfaction is a count of ACCUMULATED approvals, and every accumulated approval got there
      through [admit_approval], which is what makes the count a count of distinct people
      ([run_gate_nodup]). *)
  Definition satisfied (threshold : nat) (accumulated : list A) : bool :=
    Nat.leb threshold (length accumulated).

  (** ** Property 1: the same approver never counts twice *)

  Theorem no_double_count :
    forall id held allowed accumulated,
      In id accumulated ->
      admit_approval id held allowed accumulated = Refuse DuplicateApprover.
  Proof.
    intros id held allowed acc Hin. unfold admit_approval, duplicate.
    rewrite (In_memb_true id acc Hin). reflexivity.
  Qed.

  Theorem admit_is_fresh :
    forall id held allowed accumulated,
      admit_approval id held allowed accumulated = Admit ->
      ~ In id accumulated.
  Proof.
    intros id held allowed acc H Hin.
    rewrite (no_double_count id held allowed acc Hin) in H. discriminate.
  Qed.

  Lemma nodup_app_single :
    forall (l : list A) (x : A), NoDup l -> ~ In x l -> NoDup (l ++ [x]).
  Proof.
    induction l as [| y ys IH]; intros x Hnd Hnin; simpl.
    - constructor.
      + simpl. auto.
      + constructor.
    - inversion Hnd as [| y0 ys0 Hy Hys]; subst.
      constructor.
      + intro Hin. apply in_app_or in Hin. destruct Hin as [Hin | Hin].
        * apply Hy. exact Hin.
        * simpl in Hin. destruct Hin as [Heq | []]. subst.
          apply Hnin. left. reflexivity.
      + apply IH.
        * exact Hys.
        * intro Hin. apply Hnin. right. exact Hin.
  Qed.

  Theorem admit_preserves_nodup :
    forall id held allowed accumulated,
      NoDup accumulated ->
      admit_approval id held allowed accumulated = Admit ->
      NoDup (accumulate id accumulated).
  Proof.
    intros id held allowed acc Hnd H. unfold accumulate.
    apply nodup_app_single.
    - exact Hnd.
    - eapply admit_is_fresh. exact H.
  Qed.

  (** ** Property 2: a role outside the allowlist never counts *)

  Theorem admit_requires_allowed_role :
    forall id held allowed accumulated,
      admit_approval id held allowed accumulated = Admit ->
      role_allowed held allowed = true.
  Proof.
    intros id held allowed acc H. unfold admit_approval in H.
    destruct (duplicate id acc); [ discriminate |].
    destruct (role_allowed held allowed) eqn:Hr; [ reflexivity | discriminate ].
  Qed.

  Theorem no_overlap_never_admits :
    forall id held a allowed accumulated,
      (forall r, In r held -> ~ In r (a :: allowed)) ->
      admit_approval id held (a :: allowed) accumulated <> Admit.
  Proof.
    intros id held a allowed acc Hno H.
    apply admit_requires_allowed_role in H.
    unfold role_allowed in H.
    apply existsb_exists in H. destruct H as [r [Hheld Hmem]].
    apply (Hno r Hheld). apply memb_true_In. exact Hmem.
  Qed.

  (** When the gate admitted under a non-empty allowlist, a witness role exists and
      [matched_role] finds one. *)
  Theorem admitted_role_exists :
    forall held a allowed,
      role_allowed held (a :: allowed) = true ->
      exists r, In r held /\ In r (a :: allowed).
  Proof.
    intros held a allowed H. unfold role_allowed in H.
    apply existsb_exists in H. destruct H as [r [Hheld Hmem]].
    exists r. split; [ exact Hheld | apply memb_true_In; exact Hmem ].
  Qed.

  Theorem matched_role_is_held_and_allowed :
    forall held allowed r,
      matched_role held allowed = Some r -> In r held /\ In r allowed.
  Proof.
    induction held as [| x xs IH]; intros allowed r H; simpl in H.
    - discriminate.
    - destruct (memb x allowed) eqn:Hm.
      + inversion H; subst. split.
        * simpl. left. reflexivity.
        * apply memb_true_In. exact Hm.
      + apply IH in H. destruct H as [Hin Hal]. split.
        * simpl. right. exact Hin.
        * exact Hal.
  Qed.

  (** ** Property 3: a threshold is never satisfied by fewer than N distinct approvers *)

  Theorem quorum_needs_distinct :
    forall threshold accumulated,
      NoDup accumulated ->
      satisfied threshold accumulated = true ->
      threshold <= length accumulated /\ NoDup accumulated.
  Proof.
    intros threshold acc Hnd H. split; [| exact Hnd ].
    unfold satisfied in H. apply Nat.leb_le. exact H.
  Qed.

  Theorem below_threshold_not_satisfied :
    forall threshold accumulated,
      length accumulated < threshold ->
      satisfied threshold accumulated = false.
  Proof.
    intros threshold acc H. unfold satisfied.
    apply Nat.leb_gt. exact H.
  Qed.

  (** ** The gate over a whole sequence of answers

      [run_gate] is the runtime loop: candidates arrive one at a time, each is admitted or
      refused against the approvals accumulated so far, and the accumulated list is what the
      threshold is measured against. *)

  Fixpoint run_gate (allowed : list A) (accumulated : list A)
                    (candidates : list (A * list A)) : list A :=
    match candidates with
    | [] => accumulated
    | (id, held) :: rest =>
        match admit_approval id held allowed accumulated with
        | Admit => run_gate allowed (accumulate id accumulated) rest
        | Refuse _ => run_gate allowed accumulated rest
        end
    end.

  Theorem run_gate_nodup :
    forall candidates allowed accumulated,
      NoDup accumulated -> NoDup (run_gate allowed accumulated candidates).
  Proof.
    induction candidates as [| [id held] rest IH]; intros allowed acc Hnd; simpl.
    - exact Hnd.
    - destruct (admit_approval id held allowed acc) eqn:Hd.
      + apply IH. eapply admit_preserves_nodup; eauto.
      + apply IH. exact Hnd.
  Qed.

  (** The headline: whatever sequence of answers arrives, if the gate reports the quorum
      satisfied then at least [threshold] DISTINCT approvers were admitted. *)
  Theorem run_gate_quorum_sound :
    forall candidates allowed accumulated threshold,
      NoDup accumulated ->
      satisfied threshold (run_gate allowed accumulated candidates) = true ->
      threshold <= length (run_gate allowed accumulated candidates) /\
      NoDup (run_gate allowed accumulated candidates).
  Proof.
    intros candidates allowed acc threshold Hnd Hs.
    apply quorum_needs_distinct.
    - apply run_gate_nodup. exact Hnd.
    - exact Hs.
  Qed.

  (** And nobody reached the accumulated list except through the allowlist. *)
  Theorem run_gate_only_allowed :
    forall candidates allowed accumulated id,
      In id (run_gate allowed accumulated candidates) ->
      In id accumulated \/
      exists held, In (id, held) candidates /\ role_allowed held allowed = true.
  Proof.
    induction candidates as [| [cid cheld] rest IH]; intros allowed acc id Hin; simpl in Hin.
    - left. exact Hin.
    - destruct (admit_approval cid cheld allowed acc) eqn:Hd.
      + apply IH in Hin. destruct Hin as [Hin | [held [Hcand Hrole]]].
        * unfold accumulate in Hin. apply in_app_or in Hin.
          destruct Hin as [Hin | Hin].
          -- left. exact Hin.
          -- simpl in Hin. destruct Hin as [Heq | []]. subst.
             right. exists cheld. split.
             ++ simpl. left. reflexivity.
             ++ eapply admit_requires_allowed_role; eauto.
        * right. exists held. split; [ simpl; right; exact Hcand | exact Hrole ].
      + apply IH in Hin. destruct Hin as [Hin | [held [Hcand Hrole]]].
        * left. exact Hin.
        * right. exists held. split; [ simpl; right; exact Hcand | exact Hrole ].
  Qed.

  (** A gate that has not been answered by anyone is not satisfied unless it asked for nobody:
      the degenerate [threshold = 0] case is the only way an empty list satisfies a gate, and
      the runtime never builds one (the count floor is 1). *)
  Theorem empty_satisfies_only_zero :
    forall threshold, satisfied threshold [] = true -> threshold = 0.
  Proof.
    intros threshold H. unfold satisfied in H. simpl in H.
    apply Nat.leb_le in H. apply Nat.le_0_r. exact H.
  Qed.

  (** ** Determinism, stated for the record

      Trivially true for any Gallina function (functions in CIC are pure), exactly as
      [GateVerifierIntegrity.gate_deterministic] notes for the evolution gate; the theorems
      make the property explicit and citable: the decision depends on the four inputs and on
      NOTHING else -- no clock, no caller, no history beyond the accumulated list it is
      handed. *)

  Theorem admit_deterministic :
    forall id held allowed accumulated,
      admit_approval id held allowed accumulated = admit_approval id held allowed accumulated.
  Proof. intros. reflexivity. Qed.

  Theorem satisfied_deterministic :
    forall threshold accumulated,
      satisfied threshold accumulated = satisfied threshold accumulated.
  Proof. intros. reflexivity. Qed.

  (** ** Threshold-correctness as an iff

      [quorum_needs_distinct] and [below_threshold_not_satisfied] are the two
      single-direction corollaries above; this is the equivalence they both follow from. *)
  Theorem satisfied_iff :
    forall threshold accumulated,
      satisfied threshold accumulated = true <-> threshold <= length accumulated.
  Proof.
    intros threshold acc. unfold satisfied. split; apply Nat.leb_le.
  Qed.

  (** Passing the count over the NIF boundary is the same decision as passing the list. *)
  Theorem satisfied_count_eq :
    forall threshold accumulated,
      satisfied threshold accumulated = satisfied_count threshold (length accumulated).
  Proof. intros. reflexivity. Qed.

End Quorum.

(** * The runtime instantiation: ids and roles as strings (the extracted decision)

    The runtime compares approver ids and role names as binaries. [String.eqb] satisfies
    both hypotheses the abstract theory asks of an equality ([String.eqb_eq] gives
    soundness, [String.eqb_refl] reflexivity), so every theorem above applies to this
    instance. The headline theorems are restated below with the hypotheses discharged,
    and THESE concrete (parameter-free) functions are what [Extraction.v] extracts for
    the Kore NIF -- the extraction half of GAP-1579. [MashinCore.Kernel.Quorum] is the
    Elixir fallback the parity self-check holds them against. *)

Lemma string_eqb_true : forall x y : String.string, String.eqb x y = true -> x = y.
Proof. intros x y H. apply String.eqb_eq. exact H. Qed.

Definition qs_role_allowed (held allowed : list String.string) : bool :=
  role_allowed String.string String.eqb held allowed.

Definition qs_matched_role (held allowed : list String.string) : option String.string :=
  matched_role String.string String.eqb held allowed.

Definition qs_admit_approval (id : String.string) (held allowed accumulated : list String.string) : verdict :=
  admit_approval String.string String.eqb id held allowed accumulated.

Definition qs_accumulate (id : String.string) (accumulated : list String.string) : list String.string :=
  accumulate String.string id accumulated.

Definition qs_satisfied (threshold : nat) (accumulated : list String.string) : bool :=
  satisfied String.string threshold accumulated.

Definition qs_run_gate (allowed accumulated : list String.string)
                       (candidates : list (String.string * list String.string)) : list String.string :=
  run_gate String.string String.eqb allowed accumulated candidates.

(** Property 1 on the string instance: the same approver never counts twice. *)
Theorem qs_no_double_count :
  forall id held allowed accumulated,
    In id accumulated ->
    qs_admit_approval id held allowed accumulated = Refuse DuplicateApprover.
Proof.
  intros. unfold qs_admit_approval.
  eapply no_double_count; eauto using string_eqb_true, String.eqb_refl.
Qed.

Theorem qs_admit_is_fresh :
  forall id held allowed accumulated,
    qs_admit_approval id held allowed accumulated = Admit ->
    ~ In id accumulated.
Proof.
  intros id held allowed accumulated H. unfold qs_admit_approval in H.
  eapply admit_is_fresh; eauto using string_eqb_true, String.eqb_refl.
Qed.

(** Property 2 on the string instance: a role outside the allowlist never counts. *)
Theorem qs_admit_requires_allowed_role :
  forall id held allowed accumulated,
    qs_admit_approval id held allowed accumulated = Admit ->
    qs_role_allowed held allowed = true.
Proof.
  intros id held allowed accumulated H.
  unfold qs_admit_approval in H. unfold qs_role_allowed.
  eapply admit_requires_allowed_role; eauto.
Qed.

Theorem qs_matched_role_is_held_and_allowed :
  forall held allowed r,
    qs_matched_role held allowed = Some r -> In r held /\ In r allowed.
Proof.
  intros held allowed r H. unfold qs_matched_role in H.
  eapply matched_role_is_held_and_allowed; eauto using string_eqb_true, String.eqb_refl.
Qed.

(** Property 3 on the string instance: threshold-correctness, both directions. *)
Theorem qs_satisfied_iff :
  forall threshold accumulated,
    qs_satisfied threshold accumulated = true <-> threshold <= length accumulated.
Proof.
  intros. unfold qs_satisfied. apply satisfied_iff.
Qed.

(** The run-level theorems on the string instance: whatever sequence of answers arrives,
    the accumulated list stays a set of DISTINCT approvers, a satisfied gate saw at least
    [threshold] of them, and nobody reached the list except through the allowlist. *)
Theorem qs_run_gate_nodup :
  forall candidates allowed accumulated,
    NoDup accumulated -> NoDup (qs_run_gate allowed accumulated candidates).
Proof.
  intros. unfold qs_run_gate.
  eapply run_gate_nodup; eauto using string_eqb_true, String.eqb_refl.
Qed.

Theorem qs_run_gate_quorum_sound :
  forall candidates allowed accumulated threshold,
    NoDup accumulated ->
    qs_satisfied threshold (qs_run_gate allowed accumulated candidates) = true ->
    threshold <= length (qs_run_gate allowed accumulated candidates) /\
    NoDup (qs_run_gate allowed accumulated candidates).
Proof.
  intros candidates allowed accumulated threshold Hnd Hs.
  unfold qs_satisfied, qs_run_gate in *.
  eapply run_gate_quorum_sound; eauto using string_eqb_true, String.eqb_refl.
Qed.

Theorem qs_run_gate_only_allowed :
  forall candidates allowed accumulated id,
    In id (qs_run_gate allowed accumulated candidates) ->
    In id accumulated \/
    exists held, In (id, held) candidates /\ qs_role_allowed held allowed = true.
Proof.
  intros candidates allowed accumulated id Hin.
  unfold qs_run_gate in Hin. unfold qs_role_allowed.
  eapply run_gate_only_allowed; eauto using string_eqb_true, String.eqb_refl.
Qed.

(** ** The run-ask requester rule (GAP-7193, ruling approval-policy-plane:4 (b))

    Who may answer a governed ask is decided in two halves, as the quorum is. RESOLUTION - who
    asked (the run's person, else the calling run's requester, else the person who turned the
    deployment on) and which person an answering identity is linked to - is a lookup and stays
    in Elixir ([MashinCore.Kernel.ApprovalInbox.requester_user_id/1],
    [MashinCore.Kernel.ApproverPolicy]). DECISION - given the answerer's person and the
    requester's person, may this answer count - is this function.

    Each side crosses as a string; the empty string is "nobody": an identity linked to no
    person cannot be the requester, and an ask with no requester restricts no answerer. Any
    other pair is refused exactly when the two persons are equal. *)
Definition qs_not_requester (answerer requester : String.string) : bool :=
  match answerer with
  | String.EmptyString => true
  | String.String _ _ =>
      match requester with
      | String.EmptyString => true
      | String.String _ _ => negb (String.eqb answerer requester)
      end
  end.

(** The requester never answers their own ask. *)
Theorem qs_requester_never_self_approves :
  forall p, p <> String.EmptyString -> qs_not_requester p p = false.
Proof.
  intros p Hp. destruct p as [| c s].
  - contradiction.
  - unfold qs_not_requester. rewrite String.eqb_refl. reflexivity.
Qed.

(** A refusal names the requester: anyone else is admitted by this rule. *)
Theorem qs_not_requester_refuses_only_the_requester :
  forall a r, qs_not_requester a r = false -> a = r /\ a <> String.EmptyString.
Proof.
  intros a r H. destruct a as [| ca sa].
  - discriminate H.
  - destruct r as [| cr sr].
    + discriminate H.
    + unfold qs_not_requester in H.
      destruct (String.eqb (String.String ca sa) (String.String cr sr)) eqn:E.
      * apply String.eqb_eq in E. split; [exact E | discriminate].
      * discriminate H.
Qed.

(** An ask with no requester restricts no answerer. *)
Theorem qs_not_requester_without_requester :
  forall a, qs_not_requester a String.EmptyString = true.
Proof. intros a. destruct a; reflexivity. Qed.

(** An identity linked to no person is never the requester. *)
Theorem qs_not_requester_without_answerer :
  forall r, qs_not_requester String.EmptyString r = true.
Proof. intros r. reflexivity. Qed.

(** Determinism on the string instance (the extracted function itself). *)
Theorem qs_admit_deterministic :
  forall id held allowed accumulated,
    qs_admit_approval id held allowed accumulated =
    qs_admit_approval id held allowed accumulated.
Proof. intros. reflexivity. Qed.
