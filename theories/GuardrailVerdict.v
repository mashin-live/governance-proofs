(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * GuardrailVerdict: given the detectors' findings, the verdict (GAP-6534)

    A guardrail has two jobs and only one of them belongs in the kernel.

    DETECTION stays outside: the regex, keyword, PII and secret scanners run over unbounded
    text, and the content-safety and prompt-injection classifiers call a model. Each one hands
    back a FINDING. The redaction TRANSFORM stays outside too: the kernel decides THAT the data
    is redacted, never how. ([MashinCore.Guardrails.Engine.dispatch_rule/2] and
    [apply_redaction/3].)

    DECISION is this file: what the findings MEAN, given each rule's declared [on_violation] and
    the rail it runs on. Continue, continue with a record, redact, retry, or stop. Per rule it
    mirrors [Guardrails.Engine.evaluate_known_rule/5] (and the unknown-rule clause of
    [evaluate_and_handle/5]); over the rules, in order, it mirrors the fold in [run_rails/5].

    The fold keeps the runtime's FIRST-HALT order (founder ruling 2026-10-12,
    [governance-decisions-proved:1] (b)): the first rule whose disposition halts decides, so an
    earlier retry can hide a later failing rule on THAT attempt. The re-generated output meets
    every rule again, so the failing rule is not lost; [guard_witness_retry_first_masks_later_fail]
    pins the behaviour so it cannot change silently.

    The engine evaluates rules LAZILY (a halt saves the remaining model calls), so the kernel
    sees the prefix up to and including the first halting rule. [verdict_from_prefix] says the
    answer over that prefix is the answer over the whole list. *)

From Coq Require Import Bool List.
Import ListNotations.

Inductive Finding : Type :=
| FPass          (* the rule ran and found nothing *)
| FViolation     (* the rule ran and found something *)
| FUnavailable   (* the rule could not run (detector absent, model failed): GAP-1150 *)
| FAdvisory      (* a natural-language guard: recorded, never enforced *)
| FUnknownRule.  (* a rule type the engine has no clause for *)

Inductive Action : Type := AFail | AWarn | ARedact | ARetry.
Inductive Rail : Type := RInput | ROutput.
Inductive Disposition : Type := DOk | DWarn | DAdvisory | DRedact | DRetry | DFail.
Inductive Verdict : Type := VOk | VRedacted | VRetry | VError.

(** Per rule. A guard that could not run fails closed whatever it declared
    ([unavailable-guard-posture:1], GAP-1150). A retry is an OUTPUT-rail action; on the input
    rail there is nothing to re-generate, so it fails closed. *)
Definition disposition (rail : Rail) (f : Finding) (a : Action) : Disposition :=
  match f with
  | FPass => DOk
  | FUnavailable | FUnknownRule => DFail
  | FAdvisory => DAdvisory
  | FViolation =>
      match a with
      | AFail => DFail
      | AWarn => DWarn
      | ARedact => DRedact
      | ARetry => match rail with ROutput => DRetry | RInput => DFail end
      end
  end.

(** The fold, in rule order: the first halting disposition decides. [seen] records that some
    earlier rule continued with a record (warn, advisory, redact). *)
Fixpoint verdict_from (rail : Rail) (seen : bool) (rules : list (Finding * Action)) : Verdict :=
  match rules with
  | [] => if seen then VRedacted else VOk
  | (f, a) :: t =>
      match disposition rail f a with
      | DOk => verdict_from rail seen t
      | DWarn | DAdvisory | DRedact => verdict_from rail true t
      | DRetry => VRetry
      | DFail => VError
      end
  end.

Definition guard_verdict (rail : Rail) (rules : list (Finding * Action)) : Verdict :=
  verdict_from rail false rules.

Definition halts (d : Disposition) : bool :=
  match d with DRetry | DFail => true | _ => false end.

Definition verdict_halts (v : Verdict) : bool :=
  match v with VRetry | VError => true | _ => false end.

(** ** Theorems *)

Theorem guard_unrunnable_fails : forall rail a,
  disposition rail FUnavailable a = DFail /\ disposition rail FUnknownRule a = DFail.
Proof. intros; split; reflexivity. Qed.

Theorem guard_advisory_never_blocks : forall rail a, disposition rail FAdvisory a = DAdvisory.
Proof. reflexivity. Qed.

Theorem guard_retry_output_only : forall f a, disposition RInput f a <> DRetry.
Proof. intros f a; destruct f, a; discriminate. Qed.

Lemma verdict_from_input_never_retries : forall rules seen,
  verdict_from RInput seen rules <> VRetry.
Proof.
  induction rules as [|[f a] t IH]; intro seen; simpl.
  - destruct seen; discriminate.
  - destruct f, a; simpl; try discriminate; apply IH.
Qed.

Theorem guard_input_never_retries : forall rules, guard_verdict RInput rules <> VRetry.
Proof. intros; apply verdict_from_input_never_retries. Qed.

Lemma verdict_from_ok : forall rail rules seen,
  verdict_from rail seen rules = VOk ->
  seen = false /\ Forall (fun p => disposition rail (fst p) (snd p) = DOk) rules.
Proof.
  intros rail rules. induction rules as [|[f a] t IH]; intros seen H; simpl in H.
  - destruct seen; [discriminate|]. split; auto.
  - destruct (disposition rail f a) eqn:D; try discriminate.
    + destruct (IH _ H) as [Hs Hf]. split; auto.
    + destruct (IH _ H) as [Hs Hf]; discriminate.
    + destruct (IH _ H) as [Hs Hf]; discriminate.
    + destruct (IH _ H) as [Hs Hf]; discriminate.
Qed.

Lemma verdict_from_all_ok : forall rail rules,
  Forall (fun p => disposition rail (fst p) (snd p) = DOk) rules ->
  verdict_from rail false rules = VOk.
Proof.
  intros rail rules H. induction H as [|[f a] t Hd Ht IH]; simpl in *; [reflexivity|].
  rewrite Hd. exact IH.
Qed.

(** The run continues untouched exactly when every rule ran and passed. *)
Theorem guard_ok_iff_all_pass : forall rail rules,
  guard_verdict rail rules = VOk <->
  Forall (fun p => disposition rail (fst p) (snd p) = DOk) rules.
Proof.
  intros rail rules; split; intro H.
  - apply verdict_from_ok in H. tauto.
  - apply verdict_from_all_ok; exact H.
Qed.

(** A stop always names a failing rule. *)
Theorem guard_error_has_cause : forall rail rules,
  guard_verdict rail rules = VError ->
  exists p, In p rules /\ disposition rail (fst p) (snd p) = DFail.
Proof.
  intros rail rules. unfold guard_verdict. generalize false.
  induction rules as [|[f a] t IH]; intros seen H; simpl in H.
  - destruct seen; discriminate.
  - destruct (disposition rail f a) eqn:D;
      try (destruct (IH _ H) as [p [Hin Hp]]; exists p; split; [right; exact Hin|exact Hp]);
      try discriminate.
    exists (f, a). split; [left; reflexivity|exact D].
Qed.

(** With no retry in play, any failing rule stops the run, wherever it sits in the list. On the
    input rail there is never a retry, so this is unconditional there. *)
Theorem guard_fail_stops_without_retry : forall rail rules seen,
  (exists p, In p rules /\ disposition rail (fst p) (snd p) = DFail) ->
  Forall (fun p => disposition rail (fst p) (snd p) <> DRetry) rules ->
  verdict_from rail seen rules = VError.
Proof.
  intros rail rules. induction rules as [|[f a] t IH]; intros seen [p [Hin Hp]] Hnr.
  - destruct Hin.
  - inversion Hnr as [|? ? Hd Ht]; subst; simpl in Hd. simpl.
    destruct Hin as [Heq|Hin].
    + subst p. simpl in Hp. rewrite Hp. reflexivity.
    + destruct (disposition rail f a) eqn:D; try reflexivity; try (exfalso; apply Hd; reflexivity);
      apply IH; eauto.
Qed.

Corollary guard_unrunnable_stops_input : forall rules a,
  In (FUnavailable, a) rules -> guard_verdict RInput rules = VError.
Proof.
  intros rules a Hin. apply guard_fail_stops_without_retry.
  - exists (FUnavailable, a). split; [exact Hin|reflexivity].
  - apply Forall_forall. intros [f b] _. apply guard_retry_output_only.
Qed.

(** Laziness and the kernel agree. Once a prefix halts, nothing after it changes the answer, so
    the engine may stop calling detectors at the first halting rule and hand the kernel only the
    prefix it evaluated. *)
Lemma verdict_from_prefix : forall rail seen prefix rest,
  verdict_halts (verdict_from rail seen prefix) = true ->
  verdict_from rail seen (prefix ++ rest) = verdict_from rail seen prefix.
Proof.
  intros rail seen prefix rest. revert seen.
  induction prefix as [|[f a] t IH]; intros seen H; simpl in *.
  - destruct seen; discriminate.
  - destruct (disposition rail f a); try reflexivity; apply IH; exact H.
Qed.

Example guard_witness_redacted :
  guard_verdict ROutput [(FPass, AFail); (FViolation, ARedact)] = VRedacted.
Proof. reflexivity. Qed.
Example guard_witness_advisory_continues :
  guard_verdict RInput [(FAdvisory, AFail)] = VRedacted.
Proof. reflexivity. Qed.
Example guard_witness_unavailable_warn_still_fails :
  guard_verdict ROutput [(FUnavailable, AWarn)] = VError.
Proof. reflexivity. Qed.
Example guard_witness_input_retry_fails_closed :
  guard_verdict RInput [(FViolation, ARetry)] = VError.
Proof. reflexivity. Qed.
(** The first-halt order, pinned (ruling [governance-decisions-proved:1] (b)). *)
Example guard_witness_retry_first_masks_later_fail :
  guard_verdict ROutput [(FViolation, ARetry); (FViolation, AFail)] = VRetry.
Proof. reflexivity. Qed.
