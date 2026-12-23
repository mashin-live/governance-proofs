(** * BudgetAdmission: spend admission, proved (GAP-6534, lane L127).

    One decision serves every budget the runtime enforces: tokens per run, tokens per
    execution, the declared cost budget, an inherited cost ceiling, a lease ceiling, a storage
    quota, a tier quota. Amounts are naturals in the budget's own unit (tokens, bytes,
    micro-USD). The counters that hold [spent] stay outside; this file decides.

    Founder rulings, 2026-10-12:
      - budget-kernel-admission-form:1 = per resource. Tokens use the RESERVATION form, money
        cost uses the PRE-CHECK form. Both are this one function:
          reservation form: [reserve] = the call's estimate (max(4000, max_tokens) for tokens);
          pre-check form:   [reserve] = 1, so [spent + 1 <= limit] is exactly [spent < limit],
          the runtime's `used >= budget -> deny`.
      - kernel-money-unit:1 = integer micro-USD at the kernel boundary only. The caller rounds
        spend UP and limits DOWN, so a conversion error can only deny early, never admit late.
        The payment rail stays the authority on funds; nothing here reads a balance.

    [nat] here extracts to OCaml [int64] on EVERY target, like every nat in the kernel since
    GAP-6605 (Extraction.v, "One realizer for nat"; GAP-6575 first did it for this module alone),
    so the NIF and the WASI kernel share one domain. Amounts at or above 2^63, and a
    [spent + reserve] past 2^63 - 1, are outside the proof; the native boundary refuses them (ERR,
    which Kore maps to deny). *)

From Coq Require Import Arith Lia Bool List.
Import ListNotations.

Inductive OnExceed : Type := Halt | Warn.
Inductive BVerdict : Type := BAllow | BAllowWarned | BDeny.

(** [None] = no budget declared (unbounded). *)
Definition budget_admit (spent reserve : nat) (limit : option nat) (oe : OnExceed) : BVerdict :=
  match limit with
  | None => BAllow
  | Some l =>
      if spent + reserve <=? l then BAllow
      else match oe with Halt => BDeny | Warn => BAllowWarned end
  end.

(** The effective limit of several contributors (declared, inherited from the caller, deployment,
    tier quota remaining, lease remaining): the tightest one. *)
Definition omin (a b : option nat) : option nat :=
  match a, b with
  | None, x => x
  | x, None => x
  | Some x, Some y => Some (Nat.min x y)
  end.

Definition effective_limit (ls : list (option nat)) : option nat := fold_right omin None ls.

(** ** Theorems *)

Theorem budget_admit_iff : forall s r l oe,
  budget_admit s r l oe = BAllow <-> (l = None \/ exists n, l = Some n /\ s + r <= n).
Proof.
  intros s r l oe. unfold budget_admit. destruct l as [n|]; split; intro H.
  - destruct (s + r <=? n) eqn:E.
    + right. exists n. split; [reflexivity|]. apply Nat.leb_le; exact E.
    + destruct oe; discriminate.
  - destruct H as [H|[m [Hm Hle]]]; [discriminate|]. inversion Hm; subst.
    apply Nat.leb_le in Hle. rewrite Hle. reflexivity.
  - left. reflexivity.
  - reflexivity.
Qed.

(** Only an explicit [Halt] budget ever denies; [Warn] records and continues. *)
Theorem budget_deny_only_halt : forall s r l oe,
  budget_admit s r l oe = BDeny -> oe = Halt /\ exists n, l = Some n /\ n < s + r.
Proof.
  intros s r l oe H. unfold budget_admit in H. destruct l as [n|]; [|discriminate].
  destruct (s + r <=? n) eqn:E; [discriminate|].
  destruct oe; [|discriminate]. split; [reflexivity|].
  exists n. split; [reflexivity|]. apply Nat.leb_gt; exact E.
Qed.

(** A denied spend stays denied: spending only grows, so once refused, refused for good. *)
Theorem budget_denied_stays_denied : forall s s' r l,
  budget_admit s r l Halt = BDeny -> s <= s' -> budget_admit s' r l Halt = BDeny.
Proof.
  intros s s' r l H Hle. unfold budget_admit in *. destruct l as [n|]; [|discriminate].
  destruct (s + r <=? n) eqn:E; [discriminate|]. apply Nat.leb_gt in E.
  destruct (s' + r <=? n) eqn:E'; [apply Nat.leb_le in E'; lia|reflexivity].
Qed.

(** A larger reservation never turns a denial into an allow. *)
Theorem budget_reserve_monotone : forall s r r' l,
  budget_admit s r l Halt = BDeny -> r <= r' -> budget_admit s r' l Halt = BDeny.
Proof.
  intros s r r' l H Hle. unfold budget_admit in *. destruct l as [n|]; [|discriminate].
  destruct (s + r <=? n) eqn:E; [discriminate|]. apply Nat.leb_gt in E.
  destruct (s + r' <=? n) eqn:E'; [apply Nat.leb_le in E'; lia|reflexivity].
Qed.

Lemma omin_le_left : forall a b n, omin a b = Some n -> forall m, a = Some m -> n <= m.
Proof.
  intros a b n H m Ha. subst a. destruct b; simpl in H; inversion H; lia.
Qed.

Lemma omin_le_right : forall a b n, omin a b = Some n -> forall m, b = Some m -> n <= m.
Proof.
  intros a b n H m Hb. subst b. destruct a; simpl in H; inversion H; lia.
Qed.

Lemma effective_limit_le : forall ls n m,
  effective_limit ls = Some n -> In (Some m) ls -> n <= m.
Proof.
  induction ls as [|a t IH]; intros n m H Hin; [destruct Hin|].
  simpl in H. destruct Hin as [Ha|Hin].
  - subst a. eapply omin_le_left; eauto.
  - destruct (effective_limit t) as [k|] eqn:Ek.
    + assert (k <= m) by (eapply IH; eauto).
      assert (n <= k) by (eapply omin_le_right; eauto). lia.
    + exfalso. clear IH H. induction t as [|b t' IH']; [destruct Hin|].
      simpl in Ek. destruct b, (effective_limit t'); simpl in Ek; try discriminate.
      destruct Hin as [Hb|Hin]; [discriminate|]. apply IH'; auto.
Qed.

(** Composition never widens: what the effective limit admits, every contributor admits. This is
    the ceiling-down property a call inherits from its caller (GAP-1749). *)
Theorem budget_effective_limit_narrows : forall s r ls m,
  budget_admit s r (effective_limit ls) Halt = BAllow ->
  In (Some m) ls -> budget_admit s r (Some m) Halt = BAllow.
Proof.
  intros s r ls m H Hin. apply budget_admit_iff in H. apply budget_admit_iff.
  destruct H as [H|[n [Hn Hle]]].
  - exfalso. clear s r. induction ls as [|a t IH]; [destruct Hin|].
    simpl in H. destruct a, (effective_limit t); simpl in H; try discriminate.
    destruct Hin as [Ha|Hin]; [discriminate|]. apply IH; auto.
  - right. exists m. split; [reflexivity|].
    assert (n <= m) by (eapply effective_limit_le; eauto). lia.
Qed.

(** A run as a sequence of (reserve, actual) steps under one halting limit [l]: each step is
    admitted against what has been spent so far, then settles its actual; a denied step halts. *)
Fixpoint run (l s : nat) (steps : list (nat * nat)) : nat :=
  match steps with
  | [] => s
  | (r, a) :: t => if s + r <=? l then run l (s + a) t else s
  end.

(** Reservation form: if every actual stays within its reserve, the run never overdraws. *)
Theorem budget_no_overdraft : forall l steps s,
  s <= l -> Forall (fun p => snd p <= fst p) steps -> run l s steps <= l.
Proof.
  intros l steps. induction steps as [|[r a] t IH]; intros s Hs Hf; simpl; [exact Hs|].
  inversion Hf as [|? ? Hra Ht]; subst; simpl in Hra.
  destruct (s + r <=? l) eqn:E; [|exact Hs]. apply Nat.leb_le in E. apply IH; [lia|exact Ht].
Qed.

(** Pre-check form (or any reserve): overshoot is bounded by the largest single actual. *)
Theorem budget_overshoot_bounded : forall l m steps s,
  s <= l + m -> Forall (fun p => snd p <= m) steps -> run l s steps <= l + m.
Proof.
  intros l m steps. induction steps as [|[r a] t IH]; intros s Hs Hf; simpl; [exact Hs|].
  inversion Hf as [|? ? Ha Ht]; subst; simpl in Ha.
  destruct (s + r <=? l) eqn:E; [|exact Hs]. apply Nat.leb_le in E. apply IH; [lia|exact Ht].
Qed.

(** Spending never goes backwards. *)
Theorem budget_run_monotone : forall l steps s, s <= run l s steps.
Proof.
  intros l steps. induction steps as [|[r a] t IH]; intro s; simpl; [lia|].
  destruct (s + r <=? l); [specialize (IH (s + a)); lia|lia].
Qed.

Example budget_witness_precheck_at_limit : budget_admit 100 1 (Some 100) Halt = BDeny.
Proof. reflexivity. Qed.
Example budget_witness_precheck_below : budget_admit 99 1 (Some 100) Halt = BAllow.
Proof. reflexivity. Qed.
Example budget_witness_warn : budget_admit 100 1 (Some 100) Warn = BAllowWarned.
Proof. reflexivity. Qed.
Example budget_witness_inherited_tighter :
  effective_limit [Some 500; Some 200; None] = Some 200.
Proof. reflexivity. Qed.
