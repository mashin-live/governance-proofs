(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * RunSequencingIndexed: the run checker over an index of the record, proved EQUAL to valid_run

    GAP-7821 (lane L1035). [RunSequencing.valid_run] states every law's check as a scan over the
    whole record ([ex_ev] walks [indexed r]) from every position, and looks each step up in the
    plan by a linear [find], so a record of thousands of events costs seconds at its seal (L1005
    measured 4000 steps / 12000 events at about 7 s; this lane, 17.2 s on the native CLI).

    [valid_run_indexed] builds, in one pass over the record, an INDEX: the plan's steps by name
    and the record's positions by step id, by step name (starts, ends, decisions apart), by the
    chain a start enters, by the [on failure] a failing end is caught by, and by the [on failure]
    whose handler a start is in. Every check then reads only the positions the index files under
    the key its question names, where [valid_run] scanned the whole record. Two questions of the
    shape "the last X before i" (a decide's arm, a handler's window, a directive's decision) read
    only that last position.

    The LAWS do not change and are not restated: this file proves

      [valid_run_indexed_eq : forall p r, valid_run_indexed p r = valid_run p r]

    on every plan and record, the same verdict, law, position and step name, so every theorem
    RunSequencing.v proves of [valid_run] ([valid_run_ok_iff], [valid_run_violation_breaks],
    ...) holds of the function the runtime calls, and is restated below for it by rewriting.
    Nothing is admitted and nothing is assumed.

    Dependencies: the Coq standard library and RunSequencing. *)

From Coq Require Import Bool List String Ascii Arith Lia.
From MashinGov Require Import RunSequencing.
Import ListNotations.
Open Scope string_scope.

(* ================================================================= *)
(* A binary trie keyed by the bits of a string                        *)
(* ================================================================= *)

Inductive trie (A : Type) : Type :=
| TLeaf : trie A
| TNode : trie A -> option A -> trie A -> trie A.

Arguments TLeaf {A}.
Arguments TNode {A} _ _ _.

(** The key of a string: its characters' bits, low bit first. The proofs read the trie through
    this list; the code below walks the string directly and is proved equal to it. *)
Definition ascii_bits (c : ascii) : list bool :=
  match c with Ascii b0 b1 b2 b3 b4 b5 b6 b7 => [b0; b1; b2; b3; b4; b5; b6; b7] end.

Fixpoint key (s : string) : list bool :=
  match s with
  | EmptyString => []
  | String c t => ascii_bits c ++ key t
  end.

Fixpoint tget {A} (k : list bool) (m : trie A) : option A :=
  match m with
  | TLeaf => None
  | TNode l v r => match k with [] => v | b :: k' => tget k' (if b then r else l) end
  end.

Fixpoint tset {A} (k : list bool) (x : A) (m : trie A) : trie A :=
  match k with
  | [] => match m with TLeaf => TNode TLeaf (Some x) TLeaf | TNode l _ r => TNode l (Some x) r end
  | b :: k' =>
      match m with
      | TLeaf => if b then TNode TLeaf None (tset k' x TLeaf) else TNode (tset k' x TLeaf) None TLeaf
      | TNode l v r => if b then TNode l v (tset k' x r) else TNode (tset k' x l) v r
      end
  end.

Lemma tget_leaf : forall A k, @tget A k TLeaf = None.
Proof. intros A k. destruct k; reflexivity. Qed.

Lemma tget_tset_same : forall A k (x : A) m, tget k (tset k x m) = Some x.
Proof.
  intros A k. induction k as [|b k IH]; intros x m.
  - destruct m; reflexivity.
  - destruct m, b; simpl; apply IH.
Qed.

Lemma tget_tset_other : forall A k k' (x : A) m, k <> k' -> tget k' (tset k x m) = tget k' m.
Proof.
  intros A k. induction k as [|b k IH]; intros k' x m Hne.
  - destruct k' as [|b' k']; [congruence|].
    destruct m, b'; simpl; try rewrite tget_leaf; reflexivity.
  - destruct k' as [|b' k'].
    + destruct m, b; reflexivity.
    + destruct m, b, b'; simpl; try (rewrite IH by congruence); try rewrite tget_leaf;
        reflexivity.
Qed.

(** The code's walk: one character at a time, eight bits each, with no list built. *)
Definition down {A} (b : bool) (m : trie A) : trie A :=
  match m with TLeaf => TLeaf | TNode l _ r => if b then r else l end.

Definition root {A} (m : trie A) : option A := match m with TLeaf => None | TNode _ v _ => v end.

Definition upd {A} (b : bool) (f : trie A -> trie A) (m : trie A) : trie A :=
  match m with
  | TLeaf => if b then TNode TLeaf None (f TLeaf) else TNode (f TLeaf) None TLeaf
  | TNode l v r => if b then TNode l v (f r) else TNode (f l) v r
  end.

Definition setroot {A} (x : A) (m : trie A) : trie A :=
  match m with TLeaf => TNode TLeaf (Some x) TLeaf | TNode l _ r => TNode l (Some x) r end.

Fixpoint sget {A} (s : string) (m : trie A) : option A :=
  match s with
  | EmptyString => root m
  | String (Ascii b0 b1 b2 b3 b4 b5 b6 b7) t =>
      sget t (down b7 (down b6 (down b5 (down b4 (down b3 (down b2 (down b1 (down b0 m))))))))
  end.

Fixpoint sset {A} (s : string) (x : A) (m : trie A) : trie A :=
  match s with
  | EmptyString => setroot x m
  | String (Ascii b0 b1 b2 b3 b4 b5 b6 b7) t =>
      upd b0 (upd b1 (upd b2 (upd b3 (upd b4 (upd b5 (upd b6 (upd b7 (sset t x)))))))) m
  end.

Lemma tget_cons : forall A b k (m : trie A), tget (b :: k) m = tget k (down b m).
Proof. intros A b k m. destruct m; simpl; [rewrite tget_leaf|]; reflexivity. Qed.

Lemma tset_cons : forall A b k (x : A) m, tset (b :: k) x m = upd b (tset k x) m.
Proof. intros A b k x m. destruct m; reflexivity. Qed.

Lemma sget_spec : forall A s (m : trie A), sget s m = tget (key s) m.
Proof.
  intros A s. induction s as [|c t IH]; intros m.
  - destruct m; reflexivity.
  - destruct c as [b0 b1 b2 b3 b4 b5 b6 b7]. cbn [sget key ascii_bits app].
    rewrite !tget_cons. apply IH.
Qed.

Lemma upd_ext : forall A b (f g : trie A -> trie A) m,
  (forall m', f m' = g m') -> upd b f m = upd b g m.
Proof. intros A b f g m H. destruct m, b; simpl; rewrite H; reflexivity. Qed.

Lemma sset_spec : forall A s (x : A) m, sset s x m = tset (key s) x m.
Proof.
  intros A s. induction s as [|c t IH]; intros x m.
  - destruct m; reflexivity.
  - destruct c as [b0 b1 b2 b3 b4 b5 b6 b7]. cbn [sset key ascii_bits app].
    do 8 (rewrite tset_cons; apply upd_ext; intros ?).
    apply IH.
Qed.

(* ================================================================= *)
(* Buckets: every element filed under each of its keys                *)
(* ================================================================= *)

(** The proofs' view: a bucket under a bit-list key. *)
Definition tlist {A} (k : list bool) (m : trie (list A)) : list A :=
  match tget k m with Some l => l | None => [] end.

Definition tadd {A} (k : list bool) (x : A) (m : trie (list A)) : trie (list A) :=
  tset k (x :: tlist k m) m.

Lemma tlist_tadd : forall A k k' (x : A) m,
  tlist k' (tadd k x m) =
  if list_eq_dec Bool.bool_dec k k' then x :: tlist k' m else tlist k' m.
Proof.
  intros A k k' x m. unfold tadd. destruct (list_eq_dec Bool.bool_dec k k') as [Heq|Hne].
  - subst k'. unfold tlist at 1. rewrite tget_tset_same. reflexivity.
  - unfold tlist at 1. rewrite tget_tset_other by exact Hne. reflexivity.
Qed.

Definition tadd_all {A} (ks : list (list bool)) (x : A) (m : trie (list A)) : trie (list A) :=
  fold_right (fun k m' => tadd k x m') m ks.

Lemma in_tadd_all : forall A ks k (x y : A) m,
  In y (tlist k (tadd_all ks x m)) <-> (In k ks /\ y = x) \/ In y (tlist k m).
Proof.
  intros A ks. induction ks as [|k0 ks IH]; intros k x y m.
  - simpl. tauto.
  - change (tadd_all (k0 :: ks) x m) with (tadd k0 x (tadd_all ks x m)).
    rewrite tlist_tadd. destruct (list_eq_dec Bool.bool_dec k0 k) as [Heq|Hne].
    + subst k0. simpl. rewrite IH. split.
      * intros [H|[[H1 H2]|H]]; [left; split; [left; reflexivity|symmetry; exact H]
                                | left; split; [right; exact H1|exact H2] | right; exact H].
      * intros [[[H1|H1] H2]|H]; [left; symmetry; exact H2 | right; left; split; assumption
                                 | right; right; exact H].
    + rewrite IH. simpl. split.
      * intros [[H1 H2]|H]; [left; split; [right; exact H1|exact H2] | right; exact H].
      * intros [[[H1|H1] H2]|H]; [congruence | left; split; assumption | right; exact H].
Qed.

Definition bucket {A} (keys : A -> list (list bool)) (l : list A) : trie (list A) :=
  fold_right (fun x m => tadd_all (keys x) x m) TLeaf l.

Lemma bucket_spec : forall A keys (l : list A) k y,
  In y (tlist k (bucket keys l)) <-> In y l /\ In k (keys y).
Proof.
  intros A keys l. induction l as [|a l IH]; intros k y.
  - unfold bucket, tlist. simpl. rewrite tget_leaf. simpl. tauto.
  - change (bucket keys (a :: l)) with (tadd_all (keys a) a (bucket keys l)).
    rewrite in_tadd_all, IH. simpl. split.
    + intros [[H1 H2]|[H1 H2]]; [subst y; split; [left; reflexivity|exact H1]
                                | split; [right; exact H1|exact H2]].
    + intros [[H1|H1] H2]; [subst a; left; split; [exact H2|reflexivity]
                           | right; split; assumption].
Qed.

(** One key per element, order kept: the plan's steps by name. *)
Definition sbucket {A} (keyf : A -> list bool) (l : list A) : trie (list A) :=
  fold_right (fun x m => tadd (keyf x) x m) TLeaf l.

Lemma sbucket_spec : forall A keyf (l : list A) k,
  tlist k (sbucket keyf l) =
  filter (fun x => if list_eq_dec Bool.bool_dec (keyf x) k then true else false) l.
Proof.
  intros A keyf l. induction l as [|a l IH]; intros k.
  - unfold sbucket, tlist. simpl. rewrite tget_leaf. reflexivity.
  - change (sbucket keyf (a :: l)) with (tadd (keyf a) a (sbucket keyf l)).
    rewrite tlist_tadd. simpl. rewrite IH.
    destruct (list_eq_dec Bool.bool_dec (keyf a) k); reflexivity.
Qed.

(** The code's view: the same buckets under string keys, walked character by character. *)
Definition sl {A} (s : string) (m : trie (list A)) : list A :=
  match sget s m with Some l => l | None => [] end.

Definition sadd {A} (s : string) (x : A) (m : trie (list A)) : trie (list A) :=
  sset s (x :: sl s m) m.

Definition sadd_all {A} (ss : list string) (x : A) (m : trie (list A)) : trie (list A) :=
  fold_right (fun s m' => sadd s x m') m ss.

Definition sbucket_s {A} (keys : A -> list string) (l : list A) : trie (list A) :=
  fold_right (fun x m => sadd_all (keys x) x m) TLeaf l.

Definition sbucket1 {A} (keyf : A -> string) (l : list A) : trie (list A) :=
  fold_right (fun x m => sadd (keyf x) x m) TLeaf l.

Lemma sl_spec : forall A s (m : trie (list A)), sl s m = tlist (key s) m.
Proof. intros. unfold sl, tlist. rewrite sget_spec. reflexivity. Qed.

Lemma sadd_spec : forall A s (x : A) m, sadd s x m = tadd (key s) x m.
Proof. intros. unfold sadd, tadd. rewrite sset_spec, sl_spec. reflexivity. Qed.

Lemma sadd_all_spec : forall A ss (x : A) m, sadd_all ss x m = tadd_all (map key ss) x m.
Proof.
  intros A ss. induction ss as [|s ss IH]; intros x m; [reflexivity|].
  change (sadd s x (sadd_all ss x m) = tadd (key s) x (tadd_all (map key ss) x m)).
  rewrite IH. apply sadd_spec.
Qed.

Lemma sbucket_s_spec : forall A keys (l : list A),
  sbucket_s keys l = bucket (fun x => map key (keys x)) l.
Proof.
  intros A keys l. induction l as [|a l IH]; [reflexivity|].
  change (sadd_all (keys a) a (sbucket_s keys l) =
          tadd_all (map key (keys a)) a (bucket (fun x => map key (keys x)) l)).
  rewrite IH. apply sadd_all_spec.
Qed.

Lemma sbucket1_spec : forall A keyf (l : list A),
  sbucket1 keyf l = sbucket (fun x => key (keyf x)) l.
Proof.
  intros A keyf l. induction l as [|a l IH]; [reflexivity|].
  change (sadd (keyf a) a (sbucket1 keyf l) =
          tadd (key (keyf a)) a (sbucket (fun x => key (keyf x)) l)).
  rewrite IH. apply sadd_spec.
Qed.

Lemma in_sl_bucket : forall A keys (l : list A) s y,
  In y l -> In s (keys y) -> In y (sl s (sbucket_s keys l)).
Proof.
  intros A keys l s y Hy Hs. rewrite sl_spec, sbucket_s_spec. apply bucket_spec.
  split; [exact Hy | apply in_map; exact Hs].
Qed.

Lemma sl_bucket_in : forall A keys (l : list A) s y, In y (sl s (sbucket_s keys l)) -> In y l.
Proof.
  intros A keys l s y H. rewrite sl_spec, sbucket_s_spec in H. apply bucket_spec in H. tauto.
Qed.

(* ================================================================= *)
(* List facts                                                         *)
(* ================================================================= *)

Lemma existsb_ext_in : forall A (f g : A -> bool) l,
  (forall x, In x l -> f x = g x) -> existsb f l = existsb g l.
Proof.
  intros A f g l. induction l as [|a l IH]; intros H; simpl; [reflexivity|].
  rewrite (H a (or_introl eq_refl)), IH; [reflexivity|]. intros x Hx. apply H. right. exact Hx.
Qed.

Lemma forallb_ext_in : forall A (f g : A -> bool) l,
  (forall x, In x l -> f x = g x) -> forallb f l = forallb g l.
Proof.
  intros A f g l. induction l as [|a l IH]; intros H; simpl; [reflexivity|].
  rewrite (H a (or_introl eq_refl)), IH; [reflexivity|]. intros x Hx. apply H. right. exact Hx.
Qed.

Lemma find_ext_in : forall A (f g : A -> bool) l,
  (forall x, In x l -> f x = g x) -> find f l = find g l.
Proof.
  intros A f g l. induction l as [|a l IH]; intros H; simpl; [reflexivity|].
  rewrite (H a (or_introl eq_refl)). destruct (g a); [reflexivity|].
  apply IH. intros x Hx. apply H. right. exact Hx.
Qed.

Lemma find_filter : forall A (f g : A -> bool) l,
  (forall x, f x = true -> g x = true) -> find f (filter g l) = find f l.
Proof.
  intros A f g l H. induction l as [|a l IH]; simpl; [reflexivity|].
  destruct (g a) eqn:Eg; simpl.
  - destruct (f a); [reflexivity | exact IH].
  - destruct (f a) eqn:Ef; [rewrite (H a Ef) in Eg; discriminate | exact IH].
Qed.

(* ================================================================= *)
(* The plan by name                                                   *)
(* ================================================================= *)

Definition plan_index (p : Plan) : trie (list PStep) := sbucket1 ps_name (pl_steps p).

Definition lookupI (pm : trie (list PStep)) (n : string) : option PStep :=
  find (fun s => String.eqb (ps_name s) n) (sl n pm).

Lemma lookupI_spec : forall p n, lookupI (plan_index p) n = lookup p n.
Proof.
  intros p n. unfold lookupI, plan_index, lookup.
  rewrite sl_spec, sbucket1_spec, sbucket_spec. apply find_filter.
  intros s H. apply String.eqb_eq in H. subst n.
  destruct (list_eq_dec Bool.bool_dec (key (ps_name s)) (key (ps_name s)));
    [reflexivity | congruence].
Qed.

Definition fieldI {A} (f : PStep -> list A) (pm : trie (list PStep)) (n : string) : list A :=
  match lookupI pm n with Some s => f s | None => [] end.

Lemma fieldI_spec : forall A (f : PStep -> list A) p n, fieldI f (plan_index p) n = field f p n.
Proof. intros. unfold fieldI, field. rewrite lookupI_spec. reflexivity. Qed.

Definition loop_relatedI (pm : trie (list PStep)) (n r : string) : bool :=
  String.eqb n r || existsb (fun l => mem l (fieldI ps_iter pm r)) (fieldI ps_iter pm n).

Lemma loop_relatedI_spec : forall p n r, loop_relatedI (plan_index p) n r = loop_related p n r.
Proof.
  intros. unfold loop_relatedI, loop_related, iter_of. rewrite !fieldI_spec. reflexivity.
Qed.

(* ================================================================= *)
(* The index of a record                                              *)
(* ================================================================= *)

(** The keys a position is filed under, one function per bucket. *)
Definition k_sid (e : Ev) : list string :=
  match e with EStart sid _ => [sid] | EEnd sid _ _ _ => [sid] | _ => [] end.
Definition k_start (e : Ev) : list string := match e with EStart _ n => [n] | _ => [] end.
Definition k_end (e : Ev) : list string := match e with EEnd _ n _ _ => [n] | _ => [] end.
Definition k_gov (e : Ev) : list string := match e with EGov n _ => [n] | _ => [] end.
(** L2230: what can close a slip, by step name: an effect outcome, a decision, or an end (only a
    "denied" end closes one; the check reads the status). *)
Definition k_close (e : Ev) : list string :=
  match e with EEffect n _ => [n] | EGov n _ => [n] | EEnd _ n _ _ => [n] | _ => [] end.

(** A start, by the chain its step's flow transfer enters. *)
Definition k_target (pm : trie (list PStep)) (e : Ev) : list string :=
  match e with
  | EStart _ m => match lookupI pm m with
                  | Some s => match ps_target s with Some c => [c] | None => [] end
                  | None => [] end
  | _ => [] end.

(** A failing end, by each [on failure] that catches its step. *)
Definition k_guard (pm : trie (list PStep)) (e : Ev) : list string :=
  match e with
  | EEnd _ g st _ => if is_failure st then fieldI ps_catch pm g else []
  | _ => [] end.

(** A start, by each [on failure] whose handler its step is in. *)
Definition k_handler (pm : trie (list PStep)) (e : Ev) : list string :=
  match e with EStart _ h => fieldI ps_handler pm h | _ => [] end.

Definition ev_index (keys : Ev -> list string) (l : list (nat * Ev)) : trie (list (nat * Ev)) :=
  sbucket_s (fun pe => keys (snd pe)) l.

Record Ix : Type := mkIx {
  ix_plan : trie (list PStep);
  ix_sid : trie (list (nat * Ev));
  ix_start : trie (list (nat * Ev));
  ix_end : trie (list (nat * Ev));
  ix_gov : trie (list (nat * Ev));
  ix_target : trie (list (nat * Ev));
  ix_guard : trie (list (nat * Ev));
  ix_handler : trie (list (nat * Ev));
  ix_close : trie (list (nat * Ev));
  ix_entry : option string;
  ix_outcome : string
}.

Definition index (p : Plan) (r : Rec) : Ix :=
  let pm := plan_index p in
  let l := indexed r in
  mkIx pm (ev_index k_sid l) (ev_index k_start l) (ev_index k_end l) (ev_index k_gov l)
       (ev_index (k_target pm) l) (ev_index (k_guard pm) l) (ev_index (k_handler pm) l)
       (ev_index k_close l) (entry_chain p r) (rc_outcome r).

(** Some filed position satisfies [f]: [ex_ev] over one bucket. *)
Definition exb (l : list (nat * Ev)) (f : nat -> Ev -> bool) : bool :=
  existsb (fun pe => f (fst pe) (snd pe)) l.

Lemma exb_ext : forall l f g,
  (forall j e, In (j, e) l -> f j e = g j e) -> exb l f = exb l g.
Proof.
  intros l f g H. unfold exb. apply existsb_ext_in. intros [j e] Hin. apply H. exact Hin.
Qed.

(** THE INDEX LEMMA. A scan of the whole record for a position satisfying [f] answers the same
    as a scan of one bucket, when every position [f] accepts is filed under that bucket's key;
    and the bucket may be scanned with any [g] that agrees with [f] on the record. *)
Lemma ex_ev_index : forall r keys s f g,
  (forall i e, at_ r i e -> f i e = true -> In s (keys e)) ->
  (forall i e, at_ r i e -> g i e = f i e) ->
  ex_ev r f = exb (sl s (ev_index keys (indexed r))) g.
Proof.
  intros r keys s f g Hkey Hg. apply eq_iff_eq_true. rewrite ex_ev_spec. unfold exb.
  rewrite existsb_exists. split.
  - intros [i [e [Hat Hf]]]. exists (i, e). split.
    + apply in_sl_bucket; [apply indexed_spec; exact Hat | apply (Hkey i e Hat Hf)].
    + simpl. rewrite (Hg i e Hat). exact Hf.
  - intros [[i e] [Hin Hgt]]. simpl in Hgt. apply sl_bucket_in in Hin.
    apply indexed_spec in Hin. exists i, e. split; [exact Hin|].
    rewrite <- (Hg i e Hin). exact Hgt.
Qed.

Lemma first_bad_ext : forall r f g,
  (forall i e, at_ r i e -> f i e = g i e) -> first_bad r f = first_bad r g.
Proof.
  intros r f g H. unfold first_bad. apply find_ext_in. intros [i e] Hin. simpl.
  apply indexed_spec in Hin. rewrite (H i e Hin). reflexivity.
Qed.

Lemma ix_plan_eq : forall p r, ix_plan (index p r) = plan_index p.
Proof. reflexivity. Qed.
Lemma ix_sid_eq : forall p r, ix_sid (index p r) = ev_index k_sid (indexed r).
Proof. reflexivity. Qed.
Lemma ix_start_eq : forall p r, ix_start (index p r) = ev_index k_start (indexed r).
Proof. reflexivity. Qed.
Lemma ix_end_eq : forall p r, ix_end (index p r) = ev_index k_end (indexed r).
Proof. reflexivity. Qed.
Lemma ix_gov_eq : forall p r, ix_gov (index p r) = ev_index k_gov (indexed r).
Proof. reflexivity. Qed.
Lemma ix_target_eq : forall p r,
  ix_target (index p r) = ev_index (k_target (plan_index p)) (indexed r).
Proof. reflexivity. Qed.
Lemma ix_guard_eq : forall p r,
  ix_guard (index p r) = ev_index (k_guard (plan_index p)) (indexed r).
Proof. reflexivity. Qed.
Lemma ix_handler_eq : forall p r,
  ix_handler (index p r) = ev_index (k_handler (plan_index p)) (indexed r).
Proof. reflexivity. Qed.
Lemma ix_close_eq : forall p r, ix_close (index p r) = ev_index k_close (indexed r).
Proof. reflexivity. Qed.
Lemma ix_entry_eq : forall p r, ix_entry (index p r) = entry_chain p r.
Proof. reflexivity. Qed.
Lemma ix_outcome_eq : forall p r, ix_outcome (index p r) = rc_outcome r.
Proof. reflexivity. Qed.

Ltac ixrw :=
  rewrite ?ix_plan_eq, ?ix_sid_eq, ?ix_start_eq, ?ix_end_eq, ?ix_gov_eq, ?ix_target_eq,
          ?ix_guard_eq, ?ix_handler_eq, ?ix_close_eq, ?ix_entry_eq, ?ix_outcome_eq.

(** Every position a check's question accepts is filed under the key it asks for. *)
Ltac keycond :=
  let i := fresh "i" in let e := fresh "e" in let Ha := fresh "Ha" in let H := fresh "H" in
  intros i e Ha H; destruct e; simpl in H; try discriminate;
  repeat match type of H with
         | context [match ?o with Some _ => _ | None => _ end] => destruct o; try discriminate
         end;
  bsimpl; simpl; auto.

(** The bucket scan answers what the record scan answers. *)
Ltac exI := symmetry; apply ex_ev_index; [keycond | intros; reflexivity].

(* ================================================================= *)
(* The indexed checks, one per law                                    *)
(* ================================================================= *)

Section Checks.
Variable ix : Ix.
Let pm := ix_plan ix.

Definition okI_planned (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n => match lookupI pm n with Some _ => true | None => false end
  | _ => true
  end.

Definition okI_one_start (i : nat) (e : Ev) : bool :=
  match e with
  | EStart sid _ =>
      negb (exb (sl sid (ix_sid ix)) (fun j e' => match e' with
                                                 | EStart sid' _ => String.eqb sid sid' && negb (Nat.eqb i j)
                                                 | _ => false end))
  | _ => true
  end.

Definition okI_one_end (i : nat) (e : Ev) : bool :=
  match e with
  | EEnd sid n _ _ =>
      exb (sl sid (ix_sid ix)) (fun j e' => match e' with
                                           | EStart sid' n' => Nat.ltb j i && String.eqb sid sid' && String.eqb n n'
                                           | _ => false end) &&
      negb (exb (sl sid (ix_sid ix)) (fun k e' => match e' with
                                                 | EEnd sid' _ _ _ => String.eqb sid sid' && negb (Nat.eqb k i)
                                                 | _ => false end))
  | _ => true
  end.

Definition okI_closed (i : nat) (e : Ev) : bool :=
  match e with
  | EStart sid _ =>
      negb (String.eqb (ix_outcome ix) "success") ||
      exb (sl sid (ix_sid ix)) (fun j e' => match e' with
                                           | EEnd sid' _ _ _ => Nat.ltb i j && String.eqb sid sid'
                                           | _ => false end)
  | _ => true
  end.

Definition inflightI (x : string) (i : nat) : bool :=
  exb (sl x (ix_start ix)) (fun j e' => match e' with
    | EStart sid' x' =>
        String.eqb x x' && Nat.ltb j i &&
        negb (exb (sl sid' (ix_sid ix)) (fun k e'' => match e'' with
                                                     | EEnd s'' _ _ _ => String.eqb sid' s'' && Nat.ltb j k && Nat.ltb k i
                                                     | _ => false end))
    | _ => false end).

Definition startsAfterI (x : string) (i : nat) : bool :=
  exb (sl x (ix_start ix)) (fun j e' => match e' with
    | EStart _ x' => String.eqb x x' && Nat.ltb i j
    | _ => false end).

Definition okI_input_bound (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n =>
      forallb (fun x => negb (inflightI x i) && (loop_relatedI pm n x || negb (startsAfterI x i)))
              (fieldI ps_reads pm n)
  | _ => true
  end.

Definition noEndBetweenI (t : string) (a b : nat) : bool :=
  negb (exb (sl t (ix_end ix)) (fun m e => match e with
                                          | EEnd _ t' _ _ => String.eqb t t' && Nat.ltb a m && Nat.ltb m b
                                          | _ => false end)).

Definition okI_branch_arm (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n =>
      forallb (fun d =>
        exb (sl d (ix_end ix)) (fun j e' => match e' with
          | EEnd _ d' _ (Some a) =>
              String.eqb d d' && Nat.ltb j i && mem_pair (d, a) (fieldI ps_arms pm n) &&
              noEndBetweenI d j i
          | _ => false end))
        (map fst (fieldI ps_arms pm n))
  | _ => true
  end.

Definition okI_declared_arm (i : nat) (e : Ev) : bool :=
  match e with
  | EEnd _ d _ (Some a) =>
      match lookupI pm d with
      | Some s => match kind_class (ps_kind s) with
                  | Some KDecide => mem a (ps_decide_arms s)
                  | _ => true end
      | None => true
      end
  | _ => true
  end.

Definition okI_flow_entered (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n =>
      match lookupI pm n with
      | Some s =>
          opt_eqb (ix_entry ix) (Some (ps_chain s)) ||
          exb (sl (ps_chain s) (ix_target ix)) (fun j e' => match e' with
            | EStart _ m => Nat.ltb j i &&
                match lookupI pm m with
                | Some s' => opt_eqb (ps_target s') (Some (ps_chain s))
                | None => false end
            | _ => false end)
      | None => true
      end
  | _ => true
  end.

Definition okI_loop_entered (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n =>
      forallb (fun l => exb (sl l (ix_end ix)) (fun j e' => match e' with
                                                           | EEnd _ l' _ _ => String.eqb l l' && Nat.ltb j i
                                                           | _ => false end))
              (fieldI ps_loops pm n)
  | _ => true
  end.

Definition failureBetweenI (t : string) (w k : nat) : bool :=
  exb (sl t (ix_guard ix)) (fun f e => match e with
    | EEnd _ g stf _ => Nat.ltb w f && Nat.ltb f k && is_failure stf && mem t (fieldI ps_catch pm g)
    | _ => false end).

Definition okI_handler (k : nat) (e : Ev) : bool :=
  match e with
  | EStart _ h =>
      forallb (fun t =>
        exb (sl t (ix_end ix)) (fun w e' => match e' with
          | EEnd _ t' _ _ => String.eqb t t' && Nat.ltb w k && noEndBetweenI t w k &&
                             failureBetweenI t w k
          | _ => false end))
        (fieldI ps_handler pm h)
  | _ => true
  end.

Definition okI_handled (f : nat) (e : Ev) : bool :=
  match e with
  | EEnd _ g st _ =>
      negb (String.eqb (ix_outcome ix) "success") || negb (is_failure st) ||
      forallb (fun t =>
        exb (sl t (ix_handler ix)) (fun k e' => match e' with
          | EStart _ h => Nat.ltb f k && mem t (fieldI ps_handler pm h) && noEndBetweenI t f k
          | _ => false end))
        (fieldI ps_catch pm g)
  | _ => true
  end.

Definition okI_on_failure (i : nat) (e : Ev) : bool := okI_handler i e && okI_handled i e.

Definition okI_failure_halts (i : nat) (e : Ev) : bool :=
  match e with
  | EEnd _ g st _ =>
      negb (String.eqb (ix_outcome ix) "success") || negb (String.eqb st "failed") ||
      negb (match fieldI ps_catch pm g with [] => true | _ => false end)
  | _ => true
  end.

Definition noSidEndI (sid : string) (a b : nat) : bool :=
  negb (exb (sl sid (ix_sid ix)) (fun j e => match e with
                                            | EEnd s _ _ _ => String.eqb sid s && Nat.ltb a j && Nat.ltb j b
                                            | _ => false end)).

Definition noGovBetweenI (n : string) (a b : nat) : bool :=
  negb (exb (sl n (ix_gov ix)) (fun m e => match e with
                                          | EGov n' _ => String.eqb n n' && Nat.ltb a m && Nat.ltb m b
                                          | _ => false end)).

Definition okI_governed (x : nat) (e : Ev) : bool :=
  match e with
  | EEffect n _ =>
      exb (sl n (ix_start ix)) (fun i e' => match e' with
        | EStart sid n' => String.eqb n n' && Nat.ltb i x && noSidEndI sid i x
        | _ => false end) &&
      exb (sl n (ix_gov ix)) (fun g e' => match e' with
        | EGov n' d => String.eqb n n' && String.eqb d "allow" && Nat.ltb g x &&
                       noGovBetweenI n g x && noEndBetweenI n g x
        | _ => false end)
  | _ => true
  end.

(** [LSlipClosed] (L2230): the allow is read from the step's decisions, the closure from its
    effect outcomes, its non-allow decisions and its "denied" ends. *)
Definition okI_slip_closed (k : nat) (e : Ev) : bool :=
  match e with
  | ESlip n =>
      exb (sl n (ix_gov ix)) (fun g e' => match e' with
        | EGov n' d => String.eqb n n' && String.eqb d "allow" && Nat.ltb g k
        | _ => false end) &&
      exb (sl n (ix_close ix)) (fun j e' => match e' with
        | EEffect n' _ => String.eqb n n' && Nat.ltb k j
        | EGov n' d => String.eqb n n' && negb (String.eqb d "allow") && Nat.ltb k j
        | EEnd _ n' st _ => String.eqb n n' && String.eqb st "denied" && Nat.ltb k j
        | _ => false end)
  | _ => true
  end.

Definition okI_await_resume (k : nat) (e : Ev) : bool :=
  match e with
  | EResume n =>
      exb (sl n (ix_start ix)) (fun i e' => match e' with
        | EStart sid n' =>
            String.eqb n n' && Nat.ltb i k && noSidEndI sid i k &&
            exb (sl n (ix_gov ix)) (fun g e'' => match e'' with
              | EGov n'' d => String.eqb n n'' && String.eqb d "allow" && Nat.ltb i g && Nat.ltb g k
              | _ => false end) &&
            exb (sl n (ix_gov ix)) (fun g e'' => match e'' with
              | EGov n'' _ => String.eqb n n'' && Nat.ltb k g && noSidEndI sid k g
              | _ => false end)
        | _ => false end)
  | _ => true
  end.

Definition okI_branches_run (w : nat) (e : Ev) : bool :=
  match e with
  | EEnd _ q _ _ =>
      negb (String.eqb (ix_outcome ix) "success") ||
      match lookupI pm q with
      | Some s => match kind_class (ps_kind s) with
                  | Some KParallel =>
                      forallb (fun h => exb (sl h (ix_start ix)) (fun k e' => match e' with
                                                                            | EStart _ h' => String.eqb h h' && Nat.ltb w k
                                                                            | _ => false end))
                              (ps_heads s)
                  | _ => true end
      | None => true
      end
  | _ => true
  end.

End Checks.

(* ================================================================= *)
(* "The last X before i": one candidate instead of every X            *)
(* ================================================================= *)

(** The selected position of greatest index below [i] in a bucket. Three checks ask "is there
    an X before i with no other X between": that X can only be the LAST one before i, so its
    question is asked of that one position. *)
Definition last_before (sel : nat -> Ev -> bool) (i : nat) (l : list (nat * Ev))
  : option (nat * Ev) :=
  fold_right (fun pe acc =>
    if sel (fst pe) (snd pe) && Nat.ltb (fst pe) i then
      match acc with
      | Some q => if Nat.ltb (fst q) (fst pe) then Some pe else acc
      | None => Some pe
      end
    else acc) None l.

Lemma last_before_none : forall sel i l, last_before sel i l = None ->
  forall pe, In pe l -> sel (fst pe) (snd pe) = true -> fst pe < i -> False.
Proof.
  intros sel i l. induction l as [|a l IH]; intros H pe Hin Hs Hlt; [destruct Hin|].
  simpl in H. destruct (sel (fst a) (snd a) && Nat.ltb (fst a) i) eqn:Ea.
  - destruct (last_before sel i l) as [q|];
      [destruct (Nat.ltb (fst q) (fst a)); discriminate | discriminate].
  - destruct Hin as [Heq|Hin].
    + subst a. rewrite Hs in Ea. simpl in Ea. apply Nat.ltb_ge in Ea. lia.
    + exact (IH H pe Hin Hs Hlt).
Qed.

Lemma last_before_some : forall sel i l q, last_before sel i l = Some q ->
  In q l /\ sel (fst q) (snd q) = true /\ fst q < i /\
  (forall pe, In pe l -> sel (fst pe) (snd pe) = true -> fst pe < i -> fst pe <= fst q).
Proof.
  intros sel i l. induction l as [|a l IH]; intros q H; [discriminate|].
  simpl in H. destruct (sel (fst a) (snd a) && Nat.ltb (fst a) i) eqn:Ea.
  - apply andb_true_iff in Ea. destruct Ea as [Esel Elt]. apply Nat.ltb_lt in Elt.
    destruct (last_before sel i l) as [q'|] eqn:Eacc.
    + destruct (IH q' eq_refl) as [Hq'in [Hq's [Hq'lt Hq'max]]].
      destruct (Nat.ltb (fst q') (fst a)) eqn:Eq.
      * inversion H; subst q. apply Nat.ltb_lt in Eq.
        split; [left; reflexivity|]. split; [exact Esel|]. split; [exact Elt|].
        intros pe [Heq|Hin] Hs Hlt; [subst; lia|]. specialize (Hq'max pe Hin Hs Hlt). lia.
      * inversion H; subst q. apply Nat.ltb_ge in Eq.
        split; [right; exact Hq'in|]. split; [exact Hq's|]. split; [exact Hq'lt|].
        intros pe [Heq|Hin] Hs Hlt; [subst; lia|]. exact (Hq'max pe Hin Hs Hlt).
    + inversion H; subst q. split; [left; reflexivity|]. split; [exact Esel|].
      split; [exact Elt|]. intros pe [Heq|Hin] Hs Hlt; [subst; lia|].
      exfalso. exact (last_before_none sel i l Eacc pe Hin Hs Hlt).
  - destruct (IH q H) as [Hin [Hs [Hlt Hmax]]]. split; [right; exact Hin|].
    split; [exact Hs|]. split; [exact Hlt|].
    intros pe [Heq|Hin'] Hs' Hlt'; [|exact (Hmax pe Hin' Hs' Hlt')].
    subst pe. rewrite Hs' in Ea. simpl in Ea. apply Nat.ltb_ge in Ea. lia.
Qed.

Definition is_end_of (t : string) (j : nat) (e : Ev) : bool :=
  match e with EEnd _ t' _ _ => String.eqb t t' | _ => false end.

Definition is_gov_of (n : string) (j : nat) (e : Ev) : bool :=
  match e with EGov n' _ => String.eqb n n' | _ => false end.

Section Last.
Variable ix : Ix.
Let pm := ix_plan ix.

(** [LBranchArm]: the last end of the decide before the start must carry an arm the step sits
    in. *)
Definition okL_branch_arm (i : nat) (e : Ev) : bool :=
  match e with
  | EStart _ n =>
      forallb (fun d =>
        match last_before (is_end_of d) i (sl d (ix_end ix)) with
        | Some (j, e') => match e' with
                          | EEnd _ _ _ (Some a) => mem_pair (d, a) (fieldI ps_arms pm n)
                          | _ => false end
        | None => false
        end)
        (map fst (fieldI ps_arms pm n))
  | _ => true
  end.

(** [LOnFailure], handler half: the window a handler start is in opens at the last end of its
    [on failure] before it, and a guarded failure must lie inside that window. *)
Definition okL_handler (k : nat) (e : Ev) : bool :=
  match e with
  | EStart _ h =>
      forallb (fun t =>
        match last_before (is_end_of t) k (sl t (ix_end ix)) with
        | Some (w, _) => failureBetweenI ix t w k
        | None => false
        end)
        (fieldI ps_handler pm h)
  | _ => true
  end.

Definition okL_on_failure (i : nat) (e : Ev) : bool := okL_handler i e && okI_handled ix i e.

(** [LGoverned]: the last decision recorded for the step before the effect must be an allow,
    with no end of the step since. *)
Definition okL_governed (x : nat) (e : Ev) : bool :=
  match e with
  | EEffect n _ =>
      exb (sl n (ix_start ix)) (fun i e' => match e' with
        | EStart sid n' => String.eqb n n' && Nat.ltb i x && noSidEndI ix sid i x
        | _ => false end) &&
      match last_before (is_gov_of n) x (sl n (ix_gov ix)) with
      | Some (g, e') => match e' with
                        | EGov _ d => String.eqb d "allow" && noEndBetweenI ix n g x
                        | _ => false end
      | None => false
      end
  | _ => true
  end.

End Last.

Definition checkI (l : Law) (ix : Ix) (p : Plan) (r : Rec) : Witness :=
  match l with
  | LPin => check_pin p r
  | LKind => check_kind p
  | LPlanned => witness_of (first_bad r (okI_planned ix))
  | LOneStart => witness_of (first_bad r (okI_one_start ix))
  | LOneEnd => witness_of (first_bad r (okI_one_end ix))
  | LClosed => witness_of (first_bad r (okI_closed ix))
  | LInputBound => witness_of (first_bad r (okI_input_bound ix))
  | LBranchArm => witness_of (first_bad r (okL_branch_arm ix))
  | LDeclaredArm => witness_of (first_bad r (okI_declared_arm ix))
  | LFlowEntered => witness_of (first_bad r (okI_flow_entered ix))
  | LLoopEntered => witness_of (first_bad r (okI_loop_entered ix))
  | LOnFailure => witness_of (first_bad r (okL_on_failure ix))
  | LFailureHalts => witness_of (first_bad r (okI_failure_halts ix))
  | LGoverned => witness_of (first_bad r (okL_governed ix))
  | LAwaitResume => witness_of (first_bad r (okI_await_resume ix))
  | LBranchesRun => witness_of (first_bad r (okI_branches_run ix))
  | LSlipClosed => witness_of (first_bad r (okI_slip_closed ix))
  end.

Fixpoint run_checksI (ls : list Law) (ix : Ix) (p : Plan) (r : Rec) : Verdict :=
  match ls with
  | [] => VOk
  | l :: rest =>
      match checkI l ix p r with
      | None => run_checksI rest ix p r
      | Some (i, n) => VViolation l i n
      end
  end.

(** THE CHECKER THE RUNTIME CALLS: one index, then every law in [all_laws] order. *)
Definition valid_run_indexed (p : Plan) (r : Rec) : Verdict :=
  run_checksI all_laws (index p r) p r.

(* ================================================================= *)
(* Each indexed check answers what its record scan answers            *)
(* ================================================================= *)

Section Equal.
Variables (p : Plan) (r : Rec).
Let ix := index p r.

Lemma planned_I : forall i e, okI_planned ix i e = ok_planned p i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_planned, ok_planned, ix. ixrw.
  rewrite lookupI_spec. reflexivity.
Qed.

Lemma one_start_I : forall i e, okI_one_start ix i e = ok_one_start r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_one_start, ok_one_start, ix. ixrw.
  f_equal. exI.
Qed.

Lemma one_end_I : forall i e, okI_one_end ix i e = ok_one_end r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_one_end, ok_one_end, ix. ixrw.
  f_equal; [|f_equal]; exI.
Qed.

Lemma closed_I : forall i e, okI_closed ix i e = ok_closed r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_closed, ok_closed, ix. ixrw.
  f_equal. exI.
Qed.

Lemma inflight_I : forall x i, inflightI ix x i = inflight_at r x i.
Proof.
  intros x i. unfold inflightI, inflight_at, ix. ixrw. symmetry. apply ex_ev_index.
  - keycond.
  - intros j e' _. destruct e'; try reflexivity. f_equal. f_equal. exI.
Qed.

Lemma starts_after_I : forall x i, startsAfterI ix x i = starts_after r x i.
Proof. intros x i. unfold startsAfterI, starts_after, ix. ixrw. exI. Qed.

Lemma input_bound_I : forall i e, okI_input_bound ix i e = ok_input_bound p r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_input_bound, ok_input_bound.
  assert (Hpm : ix_plan ix = plan_index p) by reflexivity.
  rewrite Hpm, fieldI_spec. apply forallb_ext_in. intros x _.
  rewrite inflight_I, starts_after_I, loop_relatedI_spec. reflexivity.
Qed.

Lemma pm_eq : ix_plan ix = plan_index p.
Proof. reflexivity. Qed.

Lemma no_end_between_I : forall t a b, noEndBetweenI ix t a b = no_end_between_b r t a b.
Proof. intros t a b. unfold noEndBetweenI, no_end_between_b, ix. ixrw. f_equal. exI. Qed.

Lemma branch_arm_I : forall i e, okI_branch_arm ix i e = ok_branch_arm p r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_branch_arm, ok_branch_arm, arm_decides, arms_of.
  rewrite pm_eq, fieldI_spec. apply forallb_ext_in. intros d _.
  unfold ix at 1. rewrite ix_end_eq. symmetry. apply ex_ev_index.
  - keycond.
  - intros j e' _. destruct e' as [s0 n0|s0 n0 st0 a0|n0 d0|n0 st0|n0|n0]; try reflexivity.
    destruct a0; try reflexivity. rewrite no_end_between_I. reflexivity.
Qed.

Lemma declared_arm_I : forall i e, okI_declared_arm ix i e = ok_declared_arm p i e.
Proof.
  intros i e. destruct e as [s0 n0|s0 n0 st0 a0|n0 d0|n0 st0|n0|n0]; try reflexivity.
  destruct a0; try reflexivity.
  unfold okI_declared_arm, ok_declared_arm. rewrite pm_eq, lookupI_spec. reflexivity.
Qed.

Lemma flow_entered_I : forall i e, okI_flow_entered ix i e = ok_flow_entered p r i e.
Proof.
  intros i e. destruct e as [s0 n0|s0 n0 st0 a0|n0 d0|n0 st0|n0|n0]; try reflexivity.
  unfold okI_flow_entered, ok_flow_entered.
  rewrite pm_eq, lookupI_spec. destruct (lookup p n0) as [s|]; [|reflexivity].
  unfold ix. ixrw. f_equal. symmetry. apply ex_ev_index.
  - intros j e' _ H. destruct e' as [s1 m|s1 n1 st1 a1|n1 d1|n1 st1|n1|n1]; try discriminate.
    simpl in H.
    destruct (lookup p m) as [s'|] eqn:E; [|rewrite andb_false_r in H; discriminate].
    apply andb_true_iff in H. destruct H as [_ H]. apply opt_eqb_spec in H.
    unfold k_target. rewrite lookupI_spec, E, H. left. reflexivity.
  - intros j e' _. destruct e'; try reflexivity. rewrite lookupI_spec. reflexivity.
Qed.

Lemma loop_entered_I : forall i e, okI_loop_entered ix i e = ok_loop_entered p r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_loop_entered, ok_loop_entered, loops_of.
  rewrite pm_eq, fieldI_spec. apply forallb_ext_in. intros l _. unfold ix. ixrw. exI.
Qed.

Lemma failure_between_I : forall t w k, failureBetweenI ix t w k = failure_between p r t w k.
Proof.
  intros t w k. unfold failureBetweenI, failure_between. rewrite pm_eq. unfold ix. ixrw.
  symmetry. apply ex_ev_index.
  - intros f e Ha H. destruct e; try discriminate. simpl in H.
    apply andb_true_iff in H. destruct H as [H Hm]. apply andb_true_iff in H.
    destruct H as [_ Hf]. unfold k_guard. rewrite Hf, fieldI_spec. apply mem_spec. exact Hm.
  - intros f e _. destruct e; try reflexivity. rewrite fieldI_spec. reflexivity.
Qed.

Lemma handler_I : forall i e, okI_handler ix i e = ok_handler p r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_handler, ok_handler, handler_of.
  rewrite pm_eq, fieldI_spec. apply forallb_ext_in. intros t _.
  unfold ix at 1. rewrite ix_end_eq. symmetry. apply ex_ev_index.
  - keycond.
  - intros w e' _. destruct e'; try reflexivity.
    rewrite no_end_between_I, failure_between_I. reflexivity.
Qed.

Lemma handled_I : forall i e, okI_handled ix i e = ok_handled p r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_handled, ok_handled, catch_of.
  rewrite pm_eq, fieldI_spec. unfold ix at 1. rewrite ix_outcome_eq. f_equal.
  apply forallb_ext_in. intros t _. unfold ix at 1. rewrite ix_handler_eq.
  symmetry. apply ex_ev_index.
  - intros k e' Ha H. destruct e'; try discriminate. simpl in H.
    apply andb_true_iff in H. destruct H as [H _]. apply andb_true_iff in H.
    destruct H as [_ Hm]. unfold k_handler. rewrite fieldI_spec. apply mem_spec. exact Hm.
  - intros k e' _. destruct e'; try reflexivity.
    rewrite fieldI_spec, no_end_between_I. reflexivity.
Qed.

Lemma on_failure_I : forall i e, okI_on_failure ix i e = ok_on_failure p r i e.
Proof.
  intros i e. unfold okI_on_failure, ok_on_failure. rewrite handler_I, handled_I. reflexivity.
Qed.

Lemma failure_halts_I : forall i e, okI_failure_halts ix i e = ok_failure_halts p r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_failure_halts, ok_failure_halts, catch_of.
  rewrite pm_eq, fieldI_spec. unfold ix. ixrw. reflexivity.
Qed.

Lemma no_sid_end_I : forall sid a b, noSidEndI ix sid a b = no_sid_end_b r sid a b.
Proof. intros sid a b. unfold noSidEndI, no_sid_end_b, ix. ixrw. f_equal. exI. Qed.

Lemma no_gov_between_I : forall n a b, noGovBetweenI ix n a b = no_gov_between_b r n a b.
Proof. intros n a b. unfold noGovBetweenI, no_gov_between_b, ix. ixrw. f_equal. exI. Qed.

Lemma governed_I : forall i e, okI_governed ix i e = ok_governed r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_governed, ok_governed. f_equal.
  - unfold ix at 1. rewrite ix_start_eq. symmetry. apply ex_ev_index.
    + keycond.
    + intros j e' _. destruct e'; try reflexivity. rewrite no_sid_end_I. reflexivity.
  - unfold ix at 1. rewrite ix_gov_eq. symmetry. apply ex_ev_index.
    + keycond.
    + intros j e' _. destruct e'; try reflexivity.
      rewrite no_gov_between_I, no_end_between_I. reflexivity.
Qed.

Lemma await_resume_I : forall i e, okI_await_resume ix i e = ok_await_resume r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_await_resume, ok_await_resume.
  unfold ix at 1. rewrite ix_start_eq. symmetry. apply ex_ev_index.
  - keycond.
  - intros j e' _. destruct e'; try reflexivity. rewrite no_sid_end_I.
    f_equal; [f_equal|].
    + unfold ix. ixrw. exI.
    + unfold ix at 1. rewrite ix_gov_eq. symmetry. apply ex_ev_index.
      * keycond.
      * intros g e'' _. destruct e''; try reflexivity. rewrite no_sid_end_I. reflexivity.
Qed.

Lemma branches_run_I : forall i e, okI_branches_run ix i e = ok_branches_run p r i e.
Proof.
  intros i e. destruct e as [s0 n0|s0 n0 st0 a0|n0 d0|n0 st0|n0|n0]; try reflexivity.
  unfold okI_branches_run, ok_branches_run.
  rewrite pm_eq, lookupI_spec. unfold ix at 1. rewrite ix_outcome_eq. f_equal.
  destruct (lookup p n0) as [s|]; [|reflexivity].
  destruct (kind_class (ps_kind s)) as [[]|]; try reflexivity.
  apply forallb_ext_in. intros h _. unfold ix. ixrw. exI.
Qed.

Lemma slip_closed_I : forall i e, okI_slip_closed ix i e = ok_slip_closed r i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okI_slip_closed, ok_slip_closed. f_equal.
  - unfold ix. ixrw. exI.
  - unfold ix. ixrw. exI.
Qed.

(** Two positions of the record at one index are one event. *)
Lemma indexed_unique : forall j e1 e2,
  In (j, e1) (indexed r) -> In (j, e2) (indexed r) -> e1 = e2.
Proof.
  intros j e1 e2 H1 H2. apply indexed_spec in H1. apply indexed_spec in H2. unfold at_ in *.
  rewrite H1 in H2. inversion H2. reflexivity.
Qed.

(** THE LAST-BEFORE LEMMA. Over a bucket [B] holding exactly the selected positions of the
    record, "some selected position before [i], with no selected position between it and [i],
    satisfies [R]" is "the last selected position before [i] satisfies [R]". *)
Lemma last_exb : forall B sel i R,
  (forall pe, In pe B -> In pe (indexed r)) ->
  (forall j e, at_ r j e -> sel j e = true -> In (j, e) B) ->
  exb B (fun j e => sel j e && Nat.ltb j i &&
                    negb (exb B (fun m e' => sel m e' && Nat.ltb j m && Nat.ltb m i)) && R j e)
  = match last_before sel i B with Some (j, e) => R j e | None => false end.
Proof.
  intros B sel i R Hsub Hsup. apply eq_iff_eq_true. split.
  - intros H. unfold exb in H. apply existsb_exists in H. destruct H as [[j e] [Hin Hf]].
    cbn [fst snd] in Hf. apply andb_true_iff in Hf. destruct Hf as [Hf HR].
    apply andb_true_iff in Hf. destruct Hf as [Hf Hno]. apply andb_true_iff in Hf.
    destruct Hf as [Hs Hlt]. apply Nat.ltb_lt in Hlt. apply negb_true_iff in Hno.
    destruct (last_before sel i B) as [[jq eq]|] eqn:EL.
    + apply last_before_some in EL. destruct EL as [Hqin [Hqs [Hqlt Hmax]]]. cbn [fst snd] in *.
      specialize (Hmax (j, e) Hin Hs Hlt). cbn [fst snd] in Hmax.
      destruct (Nat.eq_dec j jq) as [Heq|Hne].
      * subst jq. rewrite (indexed_unique j eq e (Hsub _ Hqin) (Hsub _ Hin)). exact HR.
      * exfalso. assert (Hx : exb B (fun m e' => sel m e' && Nat.ltb j m && Nat.ltb m i) = true).
        { unfold exb. apply existsb_exists. exists (jq, eq). split; [exact Hqin|]. simpl.
          rewrite Hqs. simpl. apply andb_true_iff. split; apply Nat.ltb_lt; lia. }
        unfold exb in Hx. rewrite Hx in Hno. discriminate.
    + exfalso. exact (last_before_none sel i B EL (j, e) Hin Hs Hlt).
  - destruct (last_before sel i B) as [[jq eq]|] eqn:EL; [|discriminate]. intros HR.
    apply last_before_some in EL. destruct EL as [Hqin [Hqs [Hqlt Hmax]]]. cbn [fst snd] in *.
    unfold exb. apply existsb_exists. exists (jq, eq). split; [exact Hqin|]. simpl.
    rewrite Hqs, HR. assert (Hlt : Nat.ltb jq i = true) by (apply Nat.ltb_lt; exact Hqlt).
    rewrite Hlt. simpl.
    destruct (exb B (fun m e' => sel m e' && Nat.ltb jq m && Nat.ltb m i)) eqn:Ein;
      [|unfold exb in Ein; rewrite Ein; reflexivity].
    exfalso. unfold exb in Ein. apply existsb_exists in Ein. destruct Ein as [[m e'] [Hmin Hm]].
    cbn [fst snd] in Hm. apply andb_true_iff in Hm. destruct Hm as [Hm Hmi]. apply andb_true_iff in Hm.
    destruct Hm as [Hms Hjm]. apply Nat.ltb_lt in Hjm. apply Nat.ltb_lt in Hmi.
    specialize (Hmax (m, e') Hmin Hms Hmi). cbn [fst snd] in Hmax. lia.
Qed.

Lemma end_bucket_sub : forall t pe, In pe (sl t (ix_end ix)) -> In pe (indexed r).
Proof. intros t pe H. unfold ix in H. rewrite ix_end_eq in H. exact (sl_bucket_in _ _ _ _ _ H). Qed.

Lemma end_bucket_sup : forall t j e, at_ r j e -> is_end_of t j e = true -> In (j, e) (sl t (ix_end ix)).
Proof.
  intros t j e Hat H. unfold ix. rewrite ix_end_eq. apply in_sl_bucket.
  - apply indexed_spec. exact Hat.
  - destruct e; try discriminate. simpl in H. apply String.eqb_eq in H. subst. simpl. auto.
Qed.

Lemma gov_bucket_sub : forall n pe, In pe (sl n (ix_gov ix)) -> In pe (indexed r).
Proof. intros n pe H. unfold ix in H. rewrite ix_gov_eq in H. exact (sl_bucket_in _ _ _ _ _ H). Qed.

Lemma gov_bucket_sup : forall n j e, at_ r j e -> is_gov_of n j e = true -> In (j, e) (sl n (ix_gov ix)).
Proof.
  intros n j e Hat H. unfold ix. rewrite ix_gov_eq. apply in_sl_bucket.
  - apply indexed_spec. exact Hat.
  - destruct e; try discriminate. simpl in H. apply String.eqb_eq in H. subst. simpl. auto.
Qed.

Lemma no_end_canon : forall t a b,
  noEndBetweenI ix t a b =
  negb (exb (sl t (ix_end ix)) (fun m e' => is_end_of t m e' && Nat.ltb a m && Nat.ltb m b)).
Proof.
  intros t a b. unfold noEndBetweenI. f_equal. unfold exb. apply existsb_ext_in.
  intros [m e'] _. destruct e'; reflexivity.
Qed.

Lemma no_gov_canon : forall n a b,
  noGovBetweenI ix n a b =
  negb (exb (sl n (ix_gov ix)) (fun m e' => is_gov_of n m e' && Nat.ltb a m && Nat.ltb m b)).
Proof.
  intros n a b. unfold noGovBetweenI. f_equal. unfold exb. apply existsb_ext_in.
  intros [m e'] _. destruct e'; reflexivity.
Qed.

Lemma branch_arm_L : forall i e, okL_branch_arm ix i e = okI_branch_arm ix i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okL_branch_arm, okI_branch_arm.
  apply forallb_ext_in. intros d _. symmetry.
  rewrite <- (last_exb (sl d (ix_end ix)) (is_end_of d) i
                (fun j e' => match e' with
                             | EEnd _ _ _ (Some a) => mem_pair (d, a) (fieldI ps_arms (ix_plan ix) name)
                             | _ => false end)
                (end_bucket_sub d) (end_bucket_sup d)).
  apply exb_ext. intros j e' _.
  destruct e' as [s0 n0|s0 n0 st0 a0|n0 d0|n0 st0|n0|n0]; try reflexivity.
  destruct a0 as [a|].
  - rewrite no_end_canon. cbn [is_end_of].
    destruct (String.eqb d n0), (Nat.ltb j i), (mem_pair (d, a) (fieldI ps_arms (ix_plan ix) name)),
             (exb (sl d (ix_end ix)) (fun m e'0 => is_end_of d m e'0 && Nat.ltb j m && Nat.ltb m i));
      reflexivity.
  - rewrite andb_false_r. reflexivity.
Qed.

Lemma handler_L : forall i e, okL_handler ix i e = okI_handler ix i e.
Proof.
  intros i e. destruct e; try reflexivity. unfold okL_handler, okI_handler.
  apply forallb_ext_in. intros t _. symmetry.
  rewrite <- (last_exb (sl t (ix_end ix)) (is_end_of t) i (fun w _ => failureBetweenI ix t w i)
                (end_bucket_sub t) (end_bucket_sup t)).
  apply exb_ext. intros w e' _.
  destruct e' as [s0 n0|s0 n0 st0 a0|n0 d0|n0 st0|n0|n0]; try reflexivity.
  rewrite no_end_canon. reflexivity.
Qed.

Lemma governed_L : forall i e, okL_governed ix i e = okI_governed ix i e.
Proof.
  intros x e. destruct e; try reflexivity. unfold okL_governed, okI_governed. f_equal. symmetry.
  rewrite <- (last_exb (sl name (ix_gov ix)) (is_gov_of name) x
                (fun g e' => match e' with
                             | EGov _ d => String.eqb d "allow" && noEndBetweenI ix name g x
                             | _ => false end)
                (gov_bucket_sub name) (gov_bucket_sup name)).
  apply exb_ext. intros g e' _.
  destruct e' as [s0 n0|s0 n0 st0 a0|n0 d0|n0 st0|n0|n0]; try reflexivity.
  rewrite no_gov_canon. cbn [is_gov_of].
  destruct (String.eqb name n0), (String.eqb d0 "allow"), (Nat.ltb g x),
           (exb (sl name (ix_gov ix)) (fun m e'0 => is_gov_of name m e'0 && Nat.ltb g m && Nat.ltb m x)),
           (noEndBetweenI ix name g x); reflexivity.
Qed.

(** Each law's indexed check answers its record check: the same witness. *)
Theorem checkI_eq : forall l, checkI l ix p r = check l p r.
Proof.
  intros l. destruct l; simpl; try reflexivity; f_equal; apply first_bad_ext; intros i e _.
  - apply planned_I.
  - apply one_start_I.
  - apply one_end_I.
  - apply closed_I.
  - apply input_bound_I.
  - rewrite branch_arm_L. apply branch_arm_I.
  - apply declared_arm_I.
  - apply flow_entered_I.
  - apply loop_entered_I.
  - unfold okL_on_failure. rewrite handler_L. apply on_failure_I.
  - apply failure_halts_I.
  - rewrite governed_L. apply governed_I.
  - apply await_resume_I.
  - apply branches_run_I.
  - apply slip_closed_I.
Qed.

End Equal.

Lemma run_checksI_eq : forall ls p r, run_checksI ls (index p r) p r = run_checks ls p r.
Proof.
  induction ls as [|l rest IH]; intros p r; simpl; [reflexivity|].
  rewrite checkI_eq. destruct (check l p r) as [[i n]|]; [reflexivity | apply IH].
Qed.

(** THE EQUIVALENCE: on every plan and every record, the indexed checker answers exactly what
    [valid_run] answers (the same verdict, and for a violation the same law, position and step
    name). The laws are RunSequencing.v's, untouched. *)
Theorem valid_run_indexed_eq : forall p r, valid_run_indexed p r = valid_run p r.
Proof. intros p r. unfold valid_run_indexed, valid_run. apply run_checksI_eq. Qed.

(* ================================================================= *)
(* What the runtime's checker therefore decides                       *)
(* ================================================================= *)

(** SOUND AND COMPLETE: [valid_run_ok_iff], for the function the runtime calls. *)
Theorem valid_run_indexed_ok_iff : forall p r, valid_run_indexed p r = VOk <-> lawful p r.
Proof. intros p r. rewrite valid_run_indexed_eq. apply valid_run_ok_iff. Qed.

(** A violation it reports names a law the record really breaks. *)
Theorem valid_run_indexed_violation_breaks : forall p r l i n,
  valid_run_indexed p r = VViolation l i n -> ~ law_holds l p r.
Proof.
  intros p r l i n H. rewrite valid_run_indexed_eq in H. exact (valid_run_violation_breaks p r l i n H).
Qed.
