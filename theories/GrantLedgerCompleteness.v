(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * GrantLedgerCompleteness: The Oracle Meets the Grant Chain (G12)

    The compositional theorem connecting the two inventions of
    U.S. provisional 64/134,605 (P21, filed 2026-08-15):

    - Sections 1-8 (informal claims 1-15): recording COMPLETENESS of
      a tamper-evident record is verified against an expected-record
      set derived INDEPENDENTLY of the record's writer — from the
      execution itself — so a suppressed entry is detected and named
      even while the record's own integrity chain still verifies.
    - Section 9 (informal claims G1-G12): every authority GRANT of a
      run is recorded in a grant-only tamper-evident chain
      (AuthorityNonAmplification.v).

    Claim G12 composes them: completeness of the GRANT record,
    verified against the run's authority events. This module is that
    claim's machine-checked reduction to practice:

    - [grant_oracle_green]: an honest writer's grant ledger is
      exactly the run's grants — the oracle passes.
    - [suppressed_grant_chain_verifies]: a writer that SWALLOWS one
      grant write leaves a ledger whose hash chain STILL VERIFIES —
      integrity verification cannot see the omission (the §2 blind
      spot of P21, at the grant-chain level).
    - [suppressed_grant_detected]: the execution-derived expectation
      differs from the record — the oracle goes red. Detection is by
      COUNT (one fewer grant recorded than the run performed), which
      is robust to duplicate grants.
    - [suppressed_grant_named]: the oracle NAMES the omission — the
      recorded sequence and the expected sequence decompose around
      exactly the suppressed grant, at its exact position.
    - [grant_oracle_g12]: the bundle, quantified over every run
      shape and every suppression point.

    The contrast leg (post-hoc tampering with a PERSISTED entry) is
    already covered: AuthorityNonAmplification.v's
    [grant_tamper_detected] catches a forged granted set by hash
    mismatch. Together: intact-but-incomplete is caught here by the
    independent expectation; complete-but-tampered is caught there
    by the chain. Only a verifier whose expectation is not the
    record can catch the first.

    Same abstract hash/encoding parameters (and the same Section
    style, so the kernel stays axiom-free) as
    AuthorityNonAmplification.v.

    Dependencies: Prelude, AuthorityNonAmplification *)

From MashinGov Require Import Prelude.
From MashinGov Require Import Directives.
From MashinGov Require Import Governance.
From MashinGov Require Import TrustSpec.
From MashinGov Require Import EffectAlgebra.
From MashinGov Require Import Safety.
From MashinGov Require Import CapabilityComposition.
From MashinGov Require Import DelegationNonEscalation.
From MashinGov Require Import AuthorityNonAmplification.

From Coq Require Import List Bool Arith Lia.
Import ListNotations.

(* ================================================================= *)
(* Auxiliary: grants_of distributes over append                       *)
(* ================================================================= *)

Lemma grants_of_app :
  forall es1 es2,
    grants_of (es1 ++ es2) = grants_of es1 ++ grants_of es2.
Proof.
  induction es1 as [| e es1 IH]; intros es2.
  - reflexivity.
  - destruct e; cbn; rewrite IH; reflexivity.
Qed.

Section GrantOracle.

  (* Same abstract chain parameters as
     AuthorityNonAmplification.GrantReceipts. *)
  Variable Hash : Type.
  Variable genesis_hash : Hash.
  Variable EventData : Type.
  Variable compute_hash : EventData -> Hash -> Hash.
  Variable encode_grant : CapSet -> EventData.

  (* Shorthands for the Section-closed definitions of
     AuthorityNonAmplification, instantiated at these parameters. *)
  Local Notation GEntry :=
    (GrantEntry Hash EventData).
  Local Notation gledger :=
    (grant_ledger Hash genesis_hash EventData compute_hash encode_grant).
  Local Notation glinked :=
    (grant_linked Hash EventData compute_hash encode_grant).

  (* =============================================================== *)
  (* The oracle                                                       *)
  (* =============================================================== *)

  (** The EXPECTATION: the grants the run's authority events show it
      performed — derived from the execution, not from the record or
      its writer. The RECORD-UNDER-TEST: whatever list of entries
      was persisted. The oracle differences them. *)

  Definition recorded_grants (led : list GEntry) : list CapSet :=
    map (ge_grant Hash EventData) led.

  Definition grant_record_complete
    (es : list AuthEvent) (led : list GEntry) : Prop :=
    recorded_grants led = grants_of es.

  (* =============================================================== *)
  (* GREEN: the honest writer passes                                  *)
  (* =============================================================== *)

  Theorem grant_oracle_green :
    forall es, grant_record_complete es (gledger es).
  Proof.
    intros es. unfold grant_record_complete, recorded_grants.
    apply grant_ledger_records_grants.
  Qed.

  (* =============================================================== *)
  (* The suppression model                                            *)
  (* =============================================================== *)

  (** The faithful shape of a swallowed write: the run performed the
      grant (it is in the authority events, between [pre] and
      [post]), but the writer never emitted its entry — the ledger
      it leaves is the honest ledger of the OTHER events, hash-links
      closing straight over the gap. *)

  Definition suppressed_ledger (pre post : list AuthEvent)
    : list GEntry :=
    gledger (pre ++ post).

  (** 1. The chain over what WAS recorded still verifies. An
      integrity verifier holding only the record reports VALID. *)
  Theorem suppressed_grant_chain_verifies :
    forall pre post,
      glinked genesis_hash (suppressed_ledger pre post).
  Proof.
    intros pre post. apply grant_ledger_valid.
  Qed.

  (** 2. The oracle goes red: the execution-derived expectation has
      one MORE grant than the record. Count-based detection — robust
      even when the suppressed grant duplicates a recorded one. *)
  Theorem suppressed_grant_detected :
    forall pre (g : CapSet) post,
      ~ grant_record_complete (pre ++ AEGrant g :: post)
                              (suppressed_ledger pre post).
  Proof.
    intros pre g post Hcomplete.
    unfold grant_record_complete, recorded_grants,
           suppressed_ledger in Hcomplete.
    rewrite grant_ledger_records_grants in Hcomplete.
    apply (f_equal (@length CapSet)) in Hcomplete.
    rewrite grants_of_app in Hcomplete.
    change (grants_of (AEGrant g :: post))
      with (g :: grants_of post) in Hcomplete.
    rewrite grants_of_app in Hcomplete.
    rewrite app_length in Hcomplete. rewrite app_length in Hcomplete.
    cbn in Hcomplete. lia.
  Qed.

  (** 3. The oracle NAMES the omission: the recorded and expected
      sequences decompose around exactly the suppressed grant [g],
      at exactly position [length (grants_of pre)]. Holding both
      sequences, the differencing verifier exhibits WHAT is missing
      and WHERE. *)
  Theorem suppressed_grant_named :
    forall pre (g : CapSet) post,
      recorded_grants (suppressed_ledger pre post)
        = grants_of pre ++ grants_of post
      /\ grants_of (pre ++ AEGrant g :: post)
        = grants_of pre ++ g :: grants_of post
      /\ nth_error (grants_of (pre ++ AEGrant g :: post))
                   (length (grants_of pre))
        = Some g.
  Proof.
    intros pre g post.
    assert (Hexp : grants_of (pre ++ AEGrant g :: post)
                   = grants_of pre ++ g :: grants_of post).
    { rewrite grants_of_app. reflexivity. }
    repeat split.
    - unfold recorded_grants, suppressed_ledger.
      rewrite grant_ledger_records_grants.
      apply grants_of_app.
    - exact Hexp.
    - rewrite Hexp.
      rewrite nth_error_app2 by lia.
      rewrite Nat.sub_diag. reflexivity.
  Qed.

  (* =============================================================== *)
  (* The G12 bundle                                                   *)
  (* =============================================================== *)

  (** ** Claim G12, mechanized

      For every run shape and every suppression point:
      the honest grant record is complete; a suppressed grant leaves
      a record whose hash chain still verifies, which the
      execution-derived oracle nonetheless detects and names.
      Recording completeness of the grant record is verifiable
      against an expectation independent of the record's writer —
      the two inventions of 64/134,605, composed. *)

  Theorem grant_oracle_g12 :
    forall pre (g : CapSet) post,
      grant_record_complete (pre ++ AEGrant g :: post)
                            (gledger (pre ++ AEGrant g :: post))
      /\ glinked genesis_hash (suppressed_ledger pre post)
      /\ ~ grant_record_complete (pre ++ AEGrant g :: post)
                                 (suppressed_ledger pre post)
      /\ nth_error (grants_of (pre ++ AEGrant g :: post))
                   (length (grants_of pre))
         = Some g.
  Proof.
    intros pre g post.
    repeat split.
    - apply grant_oracle_green.
    - apply suppressed_grant_chain_verifies.
    - apply suppressed_grant_detected.
    - apply (proj2 (proj2 (suppressed_grant_named pre g post))).
  Qed.

End GrantOracle.

(* ================================================================= *)
(* Summary                                                             *)
(* ================================================================= *)

(** ** Summary

    | Result                            | What It Says                                        |
    |-----------------------------------|-----------------------------------------------------|
    | grants_of_app                     | Run grants distribute over run concatenation        |
    | grant_record_complete             | The oracle: record = execution-derived expectation  |
    | grant_oracle_green                | Honest writer: the oracle passes                    |
    | suppressed_grant_chain_verifies   | Swallowed grant: the chain STILL verifies           |
    | suppressed_grant_detected         | ...and the oracle goes red (count-robust)           |
    | suppressed_grant_named            | ...and names WHAT is missing and WHERE              |
    | grant_oracle_g12                  | THE G12 BUNDLE: the two P21 inventions composed     |

    Intact-but-incomplete is caught by the independent expectation
    (here); complete-but-tampered is caught by the chain
    (grant_tamper_detected). A record-reading verifier can catch
    only the second. *)
