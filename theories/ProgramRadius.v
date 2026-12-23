(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * ProgramRadius: the exec primitive's radius dimension (exec-program-radius:1 (a)).

    The exec primitive gains its radius in the EXISTING radius system: the program a directive
    starts is the resource, decided by the SAME proved check every other dimension uses
    ([RuntimeVocab.rv_radius_allowed], [ResourceRadius.capability_allowed_rc]). No definition is
    added to the extracted kernel: this module proves the two facts the runtime's use of that
    check rests on, and pins the decision on program-shaped resources.

    (1) EXACT, NO GLOBS. The covering relation is exact-match-or-slash-prefix ([res_covers]), the
        `to` / `under` semantics. A program grant must be EXACT, so the runtime hands the kernel
        a program name in a SLASH-FREE form (MashinCore.Governance.ProgramRadius.kernel_form/1
        escapes `%` and `/`, an injective encoding), and on slash-free strings the covering
        relation IS equality ([res_covers_slash_free_exact]): `hyprctl` covers `hyprctl` and
        nothing else, and a grant of a directory can never cover the programs inside it.

    (2) THE RADIUS CONJUNCT ALONE. The constraint layer (the machine's own wall and every wall it
        inherits on a call) decides a directive's resource against each wall's radius, after the
        capability itself was decided at the run's trust level. It asks the kernel at [System],
        where the capability conjunct is [true] by [capability_allowed_h]'s first arm, so the
        answer is exactly the effective-radius decision ([rv_radius_allowed_system_is_radius]).

    (3) INTERPRETERS ARE UNBOUNDED UNLESS CONFESSED. A shell, a language runtime or a launcher
        runs anything it is handed, so a literal grant of one bounds nothing. The runtime leaves
        such literals out of the radius it hands the kernel; a radius that names only
        interpreters is the EMPTY radius, which admits nothing ([rv_program_radius_empty_refuses]);
        only the bare `any` confession (no radius, [None]) admits an interpreter
        ([rv_program_radius_none_admits]). Which programs are interpreters is data the runtime
        owns (one authority, MashinCore.Governance.ProgramRadius), not a kernel definition. *)

From MashinGov Require Import TrustSpecParam.
From MashinGov Require Import ResourceRadius.
From MashinGov Require Import Governance.
From MashinGov Require Import RuntimeVocab.
From Coq Require Import String Ascii Bool List.
Import ListNotations.
Open Scope string_scope.

Module ProgramRadius.
  Import RuntimeVocab.RuntimeVocab.

  (** A string with no `/` in it. *)
  Fixpoint slash_free (s : string) : bool :=
    match s with
    | EmptyString => true
    | String c rest => andb (negb (Ascii.eqb c "/"%char)) (slash_free rest)
    end.

  (** Whatever [p ++ "/"] is a prefix of carries a `/`. *)
  Lemma prefix_with_slash_not_slash_free :
    forall p r, String.prefix (String.append p "/") r = true -> slash_free r = false.
  Proof.
    induction p as [| a p IH]; intros r H.
    - destruct r as [| b r]; cbn -[ascii_dec] in H; [ discriminate | ].
      destruct (ascii_dec "/"%char b) as [E | E]; [ | discriminate ].
      subst b. reflexivity.
    - destruct r as [| b r]; cbn -[ascii_dec] in H; [ discriminate | ].
      destruct (ascii_dec a b) as [E | E]; [ | discriminate ].
      subst b. simpl. rewrite (IH r H). apply andb_false_r.
  Qed.

  (** THE EXACTNESS THEOREM: on slash-free strings the kernel's covering relation is equality.
      A program grant covers exactly the program it names. *)
  Theorem res_covers_slash_free_exact :
    forall p r, slash_free r = true -> res_covers p r = true -> p = r.
  Proof.
    intros p r Hr H. unfold res_covers in H.
    apply orb_true_iff in H. destruct H as [H | H].
    - apply String.eqb_eq. exact H.
    - rewrite (prefix_with_slash_not_slash_free p r H) in Hr. discriminate.
  Qed.

  (** And so a slash-free radius admits a slash-free program iff it lists it. *)
  Theorem rv_program_radius_admits_iff_listed :
    forall radius r,
      slash_free r = true -> (rv_radius_allows radius r = true <-> In r radius).
  Proof.
    intros radius r Hr. unfold rv_radius_allows, radius_allows. split.
    - intro H. apply existsb_exists in H. destruct H as [p [Hin Hc]].
      rewrite <- (res_covers_slash_free_exact p r Hr Hc). exact Hin.
    - intro Hin. apply existsb_exists. exists r. split; [ exact Hin | apply res_covers_refl ].
  Qed.

  (** At [System] the capability conjunct is true, so the decision is the radius alone. *)
  Theorem rv_radius_allowed_system_is_radius :
    forall cap declared dr c r,
      rv_radius_allowed System cap declared dr c (Some r) = rv_effective_radius_allows dr c r.
  Proof. intros. reflexivity. Qed.

  (* Pins on program-shaped resources: the computed decision the runtime relies on. *)

  (** A machine granted `shell.program "hyprctl"` runs hyprctl. *)
  Theorem rv_program_radius_admits_named :
    rv_radius_allowed Evaluated "shell" [ "shell" ]
      (Some [ "hyprctl" ]) None (Some "hyprctl") = true.
  Proof. reflexivity. Qed.

  (** ... and nothing else, including a program whose name merely starts with it. *)
  Theorem rv_program_radius_refuses_other :
    rv_radius_allowed Evaluated "shell" [ "shell" ]
      (Some [ "hyprctl" ]) None (Some "rm") = false.
  Proof. reflexivity. Qed.

  Theorem rv_program_radius_refuses_longer_name :
    rv_radius_allowed Evaluated "shell" [ "shell" ]
      (Some [ "hyprctl" ]) None (Some "hyprctl-evil") = false.
  Proof. reflexivity. Qed.

  (** A grant of a directory, in the slash-free form, covers no program inside it. *)
  Theorem rv_program_radius_directory_is_not_a_prefix :
    rv_radius_allowed Evaluated "shell" [ "shell" ]
      (Some [ "%2Fusr%2Fbin" ]) None (Some "%2Fusr%2Fbin%2Frm") = false.
  Proof. reflexivity. Qed.

  (** The radius never stands in for the capability: untrusted code is refused whatever the
      radius says. *)
  Theorem rv_program_radius_trust_still_gates :
    rv_radius_allowed Untrusted "shell" [ "shell" ]
      (Some [ "hyprctl" ]) None (Some "hyprctl") = false.
  Proof. reflexivity. Qed.

  (** A radius that named only interpreters is empty and admits nothing. *)
  Theorem rv_program_radius_empty_refuses :
    forall r, rv_radius_allowed Evaluated "shell" [ "shell" ] (Some []) None (Some r) = false.
  Proof. intros. reflexivity. Qed.

  (** The `any` confession (no radius) admits every program, interpreters included; the tenant
      ceiling still binds. *)
  Theorem rv_program_radius_none_admits :
    rv_radius_allowed Evaluated "shell" [ "shell" ] None None (Some "bash") = true.
  Proof. reflexivity. Qed.

  Theorem rv_program_radius_ceiling_binds :
    rv_radius_allowed Evaluated "shell" [ "shell" ]
      None (Some [ "hyprctl" ]) (Some "bash") = false.
  Proof. reflexivity. Qed.
End ProgramRadius.
