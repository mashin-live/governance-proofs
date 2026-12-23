(* Copyright (c) 2026 Alan Lawrence McCann, Mashin, Inc.
   Licensed under MIT. See LICENSE file.

   The governance architecture formalized in this development is the
   subject of pending U.S. patent applications by Mashin, Inc. The
   MIT license applies to these proof sources; it does not grant
   rights under any patents. *)

(** * ExtractPredictorV2: OCaml extraction of the conformance predictor

    Extracts [PredictorV2.predict] (and the projection
    [action_classes2] it is proved to compute) to OCaml. The
    extracted code is the REFERENCE predictor for the
    model-conformance oracle's differential gate: the runtime-side
    Elixir predictor must agree with this generated artifact on every
    vector, closing the last hand-written seam between
    [run_flow_gov_classes2] and the shipped gate.

    Output: extracted_v2/ (relative to the proof root, where make
    runs coqc). The directory carries its own dune project with a
    tiny vector-runner main (predictor_cli.ml, hand-written I/O
    shell; the DECISION content is only the extracted functions).

    The vector runner and the dune project live in the product
    repository; a build of this module alone writes only the
    extracted .ml/.mli files. *)

From MashinGov.lambda_intent_v2 Require Import PredictorV2.

Require Coq.extraction.Extraction.
Require Coq.extraction.ExtrOcamlBasic.
Require Coq.extraction.ExtrOcamlString.
Require Coq.extraction.ExtrOcamlNatInt.

Set Extraction AccessOpaque.

(* Both `make` (CoqMakefile) and the documented manual invocation run
   coqc from the proof root (coq/governance-proofs), so this lands at
   coq/governance-proofs/extracted_v2. *)
Set Extraction Output Directory "extracted_v2".

Extract Inductive bool => "bool" ["true" "false"].
Extract Inductive option => "option" ["Some" "None"].
Extract Inductive list => "list" ["[]" "(::)"].
Extract Inductive prod => "( * )" ["(,)"].
Extract Inductive unit => "unit" ["()"].
Extract Inductive sumbool => "bool" ["true" "false"].

Separate Extraction
  PredictorV2.step_class2
  PredictorV2.predict
  MTCoreCorrespondenceV2.action_classes2.
