(* Extract the independent refinement entry points from the audited model. *)
From Corelib Require Import Extraction.
(* Characters stay a list, as in the model: a native string rebuilt one
   character at a time is quadratic in the preprocessed source it carries. *)
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlString
  ExtrOcamlNatBigInt ExtrOcamlZBigInt ZArith.
From CppL Require Import CompilationValidationEntry Semantics ErasureUnit ErasureSource ErasedExecution.
Import CompilationValidationEntry.CompilationValidationEntry.
Extraction Language OCaml.
Extraction "replay_arithmetic.ml" Z.modulo Semantics.tin_rangeb.
Extract Constant Z.modulo => "Replay_limits.modulo".
Extract Constant Semantics.tin_rangeb => "Replay_limits.in_range".
Extraction "cppl_refinement.ml" wire_record wire_list wire_some wire_none wire_bool
  wire_bytes wire_integer wire_natural wire_view observe certify goals ErasureUnit.check_unit
  ErasureSource.check_program ErasedExecution.certify_erasure.
