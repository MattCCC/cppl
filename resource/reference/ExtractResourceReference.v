(* Extract the reference resource checker from the audited model (TRUST.md
   TCB-RES-005). The arithmetic the kernel's replay bounds is linked as the
   extracted evidence checker links it (tools/formal/ExtractReplay.v). *)
From Corelib Require Import Extraction.
(* Characters stay a list, as in the model. *)
From Stdlib Require Import ExtrOcamlBasic ExtrOcamlString
  ExtrOcamlNatBigInt ExtrOcamlZBigInt ZArith.
From CppL Require Import Semantics ResourceReference.
Extraction Language OCaml.
Extraction "replay_arithmetic.ml" Z.modulo Semantics.tin_rangeb.
Extract Constant Z.modulo => "Replay_limits.modulo".
Extract Constant Semantics.tin_rangeb => "Replay_limits.in_range".
Extraction "cppl_resource_reference.ml" wire_record wire_list wire_some wire_none wire_bool
  wire_bytes wire_integer wire_natural reference_check reference_disagrees.
