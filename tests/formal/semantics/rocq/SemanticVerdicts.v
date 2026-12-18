(* The kernel's `check`, run from its C++ source, on the rows of
   tests/kernel/check_edges.tsv. The model's checker (CheckEdges.v) and the
   compiled kernel (kernel_check_edges_test) state the same verdicts of the
   same rows, so the three are compared rule by rule. *)
From Stdlib Require Import ZArith List.
From CppL Require Import Syntax Certificate Checker NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelEncoding KernelEntry.
Import ListNotations.

Definition source_depth : nat := Z.to_nat 20000.
Definition source_verdict (P : prop) (e : evid certificate) : verdict :=
  match kernel plain_platform entry_point
          [RVal (enc_context [] None); RVal (enc_of_prop P); RVal (enc_evid (native_of_evid e));
           RVal (enc_limits declared_limits)] source_depth (State [] 0) with
  | Some (Returned _ r) => verdict_of r
  | _ => NoVerdict
  end.
