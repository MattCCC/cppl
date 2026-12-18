(* Count syntax independently of the semantics of the row builders.
   These calls have at least two nonconstant arguments and one action.
   Row safety still needs the proof from the captured body. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelGuardOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition in_builder (i : positive) :=
  flat_map (fun fn => if Pos.eqb (fst fn) i then effect_calls (snd fn) else [])
    kernel_functions.

Definition construction_sites :=
  (in_builder (floats "float_row_at" 0),
   in_builder (floats "float_row_from" 0),
   in_builder (ints "int_row" 0)).

Definition role_test (p : site) :=
  let roles := map role_of (snd p) in
  Nat.leb 2 (length (filter (fun r => match r with Constant => false | _ => true end) roles)) &&
  existsb (fun r => match r with Action => true | _ => false end) roles.

Definition construction_counts :=
  let '(a,b,c) := construction_sites in
  (length a, length b, length c, forallb role_test (a ++ b ++ c)).

Example builder_groups : construction_counts = (84, 3, 15, true).
Proof. vm_compute. reflexivity. Qed.
