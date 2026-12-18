(* Count every direct traversal with two or more written arguments,
   including calls that the general read-only proof already handles. *)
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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelGuardOrder NativeKernelOrderScope NativeKernelWalkOrder NativeKernelPropositions NativeKernelTableSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition traversal_calls i :=
  filter (fun p => match walk_for never (fst p) with Some _ => true | None => false end)
    (flat_map (fun fn => if Pos.eqb (fst fn) i then body_sites (snd fn) else []) kernel_functions).

Definition direct_traversals := traversal_calls (check_function "check_under" 0).

Example checker_traversals :
  (length direct_traversals,
   length (filter (calling (substitution_function "shift" 1)) direct_traversals),
   length (filter (calling (substitution_function "instantiate" 1)) direct_traversals),
   forallb (fun p => Nat.eqb (length (snd p)) 2) direct_traversals) =
  (8, 1, 7, true).
Proof. vm_compute. reflexivity. Qed.

Definition nested_traversals := flat_map traversal_calls
  [substitution_function "shift" 0; substitution_function "shift" 1;
   substitution_function "instantiate" 0; substitution_function "instantiate" 1].

Example explicit_indices :
  (length nested_traversals, forallb (fun p => Nat.eqb (length (snd p)) 3) nested_traversals) =
  (31, true).
Proof. vm_compute. reflexivity. Qed.

Definition premise_constructors :=
  [goal_function "induction_base" 0; goal_function "induction_step" 0;
   goal_function "existential_premise" 0].

Definition premise_orders_count :=
  map (fun i => length (in_builder i)) premise_constructors.

Example traversal_inventory :
  (map (fun i => length (traversal_calls i)) premise_constructors,
   length (filter (fun p => match walk_for never (fst p) with Some _ => true | None => false end)
      direct_calls)) = ([1;2;1], 43).
Proof. vm_compute. reflexivity. Qed.

Example premise_groups : premise_orders_count = [0; 2; 1].
Proof. vm_compute. reflexivity. Qed.
