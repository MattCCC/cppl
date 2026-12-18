(* The observation is about a live place. The two overloads must agree
   on its generation and both refuse an empty box. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition box_state v := State [(0, Cell 8 v)] 1.
Definition by_star p := dereference (kernel plain_platform) (stars kernel_tables) (RLoc p).
Definition by_arrow p := arrow (kernel plain_platform) (arrows kernel_tables) (RLoc p).
Definition observed_place := Place 0 (Some 8) [PField F_own; POwn].

Example same_box_place :
  let s := box_state (box (enc_of_term (Var 0))) in
  by_star (at_cell 0) 12 s = Some (Returned s (RLoc observed_place)) /\
  by_arrow (at_cell 0) 12 s = Some (Returned s (RLoc observed_place)) /\
  fetch (memory s) observed_place = Some (enc_of_term (Var 0)).
Proof. vm_compute. repeat split. Qed.

Example empty_observation :
  let s := box_state empty_box in
  by_star (at_cell 0) 12 s = Some (Raised s InvalidBoxFailure) /\
  by_arrow (at_cell 0) 12 s = Some (Raised s InvalidBoxFailure).
Proof. vm_compute. split; reflexivity. Qed.

Example stale_observation :
  let s := box_state (box (enc_of_term (Var 0))) in
  let old := Place 0 (Some 7) [] in
  by_star old 12 s = Some Undefined /\ by_arrow old 12 s = Some Undefined.
Proof. vm_compute. split; reflexivity. Qed.
