(* Account for each of the four pairs and triples in check_under
   outside recursive checking. A named argument can be dropped when
   it denotes a lambda. Even then the nontrivial arguments remain. *)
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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope NativeKernelStandaloneSites
  NativeCxxOperandSelection NativeKernelBranchOrder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Lemma checker_groups : forall id i es,
  In (id, (i, es)) further_sites ->
  id = check_function "check_under" 0 /\
  forall E sc env, let us := fact_args E sc env es in
    interfere us = true /\ all_spent us = [] /\
    forall pick k, branch_group (Some pick) E false us k = selected pick us k.
Proof.
  intros id i es Site.
  let calls := eval vm_compute in further_sites in change (In (id, (i, es)) calls) in Site.
  cbn [In] in Site.
  repeat (destruct Site as [Site|Site]; [injection Site as <- <- <-|]); try contradiction.
  all: split; [reflexivity|]; intros E sc env us; unfold us, fact_args, call_roles;
    cbn [roles_in drops_self].
  all: try destruct (assoc "PrimOp::Select" env) as [[]|].
  all: repeat split; intros; reflexivity.
Qed.
