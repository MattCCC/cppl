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
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
From CppL Require Import NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelOutsideCall NativeKernelLimitsPartition NativeKernelBracedInteger NativeKernelIntegerFactoryNames NativeKernelIntegerFactoryLiterals NativeKernelBoxedField NativeKernelPremiseHeap NativeKernelTypes NativeKernelValues NativeKernelTrees NativeKernelFactSteps NativeKernelFactorySupply NativeKernelFactoryLeaves NativeKernelFactoryTypeCalls NativeKernelRecursiveExits.
From CppL Require Import NativeKernelPredicateSites.
From CppL Require Import NativeKernelPredicateNames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition pair_expr a (second : bool) :=
  EIndex a (if second then EInt 1 SufNone else EInt 0 SufNone).

Lemma pair_place : forall E sc env M e p t x y,
  named_argument E sc env M e (RLoc p) -> fetch M p = Some (VVec t [x;y]) ->
  forall second : bool, exists q, fetch M q = Some (if second then y else x) /\
    root q = root p /\ named_argument E sc env M (pair_expr e second) (RLoc q).
Proof.
  intros * [_ Eval] Get second.
  assert (Pick : step_get (PIdx (if second then 1 else 0)) (VVec t [x;y]) =
    Some (if second then y else x)) by (destruct second;reflexivity).
  destruct (part_place M p _ _ _ Get Pick) as [q [At [Root Part]]].
  exists q. split;[exact At|]. split;[exact Root|]. split;[reflexivity|].
  intros d n. unfold pair_expr,fact_arg,argument_role in *;cbn [operand_of act] in *.
  rewrite eval_index. unfold chain at 1. rewrite Eval.
  destruct second.
  1: change (index_any kernel_layout E (kernel E) (functors kernel_tables)
    (RLoc p) (RVal (VInt (KI 32) 1%Z)) d (State M n) =
    Some (Returned (State M n) (RLoc q))).
  2: change (index_any kernel_layout E (kernel E) (functors kernel_tables)
    (RLoc p) (RVal (VInt (KI 32) 0%Z)) d (State M n) =
    Some (Returned (State M n) (RLoc q))).
  all: cbv beta iota zeta delta [index_any chain read load memory NativeCxxMachine.ret];
    rewrite Get; cbv beta iota zeta.
  1: change (subscript (RLoc p) (VInt (KI 32) 1%Z) d (State M n) =
    Some (Returned (State M n) (RLoc q))).
  2: change (subscript (RLoc p) (VInt (KI 32) 0%Z) d (State M n) =
    Some (Returned (State M n) (RLoc q))).
  all: unfold subscript.
  1: replace (NativeCxxMachine.index_value (VInt (KI 32) 1%Z)) with (Some 1) by reflexivity.
  2: replace (NativeCxxMachine.index_value (VInt (KI 32) 0%Z)) with (Some 0) by reflexivity.
  all: cbv beta iota zeta delta [chain load memory NativeCxxMachine.ret of_option];
    rewrite Get; cbv beta iota zeta;
    cbn [List.length Nat.ltb Nat.leb] in *;rewrite (Part d n);reflexivity.
Qed.
