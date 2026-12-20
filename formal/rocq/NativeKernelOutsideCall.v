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
From CppL Require Import Semantics NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelRnePartition NativeKernelRoundingArguments NativeKernelModulusClock NativeKernelLinear NativeKernelLinearWrap NativeKernelConversionBounds NativeKernelConversionWitness NativeKernelValues NativeKernelTypes NativeKernelRecursiveExits.
From CppL Require Import NativeKernelConversionSites NativeKernelTwoEvaluations.
From CppL Require Import NativeKernelLimitClocks.
From CppL Require Import NativeKernelLimitReads NativeKernelSpanArithmetic NativeKernelCleanActions.
From CppL Require Import NativeKernelSpanOrders NativeKernelFloorTotal NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelFloorPlans.
From CppL Require Import NativeKernelLinearState NativeKernelPremiseHeap NativeKernelFloorReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition finish_id : positive := ltac:(function_number "kernel/src/linear.cpp" "Builder::finish" 0).
Definition above_expr := EBin BAdd (limit_call high_id "type") (EInt 1 SufNone).
Definition opposite_expr := EUn UDeref (EId "opposite" []).
Definition above_args := [opposite_expr;above_expr].
Definition outside_calls id f := filter (calling finish_id) (after_floor id f).
Definition after_outside id f := filter (fun p => negb (calling finish_id p)) (after_floor id f).

Lemma split_outside : forall id f, Permutation (after_floor id f)
  (outside_calls id f ++ after_outside id f).
Proof. intros. exact (separate_sites (calling finish_id) (after_floor id f)). Qed.

Theorem outside_calls_exact : by_function outside_calls = [(finish_id,above_args)].
Proof. vm_compute. reflexivity. Qed.

Theorem outside_owners : owner_sizes (fun _ => outside_calls) = [("Builder::outside",1)].
Proof. vm_compute. reflexivity. Qed.

Lemma outside_args_exact : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (outside_calls id f) -> i = finish_id /\ es = above_args.
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function outside_calls)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite outside_calls_exact in Member. destruct Member as [H|[]]. injection H as <- <-. auto.
Qed.

Lemma named_expected : forall E sc env M x p t err v, x <> "std::is_same_v" ->
  cell_named env x p -> fetch M p = Some (VExp t err true v) ->
  exists q, fetch M q = Some v /\
    named_argument E sc env M (EUn UDeref (EId x [])) (RLoc q).
Proof.
  intros * Ne Cell Get.
  destruct (part_place M p PSome _ v Get eq_refl) as [q [At [_ Part]]].
  exists q. split; [exact At|]. destruct (named_cell E sc env M x p Ne Cell) as [_ Eval].
  split; [reflexivity|]. intros d n.
  unfold fact_arg,argument_role in *. cbn [operand_of act] in *. rewrite eval_unary.
  unfold chain at 1. rewrite Eval.
  cbv beta iota zeta delta [dereference read load memory chain pointee NativeCxxMachine.ret].
  rewrite Get. cbv beta iota zeta. rewrite Get. cbv beta iota zeta. now rewrite Part.
Qed.
