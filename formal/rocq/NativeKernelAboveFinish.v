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
From CppL Require Import NativeKernelOutsideCall.
From CppL Require Import NativeKernelAboveLimit.
From CppL Require Import NativeKernelAboveOrders.
From CppL Require Import Certificate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition above_constraint rows k w s :=
  {| terms := filter (fun r => negb (Z.eqb (snd r) 0)) rows;
     constant := (k + above_max w s)%Z |}.

Definition above_post rows k w s :=
  expects (RClass C_LinearConstraint) enc_constraint
    (fun c => c = above_constraint rows k w s /\ fits_wide (constant c)).

Lemma above_callee : forall E M j p rows k w s,
  below j M -> fetch M p = Some (enc_expression rows k) ->
  machine_width w -> rows_fit rows -> fits_wide k ->
  pure (kernel E finish_id (finish_args p w s)) M j (above_post rows k w s) only_allocation.
Proof.
  intros * B Get W Rows K.
  destruct (NativeKernelLinear.finish_spec E (RLoc p) (RVal (V_wide (above_max w s))) rows k
    (above_max w s) M j B Get eq_refl Rows K (proj2 (above_fits w s W))) as [o [End Post]].
  exists o. split;[exact End|]. destruct o as [t r| | |];try assumption.
  destruct Post as [Heap [Le [(c & Val & -> & Fit)|Bad]]].
  - split;[exact Heap|]. split;[exact Le|]. left. eexists. split;[exact Val|]. now split.
  - split;[exact Heap|]. split;[exact Le|]. now right.
Qed.

Theorem above_finish : forall E sc env M j rows k w s,
  below j M -> above_inputs env M w s (enc_expression rows k) ->
  rows_fit rows -> fits_wide k ->
  pure (recursive_source E sc env finish_id above_args) M j (above_post rows k w s) only_allocation /\
  all_orders (fact_args E sc env above_args) (kernel E finish_id)
    (returns M j (above_post rows k w s)) (returns M j only_allocation) (State M (S j)).
Proof.
  intros * B Inputs Rows K.
  destruct (above_orders E sc env M j w s _ B Inputs) as [p [Get All]].
  destruct (above_callee E M (S j) p rows k w s (below_later j (S j) M B ltac:(lia)) Get
    (proj1 (proj1 Inputs)) Rows K) as [o [End Post]].
  assert (Weak : match o with Returned t a => returns M j (above_post rows k w s) t a
    | Raised t e => returns M j only_allocation t e | Undefined | Terminated => False end).
  { destruct o as [t a|t e| |];try contradiction;destruct Post as (H & L & P);
      (split;[exact H|split;[lia|exact P]]). }
  split.
  - exists o. split;[exact (proj2 (proj1 (All o)) End)|exact Weak].
  - intros order Perm. split;[now apply every_order|].
    intros run Plan. exists o. split;[exact (proj2 (proj2 (All o) order run Plan) End)|exact Weak].
Qed.
