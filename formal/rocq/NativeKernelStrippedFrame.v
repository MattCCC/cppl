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
From CppL Require Import NativeTypeAdmission NativeKernelOutsideCall NativeKernelLimitsPartition NativeKernelBracedInteger NativeKernelIntegerFactoryNames NativeKernelIntegerFactoryLiterals NativeKernelBoxedField NativeKernelPremiseHeap NativeKernelTypes NativeKernelValues NativeKernelTrees NativeKernelFactSteps NativeKernelFactorySupply NativeKernelFactoryLeaves NativeKernelFactoryTypeCalls NativeKernelRecursiveExits.
From CppL Require Import NativeKernelPredicateSites.
From CppL Require Import NativeKernelPredicateNames.
From CppL Require Import NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelPredicateFields NativeKernelPairSlot.
From CppL Require Import NativeKernelComparisonInputs.
From CppL Require Import NativeKernelConditionLiteral NativeKernelPrimitiveVector.
From CppL Require Import NativeKernelNegativeEquality NativeKernelCondition.
From CppL Require Import NativeKernelPredicateDispatch NativeKernelSubscriptOperands.
From CppL Require Import NativeKernelPredicateRuns NativeKernelSizes.
From CppL Require NativeKernelLinear.
From CppL Require Import NativeKernelNegatedPlaces.
From CppL Require Import NativeKernelNegatedChain NativeKernelIndexSiteFrames NativeKernelIndexInterleave NativeKernelIntegerFactoryFrame.
From CppL Require Import NativeCxxParameterCell.
From CppL Require Import NativeKernelPredicateLocals.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition condition_payload g q d :=
  match d with Prim _ _ _ _ => Some (comparison_place g q) | _ => None end.
Definition final_flag branch :=
  match branch with CompareCase _ _ _ _ _ b | TermCase _ b => b end.

Lemma branch_origin : forall d r,
  match predicate_branch d r with
  | CompareCase o w s x y _ => d = Prim o w s [x;y]
  | TermCase t _ => d = t
  end.
Proof.
  intros d r. destruct d as [| | |o w s ts| | | |];try reflexivity.
  destruct o;try reflexivity;destruct ts as [|a [|b [|c rest]]];reflexivity.
Qed.

Lemma stripped_frame : forall M j q c d r,
  below j M -> lookup (root q) M = Some c -> fetch M q = Some (enc_of_term d) -> term_fits d ->
  let branch := predicate_branch d r in
  let st := condition_cells M j (final_flag branch) q (condition_payload (generation c) q d) in
  predicate_frame (condition_names_at j) (memory st) branch.
Proof.
  intros * B Root At Fit branch st.
  pose proof (proj1 (condition_store M j (final_flag branch) q
    (condition_payload (generation c) q d) B)) as Ext.
  destruct (condition_slots M j (final_flag branch) q (condition_payload (generation c) q d) B)
    as (Pos & Name & Ptr & PrimName & PrimPtr).
  pose proof (branch_origin d r) as Origin. fold branch in Origin.
  destruct (condition_clear j) as [Clear Plain].
  unfold st. destruct branch as [o w s x y b|t b];subst d.
  - split;[|split;[exact Pos|destruct b;auto]].
    exists (comparison_place (generation c) q).
    destruct Fit as [W [_ [X [Y _]]]]. split;[|auto]. split.
    + exists (at_cell (S (S j))). now split.
    + exact (fetch_extends _ _ _ _ (comparison_object M q c o w s [x;y] Root At) Ext).
  - split;[|auto]. exists (at_cell (S j)),q. split;[exact Name|].
    split;[exact Ptr|]. exact (fetch_extends _ _ _ _ At Ext).
Qed.
