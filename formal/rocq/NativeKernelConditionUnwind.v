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
From CppL Require Import NativeKernelStrippedFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma branch_location : forall branch, exists id f,
  In (id,f) kernel_functions /\ In (comparison_id,branch_args branch) (pred_sites id f) /\
  predicate_scope (scope_of f).
Proof.
  intros branch. pose proof (branch_is_parsed branch) as Site. unfold by_function in Site.
  apply in_flat_map in Site as [[id f] [Owner Hit]].
  exists id,f. split;[exact Owner|]. split;[exact Hit|].
  exact (predicate_names id f _ Owner Hit).
Qed.

Definition branch_implementation E sc j branch (k : environment -> exec rv) :=
  predicate_run E sc (condition_names_at j) comparison_id (branch_args branch)
    (k (condition_names_at j)).

Theorem condition_unwind : forall E sc M j a p c b q d r n,
  below j M -> predicate_scope sc -> lookup (root p) M = Some a ->
  fetch M p = Some (enc_of_term c) -> term_fits c ->
  not_chain (generation a) p c b q d r n ->
  let branch := stripped_branch c b in
  forall k, branch_implementation E sc j branch k ->
    pure (with_condition (final_flag branch) q (condition_payload (generation a) q d) k)
      M j (states (pred c b)) only_allocation.
Proof.
  intros * B Scope Root At Fit Walk branch k Run.
  destruct (not_walk_result _ _ _ _ _ _ _ _ Walk) as (Strip & _ & _ & Roots & _).
  destruct (not_walk_live M a p c b q d r n Root At Fit Walk) as [Get [D _]].
  pose proof (stripped_frame M j q a d r B ltac:(now rewrite Roots) Get D) as Frame.
  assert (Branch : branch = predicate_branch d r) by (unfold branch,stripped_branch;now rewrite Strip).
  cbv zeta in Frame. rewrite <- Branch in Frame.
  apply close_condition.
  exact (predicate_runs E sc (condition_names_at j) _ _ c b
    (proj2 (condition_store M j (final_flag branch) q (condition_payload (generation a) q d) B))
    Scope Frame _ Run).
Qed.

Theorem live_predicate : forall E M j p c b,
  below j M -> fetch M p = Some (enc_of_term c) -> term_fits c ->
  let branch := stripped_branch c b in
  exists id f a q d r n,
    In (id,f) kernel_functions /\ In (comparison_id,branch_args branch) (pred_sites id f) /\
    lookup (root p) M = Some a /\ not_chain (generation a) p c b q d r n /\
    forall k, branch_implementation E (scope_of f) j branch k ->
      pure (with_condition (final_flag branch) q (condition_payload (generation a) q d) k)
        M j (states (pred c b)) only_allocation.
Proof.
  intros * B Get Fit branch. destruct (branch_location branch) as (id & f & Owner & Site & Scope).
  assert (SomeCell : exists a, lookup (root p) M = Some a).
  { unfold fetch in Get. destruct (lookup (root p) M) as [a|] eqn:Root;[now exists a|discriminate]. }
  destruct SomeCell as [a Root].
  destruct (not_walk (generation a) c b p) as (q & d & r & n & Walk).
  exists id,f,a,q,d,r,n. split;[exact Owner|]. split;[exact Site|]. split;[exact Root|].
  split;[exact Walk|]. exact (condition_unwind E (scope_of f) M j a p c b q d r n B Scope Root Get Fit Walk).
Qed.
