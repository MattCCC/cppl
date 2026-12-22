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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma floor_agreement : forall E sc env M j x y w s t u d b,
  below j M -> x <> "std::is_same_v" -> y <> "std::is_same_v" ->
  limit_at env M x w s -> limit_at env M y t u -> limit_at env M "target" d b ->
  forall o, ends (recursive_source E sc env floor_id (floor_args x y)) (State M j) o ->
  forall p, floor_plan E sc env x y p -> ends p (State M j) o.
Proof.
  intros * B X Y H L T o Src p Run.
  destruct (floor_exact E sc env M j x y w s t u d b B X Y H L T) as [h [_ All]].
  rewrite (same_end _ _ _ _ _ Src (All _ (original_floor E sc env x y))). exact (All p Run).
Qed.

Theorem floor_site_returns : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (floor_sites id f) ->
  forall E env M j w s t u o, below j M -> conversion_types env M w s t u ->
  ends (recursive_source E (scope_of f) env i es) (State M j) o ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i)) (State M (S j)) o.
Proof.
  intros * Owner Site E env M j w s t u o B [From Target] End us order Perm.
  split;[now apply every_order|]. intros run Plan. unfold us in Plan.
  destruct (floor_shape id f i es Owner Site) as [-> [-> | ->]].
  - exact (floor_agreement E (scope_of f) env M j "target" "from" t u w s t u B
      ltac:(discriminate) ltac:(discriminate) Target From Target o End _
      (permuted_floor E (scope_of f) env "target" "from" order run Plan)).
  - exact (floor_agreement E (scope_of f) env M j "from" "target" w s t u t u B
      ltac:(discriminate) ltac:(discriminate) From Target Target o End _
      (permuted_floor E (scope_of f) env "from" "target" order run Plan)).
Qed.
