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
From CppL Require Import NativeKernelLiteralClock NativeKernelBoundReader NativeKernelComparisonReaders.
From CppL Require Import NativeKernelPolarityTiming.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition comparison_copy (p : site) :=
  match snd p with _ :: ECall _ _ :: _ => true | _ => false end.
Definition copied_pred id f := filter comparison_copy (pred_sites id f).
Definition fixed_pred id f := filter (fun p => negb (comparison_copy p)) (pred_sites id f).

Theorem predicate_division : forall id f, Permutation (pred_sites id f)
  (fixed_pred id f ++ copied_pred id f).
Proof.
  intros *; unfold fixed_pred,copied_pred. symmetry.
  eapply Permutation_trans;[apply Permutation_app_comm|].
  symmetry. exact (separate_sites comparison_copy (pred_sites id f)).
Qed.

Theorem predicate_groups : by_function fixed_pred =
  [(comparison_id,pred_direct);(comparison_id,pred_general)] /\
  by_function copied_pred = [(comparison_id,pred_negative)].
Proof. vm_compute. now split. Qed.

Definition fixed_bindings env M (p : site) :=
  match snd p with
  | _ :: EIndex _ _ :: _ => exists a o w s x y, primitive_pair env M a o w s x y
  | _ => exists x b, condition_frame env M x b
  end.

Theorem general_result : forall E sc env M j x b i t v,
  below j M -> predicate_scope sc -> condition_frame env M x b ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    sc env None i pred_general) (State M j) (Returned t v) ->
  let us := fact_args E sc env pred_general in
  forall order run, arranged rv us order run ->
    ends (run (kernel E i)) (if free false us then NativeCxxOrderBridge.begun us (State M j)
      else State M j) (Returned t v).
Proof.
  intros * B Scope Frame [d End] us order run Plan.
  destruct (condition_clocks E sc env M j x b B Scope Frame) as [p [_ Times]].
  destruct (free false us) eqn:Free.
  - destruct (NativeCxxOrderBridge.operands_arranged rv E us (kernel E i) (State M j)
      (proj1 (NativeCxxOrderBridge.free_unspent us) Free)) as (order' & run' & Plan' & Same).
    assert (Start : exists m, j <= m /\ NativeCxxOrderBridge.begun us (State M j) = State M m).
    { unfold NativeCxxOrderBridge.begun. destruct (interfere us); [exists (S j)|exists j]; split; auto. }
    destruct Start as [m [Le Eq]]. rewrite Eq in Same |- *.
    destruct (timed_evaluation _ _ _ _ Plan M j _ Times m (kernel E i) Le) as [d1 One].
    destruct (timed_evaluation _ _ _ _ Plan' M j _ Times m (kernel E i) Le) as [d2 Two].
    exists (d + d1 + d2). intros h H. rewrite One by lia. rewrite <- Two by lia.
    rewrite <- Same. exact (End h ltac:(lia)).
  - refine (timed_reorder rv M j _ _ Times (kernel E i) (Returned t v) _ order run Plan).
    exists d. intros h D.
    pose proof (raw_return _ E us (passive_arguments kernel_names kernel_global kernel_layout E
      kernel_tables (kernel E) sc env pred_general) (kernel E i) h (State M j) t v (End h D)) as Run.
    rewrite Free in Run. exact Run.
Qed.

Theorem fixed_pred_return : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (fixed_pred id f) ->
  forall E env M j t v, below j M -> fixed_bindings env M (i,es) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M j) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      ends (run (kernel E i)) (if free false us then NativeCxxOrderBridge.begun us (State M j)
        else State M j) (Returned t v).
Proof.
  intros * Owner Site E env M j t v B Bind End.
  apply filter_In in Site as [Pred Test].
  pose proof (predicate_names id f _ Owner Pred) as Scope.
  destruct (predicate_form id f i es Owner Pred) as [-> [-> | [-> | ->]]];[|discriminate|].
  - destruct Bind as (a & o & w & s & x & y & Pair).
    exact (replay_exits E f env _ _ (direct_readers E f env M j a o w s x y Scope Pair)
      comparison_id t v End).
  - destruct Bind as (x & b & Frame). intros us order Perm. split;[now apply every_order|].
    exact (general_result E (scope_of f) env M j x b comparison_id t v B Scope Frame End order).
Qed.
