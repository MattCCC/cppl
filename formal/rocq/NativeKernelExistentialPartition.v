From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
From CppL Require Import NativeKernelExistentialReads.
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
Definition existential_bindings env M := exists a b T B P, existential_input env M a b T B P.

Definition witness_body id f := quant_body id f ++ existential_sites id f.

Lemma witness_split : forall id f, Permutation (body_sites f)
  (witness_body id f ++ nan_class id f ++ after_existential id f).
Proof.
  intros id f. transitivity (quant_body id f ++ nan_class id f ++ after_quant_moves id f).
  - exact (quant_split id f).
  - unfold witness_body. rewrite <- app_assoc. apply Permutation_app_head.
    transitivity (nan_class id f ++ existential_sites id f ++ after_existential id f).
    + apply Permutation_app_head. exact (existential_divide id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem witness_partition : Permutation direct_calls
    (by_function (fun id f => witness_body id f ++ nan_class id f) ++ by_function after_existential).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (witness_split id f). Qed.

Theorem witness_totals :
  (length direct_calls,length (by_function witness_body),length (by_function nan_class),
    length (by_function after_existential)) = (965,857,103,5).
Proof. vm_compute. reflexivity. Qed.

Definition witness_ready id f p env st :=
  quant_ready id f p env st \/ (In p (existential_sites id f) /\ existential_bindings env (memory st)).

Lemma witness_member : forall id f p env st, witness_ready id f p env st -> In p (witness_body id f).
Proof.
  intros * [R|[R _]];apply in_or_app;[left;exact (quant_member _ _ _ _ _ R)|now right].
Qed.

Theorem witness_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M j t v, below j M -> witness_ready id f (i,es) env (State M j) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M j) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M j) else State M j) (Returned t v).
Proof.
  intros * Owner E env M j t v B [X|[Site Bind]] Src.
  - exact (quant_result id f i es Owner E env M j t v B X Src).
  - destruct (existential_shape id f i es Owner Site) as [-> ->].
    destruct Bind as (a & b & T & body & goal & Input).
    pose proof (existential_depth E (scope_of f) env M j a b T body goal B Input) as Same.
    intros us order Perm. split;[now apply every_order|].
    intros run Plan. exact (proj1 (same_depth_exits _ _ _ _ Same order run Plan (kernel E premise_imp)
      (Returned t v)) Src).
Qed.
