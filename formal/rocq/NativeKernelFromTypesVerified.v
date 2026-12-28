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
From CppL Require Import NativeKernelEqualityPartition NativeKernelRemainingChecks NativeKernelIntegerMethod NativeKernelFacts NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelFinalTrial NativeKernelFinalDepth.
From CppL Require Import NativeKernelRowEqualitySites NativeKernelFromTypesSite.
From CppL Require Import NativeKernelFromTypesSpan.
From CppL Require Import NativeTypeAdmission.
From CppL Require Import NativeKernelFromTypesInputs.
From CppL Require Import NativeKernelFromTypesOrders NativeKernelScheduledTruth.
From CppL Require Import NativeKernelExistentialPartition.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition convert_verified k F w s r :=
  let row := FloatFacts.float_row k [TFloat F;TInt w s] in
  r = RVal (enc_optional_prop row) /\
  forall P, row = Some P -> valid_row P.

Lemma conversion_row_valid : forall k F w s r, convert_post k F w s r ->
  convert_verified k F w s r.
Proof.
  intros * [Val Fit]. split;[exact Val|]. intros P Row. split.
  - rewrite Row in Fit. exact Fit.
  - intros Abs I rho. exact (FloatFacts.float_row_sound Abs I k _ P rho Row).
Qed.

Lemma convert_verified_run : forall k F w s m M j,
  pure m M j (convert_post k F w s) only_allocation ->
  pure m M j (convert_verified k F w s) only_allocation.
Proof.
  intros * Run. eapply wp_mono;[exact Run| |].
  - intros t x [Heap [Le Post]]. exact (conj Heap (conj Le (conversion_row_valid _ _ _ _ _ Post))).
  - intros t e X. exact X.
Qed.

Theorem conversion_verified : forall E sc env M j r z p t k F w s,
  below j M -> convert_input env M r z p t k F w s ->
  pure (recursive_source E sc env convert_row_id convert_args) M j
    (convert_verified k F w s) only_allocation /\
  forall order run, arranged rv (fact_args E sc env convert_args) order run ->
    pure (run (kernel E convert_row_id)) M j (convert_verified k F w s) only_allocation.
Proof.
  intros * B Input.
  destruct (convert_orders E sc env M j r z p t k F w s B Input) as [Source Orders].
  split;[now apply convert_verified_run|].
  intros order run Plan. apply convert_verified_run.
  exact (proj2 (Orders order (arrangement_permutation _ _ _ _ Plan)) run Plan).
Qed.

Definition convert_bindings env M := exists r z p t k F w s, convert_input env M r z p t k F w s.

Definition format_body id f := witness_body id f ++ convert_sites id f.

Lemma format_split : forall id f, Permutation (body_sites f)
  (format_body id f ++ equation_class id f ++ after_types id f).
Proof.
  intros id f. transitivity (witness_body id f ++ equation_class id f ++ after_equations id f).
  - exact (equation_split id f).
  - unfold format_body. rewrite <- app_assoc. apply Permutation_app_head.
    transitivity (equation_class id f ++ convert_sites id f ++ after_types id f).
    + apply Permutation_app_head. exact (convert_divide id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem format_partition : Permutation direct_calls
    (by_function (fun id f => format_body id f ++ equation_class id f) ++ by_function after_types).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (format_split id f). Qed.

Theorem format_totals :
  (length direct_calls,length (by_function format_body),length (by_function equation_class),
    length (by_function after_types)) = (956,854,100,2).
Proof. vm_compute. reflexivity. Qed.

Definition format_ready id f p env st :=
  witness_ready id f p env st \/ (In p (convert_sites id f) /\ convert_bindings env (memory st)).

Lemma format_member : forall id f p env st, format_ready id f p env st -> In p (format_body id f).
Proof.
  intros * [R|[R _]];apply in_or_app;[left;exact (witness_member _ _ _ _ _ R)|now right].
Qed.

Theorem format_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M j t v, below j M -> format_ready id f (i,es) env (State M j) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M j) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M j) else State M j) (Returned t v).
Proof.
  intros * Owner E env M j t v B [X|[Site Bind]] Src.
  - exact (witness_result id f i es Owner E env M j t v B X Src).
  - destruct (convert_shape id f i es Owner Site) as [-> ->].
    destruct Bind as (r & z & p & a & k & F & w & sign & Input).
    pose proof (convert_depth E (scope_of f) env M j r z p a k F w sign B Input) as Same.
    intros us order Perm. split;[now apply every_order|].
    intros run Plan. exact (proj1 (same_depth_exits _ _ _ _ Same order run Plan (kernel E convert_row_id)
      (Returned t v)) Src).
Qed.
