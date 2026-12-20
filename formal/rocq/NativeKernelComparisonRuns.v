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
From CppL Require Import NativeKernelExistentialPartition NativeKernelDynamicParts NativeKernelDynamicSchedule NativeKernelNanPlans NativeKernelNanLocals NativeKernelNanSites NativeKernelNanTests NativeKernelBitSites NativeKernelBitScope NativeKernelIntegerFactoryNames NativeKernelBracedInteger.
From CppL Require Import NativeKernelRowEqualitySites.
From CppL Require Import NativeKernelRowEqualityNames.
From CppL Require Import NativeKernelBracedEquality.
From CppL Require Import Semantics Typing.
From CppL Require Import NativeKernelNegationEquality NativeKernelDivisionEquality.
From CppL Require Import NativeKernelRemainingFive NativeKernelFromTypesSite NativeKernelFromTypesVerified NativeKernelFactoryLists NativeKernelConversionLists NativeKernelFactoryTypeCalls NativeKernelScheduledTruth NativeKernelScheduledExpressions.
From CppL Require Import NativeKernelConversionSupply NativeKernelConversionPlans NativeKernelComparisonSites NativeKernelEqualitySchedules NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition NativeKernelEqualityExits.
From CppL Require Import NativeKernelComparisonPlans.
From CppL Require Import NativeKernelComparisonRows.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive comparison_input env M F : positive -> list expr -> prop -> Prop :=
| MonotoneInput : forall p a w s, monotone_input env M p a F w s ->
    comparison_input env M F nan_id monotone_arguments (monotone_prop F w s)
| TruncationInput : forall p t w s, trunc_input env M p t F w s ->
    comparison_input env M F equation_id round_trip_arguments (round_trip_prop F w s).

Theorem comparison_schedule : forall id f i es,
  In (id,f) kernel_functions -> In (i,es) (comparison_sites id f) ->
  forall E env M n F P, below n M -> comparison_input env M F i es P ->
    planned_prop E (scope_of f) env M n F 17 (ECall (EFunction i) es) P.
Proof.
  intros * Owner Site E env M n F P B Input.
  pose proof (comparison_resolves _ _ _ Owner Site) as Scope.
  clear Site. destruct Input as [p a w s Frame|p t w s Frame].
  - exact (monotone_schedule E _ _ _ _ p a F w s 13 B Scope Frame).
  - exact (round_trip_schedule E _ _ _ _ p t F w s 15 B Scope Frame).
Qed.

Theorem comparison_runs : forall id f i es E env M n F P,
  In (id,f) kernel_functions -> In (i,es) (comparison_sites id f) ->
  below n M -> comparison_input env M F i es P ->
  prop_fits P /\ forall route j, n <= j ->
    pure (row_source E f env i es) M j (eq (RVal (enc_of_prop P))) only_allocation /\
    pure (row_selected E f env i es F route) M j (eq (RVal (enc_of_prop P))) only_allocation.
Proof.
  intros * Owner Site B Input.
  destruct (comparison_schedule id f i es Owner Site E env M n F P B Input) as [Fit Ready].
  split;[exact Fit|]. intros route j Ge.
  exact (planned_runs _ _ _ _ _ _ _ _ _ Ready _ [] (indexed_strategy_ok route) j Ge).
Qed.

Theorem comparison_agreement : forall id f i es E env M n F P,
  In (id,f) kernel_functions -> In (i,es) (comparison_sites id f) ->
  below n M -> comparison_input env M F i es P ->
  forall left right j k u v x y, n <= j -> n <= k ->
    ends (row_selected E f env i es F left) (State M j) (Returned u x) ->
    ends (row_selected E f env i es F right) (State M k) (Returned v y) ->
    x = y /\ x = RVal (enc_of_prop P) /\ memory u = M /\ memory v = M /\ j <= next u /\ k <= next v.
Proof.
  intros * Owner Site B Input left right j k u v x y J K L R.
  destruct (comparison_schedule id f i es Owner Site E env M n F P B Input) as [_ Ready].
  exact (schedules_agree E _ _ _ _ _ _ _ _ (Ready _ [] (indexed_strategy_ok left))
    (Ready _ [] (indexed_strategy_ok right)) j k u v x y J K L R).
Qed.

Inductive conversion_expression sc env M F : expr -> prop -> Prop :=
| MonotoneReturn : forall p a t w s, int_ty_ok w s = true ->
    comparison_scope sc -> monotone_input env M p a F w s ->
    cell_named env "t" t -> fetch M t = Some (enc_ty (TInt w s)) ->
    conversion_expression sc env M F monotone_expression (monotone_statement F w s)
| TruncationReturn : forall p t w s, int_ok w = true -> w <= prec_nat F ->
    comparison_scope sc -> trunc_input env M p t F w s ->
    conversion_expression sc env M F trunc_expression (trunc_statement F w s).

Lemma conversion_expression_plan : forall E sc env M n F e P,
  below n M -> conversion_expression sc env M F e P ->
  planned_prop E sc env M n F 18 e P.
Proof.
  intros * B [p a t w s OK Scope Input Name Get|p t w s W Bound Scope Input].
  - exact (monotone_whole_plan E sc env M n p a t F w s 12 B Scope Input Name Get).
  - exact (trunc_whole_plan E sc env M n p t F w s 15 B Scope Input).
Qed.

Lemma conversion_meaning : forall sc env M F e P,
  conversion_expression sc env M F e P ->
  forall Abs (I : interp Abs) rho, holds Abs I rho P.
Proof.
  intros * [p a t w s OK Scope Input Name Get|p t w s W Bound Scope Input].
  - exact (monotone_statement_holds F w s OK).
  - exact (trunc_statement_holds F w s W Bound).
Qed.

Definition fact_expression sc env M F e P :=
  valid_expression sc env M F e P \/ conversion_expression sc env M F e P.

Theorem fact_schedule : forall E sc env M n F e P,
  below n M -> fact_expression sc env M F e P ->
  forall pick path, strategy_ok pick -> forall j, n <= j ->
    pure (act (fact_arg E sc env e)) M j (built_row P) only_allocation /\
    pure (row_run 18 E sc env F pick path e) M j (built_row P) only_allocation.
Proof.
  intros * B [Earlier|New].
  - exact (scheduled_expression E sc env M n F e P B Earlier).
  - exact (planned_row_valid _ _ _ _ _ _ _ _ _ (conversion_expression_plan E sc env M n F e P B New)
      (conversion_meaning sc env M F e P New)).
Qed.

Theorem fact_returned : forall E sc env M j F e P pick path t r,
  below j M -> fact_expression sc env M F e P -> strategy_ok pick ->
  ends (row_run 18 E sc env F pick path e) (State M j) (Returned t r) ->
  memory t = M /\ j <= next t /\ built_row P r.
Proof.
  intros * B Case OK [d End].
  destruct (proj2 (fact_schedule E sc env M j F e P B Case pick path OK j (le_n j)))
    as [o [[b Run] Post]].
  specialize (Run (b+d) ltac:(lia)). rewrite (End (b+d) ltac:(lia)) in Run.
  injection Run as <-. exact Post.
Qed.
