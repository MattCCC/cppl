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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Select a row language from the verified site partition. The two
   forms have different frame requirements and different operators. *)
Definition nested_rows id f := row_and_typed id f ++ integer_sites id f.

Definition nested_ready id f entry env M :=
  (In entry (row_and_typed id f) /\ operator_clear env /\
    exists p F, fmt_read env M p F /\ type_if_used f entry env M F) \/
  (In entry (integer_sites id f) /\ primitive_clear env /\
    exists p q w s, int_type_frame env M p w s /\
       (needs_local f entry = true -> zero_at env M q w s)).

Lemma disjoint_builders : forall id f entry, In entry (row_and_typed id f) ->
  ~ In entry (integer_sites id f).
Proof.
  intros * Float Int. apply filter_In in Int as [Left _].
  unfold after_typed in Left. apply filter_In in Left as [First T].
  unfold after_rows in First. apply filter_In in First as [_ R].
  apply in_app_iff in Float as [Base|Extra]; apply filter_In in Base || apply filter_In in Extra;
    apply negb_true_iff in T; apply negb_true_iff in R; intuition congruence.
Qed.

Theorem nested_counts :
  (length (by_function extended_body),length (by_function nested_rows),
   length (by_function after_integer)) = (818,73,80).
Proof. vm_compute. reflexivity. Qed.

Theorem nested_partition : Permutation direct_calls
    (by_function (fun id f => extended_body id f ++ nested_rows id f)
     ++ by_function after_integer).
Proof. exact integer_partition. Qed.

Definition nested_outcomes (source : exec rv) (select : (list nat -> positive -> list nat) -> exec rv)
  M n := exists r, forall route j, n <= j ->
    pure source M j (eq r) only_allocation /\ pure (select route) M j (eq r) only_allocation.

Definition selected_body f i es E env (mode : option fmt) :=
  match mode with
  | Some F => selected_row f i es E env F
  | None => int_run E f env i es end.

Theorem nested_row_results : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> nested_ready id f (i,es) env M ->
  exists mode, nested_outcomes (row_source E f env i es) (selected_body f i es E env mode) M n.
Proof.
  intros * Owner Fresh [[Site [Clear [p [F [Read TypeAt]]]]]|[Site [Clear [p [q [w [s [R Z]]]]]]]].
  - exists (Some F). exact (both_row_classes id f i es E env M n p F Owner Site Fresh Read Clear TypeAt).
  - exists None. destruct (int_schedules id f i es E env M n p q w s Site Fresh R Clear Z)
      as [a [_ Good]]. now exists (int_result w s p q a).
Qed.

Theorem nested_row_exits : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> nested_ready id f (i,es) env M ->
  exists mode r, forall route j, n <= j ->
    exists x y, ends (row_source E f env i es) (State M j) x /\
      ends (selected_body f i es E env mode route) (State M j) y /\
      factory_exit M j r x /\ factory_exit M j r y.
Proof.
  intros * Owner B Ready.
  destruct (nested_row_results _ _ _ _ E _ _ _ Owner B Ready) as [mode [r Good]].
  exists mode,r. intros route j Size. destruct (Good route j Size) as [A D].
  destruct (pure_exit _ _ _ _ A) as [x [Left First]].
  destruct (pure_exit _ _ _ _ D) as [y [Right Second]]. now exists x,y.
Qed.
