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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition classified_sites id f := nested_rows id f ++ mono_sites id f.

Lemma split_remainder : forall id f, Permutation (after_integer id f)
  (mono_sites id f ++ after_mono id f).
Proof. intros. apply separate_sites. Qed.

Theorem by_rows : forall id f, Permutation (body_sites f)
    (extended_body id f ++ classified_sites id f ++ after_mono id f).
Proof.
  intros. eapply Permutation_trans; [apply split_extended|]. apply Permutation_app_head.
  eapply Permutation_trans; [apply split_typed|].
  unfold classified_sites,nested_rows. rewrite <- !app_assoc.
  apply Permutation_app_head.
  transitivity (integer_sites id f ++ after_integer id f).
  - exact (separate_sites (integer_site f) (after_typed id f)).
  - apply Permutation_app_head. exact (split_remainder id f).
Qed.

Theorem classified_partition : Permutation direct_calls
    (by_function (fun id f => extended_body id f ++ classified_sites id f) ++
      by_function after_mono).
Proof.
  apply partition_by_function. intros id f. rewrite <- app_assoc. apply by_rows.
Qed.

Theorem classified_counts :
  (length direct_calls,length (by_function extended_body),
    length (by_function classified_sites),length (by_function after_mono)) = (956,808,82,66).
Proof. vm_compute. reflexivity. Qed.

Inductive site_mode := IntegerMode | FloatMode (F : fmt) | MonotoneMode (F : fmt).

Definition site_route f i es E env mode :=
  match mode with
  | IntegerMode => int_run E f env i es
  | FloatMode F => selected_row f i es E env F
  | MonotoneMode F => mono_selected E (scope_of f) env F es end.

Definition classified_ready id f entry env M :=
  nested_ready id f entry env M \/
  (In entry (mono_sites id f) /\ operator_clear env /\ exists p F, fmt_read env M p F).

Lemma classified_member : forall id f entry env M,
  classified_ready id f entry env M -> In entry (classified_sites id f).
Proof.
  intros * Ready. unfold classified_sites,nested_rows. rewrite !in_app_iff.
  unfold classified_ready,nested_ready in Ready. tauto.
Qed.

Theorem classified_outcomes : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> classified_ready id f (i,es) env M ->
  exists mode, nested_outcomes (row_source E f env i es) (site_route f i es E env mode) M n.
Proof.
  intros * Owner B [Normal | [Site [C [p [F R]]]]].
  - destruct (nested_row_results _ _ _ _ E _ _ _ Owner B Normal) as [[F|] Good].
    + now exists (FloatMode F).
    + now exists IntegerMode.
  - exists (MonotoneMode F). exact (mono_results id f i es E env M n p F Owner Site B R C).
Qed.

Theorem classified_total : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> classified_ready id f (i,es) env M ->
  exists mode r, forall route j, n <= j ->
    exists x y, ends (row_source E f env i es) (State M j) x /\
      ends (site_route f i es E env mode route) (State M j) y /\
      factory_exit M j r x /\ factory_exit M j r y.
Proof.
  intros * Owner B Ready.
  destruct (classified_outcomes _ _ _ _ E _ _ _ Owner B Ready) as [mode [r Good]].
  exists mode,r. intros route j Size. destruct (Good route j Size) as [A D].
  destruct (pure_exit _ _ _ _ A) as [x [Left First]].
  destruct (pure_exit _ _ _ _ D) as [y [Right Second]]. now exists x,y.
Qed.
