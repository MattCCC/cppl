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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition exact_sites id f := extended_body id f ++ premise_sites id f.

Definition recursive_ready id f entry env s :=
  extended_ready id f entry env s \/
  (In entry (premise_sites id f) /\
    exists k, snd entry = premise_args k /\ check_setup env (memory s) k).

Lemma recursive_order : forall E sc env M n i k t v, below n M -> check_setup env M k ->
  ends (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    sc env (ECall (EFunction i) (premise_args k))) (State M n) (Returned t v) ->
  let us := fact_args E sc env (premise_args k) in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M n) else State M n) (Returned t v).
Proof.
  intros * B H Src. destruct (check_arguments E sc env M k H) as [Keep Stable].
  exact (relative_return E sc env M n i (premise_args k) t v B Keep Stable Src).
Qed.

Theorem recursive_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M n t v, below n M -> recursive_ready id f (i,es) env (State M n) ->
  ends (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env (ECall (EFunction i) es)) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M n) else State M n) (Returned t v).
Proof.
  intros * Owner E env M n t v B [X|[Site [k [Eq Setup]]]] Src.
  - exact (extended_result id f i es Owner E env M n t v B X Src).
  - cbn [snd] in Eq. subst es. exact (recursive_order E (scope_of f) env M n i k t v B Setup Src).
Qed.

Theorem exact_split : forall id f, Permutation (body_sites f)
  (exact_sites id f ++ classified_sites id f ++ after_premises id f).
Proof.
  intros id f. transitivity (extended_body id f ++ classified_sites id f ++ after_mono id f).
  - exact (by_rows id f).
  - unfold exact_sites. rewrite <- app_assoc. apply Permutation_app_head.
    transitivity (classified_sites id f ++ premise_sites id f ++ after_premises id f).
    + apply Permutation_app_head. exact (split_premises id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem exact_partition : Permutation direct_calls
    (by_function (fun id f => exact_sites id f ++ classified_sites id f) ++
      by_function after_premises).
Proof.
  apply partition_by_function. intros id f. rewrite <- app_assoc. exact (exact_split id f).
Qed.

Theorem exact_counts :
  (length direct_calls,length (by_function exact_sites),
    length (by_function classified_sites),length (by_function after_premises)) = (950,805,82,63).
Proof. vm_compute. reflexivity. Qed.

Theorem recursive_count :
  (length (filter (calling recursive_id) direct_calls),
   length (filter (calling recursive_id) (by_function exact_sites))) = (24,24).
Proof. vm_compute. reflexivity. Qed.
