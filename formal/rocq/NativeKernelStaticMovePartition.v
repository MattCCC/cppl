From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelStaticMoveReturns NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionGoals NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Definition cast_body id f := binder_sites id f ++ cast_sites id f.
Definition class_body id f := ordered_groups id f ++ last_checks id f.

Lemma cast_split : forall id f, Permutation (body_sites f)
  (cast_body id f ++ class_body id f ++ after_cast id f).
Proof.
  intros id f. transitivity (through_check id f ++ after_checks id f).
  - exact (split_checks id f).
  - unfold through_check,routed_body,cast_body. rewrite <- !app_assoc. apply Permutation_app_head.
    transitivity (class_body id f ++ cast_sites id f ++ after_cast id f).
    + unfold class_body. rewrite <- app_assoc. apply Permutation_app_head.
      apply Permutation_app_head. exact (split_cast id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem cast_partition : Permutation direct_calls
    (by_function (fun id f => cast_body id f ++ class_body id f) ++ by_function after_cast).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (cast_split id f). Qed.

Theorem cast_totals :
  (length direct_calls,length (by_function cast_body),length (by_function class_body),
    length (by_function after_cast)) = (950,825,94,31).
Proof. vm_compute. reflexivity. Qed.

Definition cast_ready id f p env s :=
  binder_ready_at id f p env s \/ (In p (cast_sites id f) /\ assoc "std::move" env = None).

Lemma cast_member : forall id f p env s, cast_ready id f p env s -> In p (cast_body id f).
Proof.
  intros * [H|[H _]]; apply in_or_app; [left;exact (binder_covered _ _ _ _ _ H)|now right].
Qed.

Theorem cast_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M n t v, below n M -> cast_ready id f (i,es) env (State M n) ->
  ends (eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env (ECall (EFunction i) es)) (State M n) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M n) else State M n) (Returned t v).
Proof.
  intros * Owner E env M n t v B [X|[Site Clear]] Src.
  - exact (binder_result id f i es Owner E env M n t v B X Src).
  - apply filter_In in Site as [_ Test]. unfold cast_site in Test.
    destruct (fields_of_class kernel_names (sc_class (scope_of f))) eqn:Empty; [|discriminate].
    apply Nat.leb_le in Test. intros us order Perm. split;[now apply every_order|].
    intros run Plan. destruct Src as [m Source]. exists m. intros d D.
    exact (cast_depth E (scope_of f) env Empty Clear es Test i d (State M n) t v
      (Source d D) order run Plan).
Qed.

Theorem after_cast_owners : owner_sizes (fun _ => after_cast) =
  [("representability", 1); ("f1", 1); ("f2", 1); ("is1", 1); ("is0", 1);
   ("negation_keeps", 1); ("nan_operand", 1); ("finite_not_nan", 2);
   ("float_row_from", 2); ("float_row", 1); ("floating::Evaluator::round_cell", 1);
   ("is1", 1); ("is0", 1); ("all2", 1); ("all3", 1); ("int_row", 1);
   ("Builder::unbounded", 1); ("Builder::outside", 1); ("Builder::define_conversion", 3);
   ("Builder::bound", 1); ("induction_step", 1); ("existential_premise", 1);
   ("predicate", 3); ("divide", 1); ("remainder", 1)].
Proof. vm_compute. reflexivity. Qed.
