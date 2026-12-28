From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Section CastList.
Variable E : platform.
Variable sc : scope.
Variable env : environment.
Hypothesis Empty : fields_of_class kernel_names (sc_class sc) = [].
Hypothesis Clear : assoc "std::move" env = None.

Lemma cast_fixed : forall e, cast_read e = true ->
  ~ invalid_operand (fact_arg E sc env e) -> fixed_result (fact_arg E sc env e).
Proof. intros e H N. destruct (cast_resolved E sc env e Empty Clear H);tauto. Qed.

Lemma cast_static : forall es, cast_actions es = 0 ->
  Forall (fun u => ~invalid_operand u) (fact_args E sc env es) ->
  Forall fixed_result (fact_args E sc env es).
Proof.
  unfold cast_actions,fact_args,call_roles. induction es as [|e es IH]; [constructor|].
  cbn [filter roles_in]. destruct (cast_read e) eqn:Read; cbn [negb length];[|discriminate].
  intros Size. destruct (drops_self env e);[now apply IH|].
  intros H. inversion H;subst. constructor;[now apply cast_fixed|now apply IH].
Qed.

Lemma cast_single : forall es, cast_actions es <= 1 ->
  Forall (fun u => ~invalid_operand u) (fact_args E sc env es) ->
  one_action (fact_args E sc env es).
Proof.
  unfold cast_actions,fact_args,call_roles. induction es as [|e es IH]; [intros;exact I|].
  cbn [filter roles_in]. destruct (cast_read e) eqn:Read; cbn [negb length]; intros Size.
  - destruct (drops_self env e); [now apply IH|]. intros H. inversion H;subst.
    left. split;[now apply cast_fixed|now apply IH].
  - destruct (drops_self env e);[apply IH;lia|]. intros H. inversion H;subst.
    right. apply cast_static;[unfold cast_actions;lia|assumption].
Qed.

Theorem cast_depth : forall es, cast_actions es <= 1 ->
  forall i d s t r,
  call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    sc env None i es d s = Some (Returned t r) ->
  forall order run, arranged rv (fact_args E sc env es) order run ->
    run (kernel E i) d (if free false (fact_args E sc env es)
      then NativeCxxOrderBridge.begun (fact_args E sc env es) s else s) = Some (Returned t r).
Proof.
  intros * Count i d s t r Src order run Plan.
  pose proof (raw_return _ E (fact_args E sc env es) (passive_arguments kernel_names kernel_global
    kernel_layout E kernel_tables (kernel E) sc env es) (kernel E i) d s t r Src) as Source.
  destruct (free false (fact_args E sc env es)).
  - destruct Source as (order' & run' & Plan' & Seq).
    pose proof (no_invalid _ _ _ _ Plan' _ _ _ _ _ Seq) as Good.
    rewrite (single_action_order _ _ _ _ Plan (cast_single es Count Good)).
    now rewrite <- (single_action_order _ _ _ _ Plan' (cast_single es Count Good)).
  - pose proof (no_invalid _ _ _ _ (source_order rv _) _ _ _ _ _ Source) as Good.
    now rewrite (single_action_order _ _ _ _ Plan (cast_single es Count Good)).
Qed.
End CastList.
