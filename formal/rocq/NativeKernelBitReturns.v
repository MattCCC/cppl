From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckExits NativeKernelBitScope NativeKernelBitSites NativeKernelBracedInteger NativeKernelStaticMovePartition NativeKernelStaticMoveReturns NativeKernelStaticMoveOperands NativeKernelStaticMoveSites NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Definition bit_tail z := ECall (EFunction (in_term "Term::literal" 0)) [bit_argument;EInt z SufNone].
Definition bit_move := ECall (EId "std::move" []) [EId "t" []].
Definition bit_args z := [type_expr bit_argument;bit_move;bit_tail z].

Theorem bit_sites_exact : by_function bit_sites =
  map (fun z => (equal_id,bit_args z)) [1%Z;0%Z;1%Z;0%Z].
Proof. vm_compute. reflexivity. Qed.

Theorem bit_shape : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (bit_sites id f) -> i = equal_id /\ exists z, es = bit_args z /\ (z = 1%Z \/ z = 0%Z).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function bit_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite bit_sites_exact in Member. apply in_map_iff in Member as [z [Eq Choice]].
  injection Eq as <- <-. split;[reflexivity|]. exists z. split;[reflexivity|].
  destruct Choice as [<-|[<-|[<-|[<-|[]]]]];auto.
Qed.

Lemma bit_roles : forall E sc env z, fact_args E sc env (bit_args z) =
  [fact_arg E sc env (type_expr bit_argument);fact_arg E sc env bit_move;fact_arg E sc env (bit_tail z)].
Proof. reflexivity. Qed.

Theorem bit_depth : forall E sc env z,
  bit_scope sc -> assoc "kBit" env = None -> assoc "std::move" env = None ->
  forall i d s t r,
  call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    sc env None i (bit_args z) d s = Some (Returned t r) ->
  forall order run, arranged rv (fact_args E sc env (bit_args z)) order run ->
    run (kernel E i) d s = Some (Returned t r).
Proof.
  intros * Scope Plain Clear i d s t r Src order run Plan.
  assert (Seq : in_turn false (fact_args E sc env (bit_args z)) (kernel E i) d s = Some (Returned t r)).
  { exact (raw_return _ E _ (passive_arguments kernel_names kernel_global kernel_layout E
      kernel_tables (kernel E) sc env (bit_args z)) (kernel E i) d s t r Src). }
  pose proof (no_invalid _ _ _ _ (source_order rv _) _ _ _ _ _ Seq) as Good.
  rewrite (single_action_order _ _ _ _ Plan); [exact Seq|].
  rewrite bit_roles in Good |- *. inversion Good as [|a rest _ Tail]; subst.
  inversion Tail as [|b xs Valid _]; subst.
  left. split;[exact (bit_type_fixed E sc env Scope Plain)|].
  left. split;[|right;constructor].
  exact (cast_fixed E sc env (proj1 (proj2 (bit_scope_sound sc Scope))) Clear bit_move eq_refl Valid).
Qed.
