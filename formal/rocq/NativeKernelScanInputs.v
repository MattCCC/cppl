From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelConditionGoals NativeKernelConditionChildren NativeKernelConditionFields NativeKernelRemainingChecks NativeKernelPairPartition NativeKernelIndependentPair NativeKernelPairedResults NativeKernelConnectiveOrders NativeKernelTraversalEquality NativeKernelTraversalChoices NativeKernelPairedTraversal NativeKernelUnchangedArguments NativeKernelTraversalReads NativeKernelCheckedPair NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelRightReads NativeKernelMotiveOrders NativeKernelCleanActions NativeKernelSpendingOrders NativeKernelCheckOutcomes NativeKernelCheckPartition NativeKernelCheckPlans NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelAllSiteCases NativeKernelReturningSites NativeKernelComparisonExits NativeKernelComparisonRuns NativeKernelConversionSupply NativeKernelComparisonSites NativeKernelComparisonPlans NativeKernelCheckExits NativeKernelPredicateRuns NativeKernelClassifiedSites NativeKernelCondition NativeKernelPredicateDispatch NativeKernelPredicateSites NativeKernelNanPartition NativeKernelEqualityExits NativeKernelEqualitySchedules NativeKernelCheckedOperands.
From CppL Require Import NativeKernelMotiveExact NativeKernelPredictedCalls NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelPredicateLiteral NativeKernelDynamicSchedule NativeKernelDynamicParts NativeKernelNanLocals NativeKernelScaleSites NativeKernelNanSites NativeKernelNanTests NativeKernelNanPlans NativeKernelNanCases NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection.
From CppL Require Import NativeKernelMotivePrediction.
From CppL Require Import NativeKernelOuterPrediction.
From CppL Require Import NativeKernelPlanPrediction.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



(* Recover the contracts of the original operands before choosing an
   evaluation strategy for the children of a parsed call. *)
Definition factory_inputs E sc env M n i es r :=
  exists rs, supplies E sc env M n es rs /\ factory E M n i rs r.

Lemma factory_all_outer : forall E f env M n i es r,
  factory_inputs E (scope_of f) env M n i es r ->
  forall m, outer_choice E f env i es m ->
  forall j, n <= j -> pure m M j (eq r) only_allocation.
Proof.
  intros * [rs [Inputs Body]] m Plan j Le.
  refine (outer_pure E f env i es M j (eq r) only_allocation _
    (fun h Ge => proj2 (factory_orders _ _ _ _ _ _ _ _ _ Inputs Body h (Nat.le_trans _ _ _ Le Ge)))
    m Plan).
  unfold row_source. rewrite eval_function.
  exact (proj1 (factory_orders _ _ _ _ _ _ _ _ _ Inputs Body j Le)).
Qed.

Lemma factory_prediction : forall E f env M n i es r,
  factory_inputs E (scope_of f) env M n i es r ->
  forall j, n <= j -> outer_prediction E f env M j i es.
Proof.
  intros * Inputs j Le. exists (Some r). intros m Plan.
  exact (predict_value M j r m (factory_all_outer _ _ _ _ _ _ _ _ Inputs _ Plan j Le)).
Qed.

Definition multiple_arguments (p : site) :=
  match snd p with _::_::_ => true | _ => false end.

Theorem direct_arity : forallb multiple_arguments direct_calls = true.
Proof. vm_compute. reflexivity. Qed.

Theorem multiple_site : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (body_sites f) -> exists x y tail, es = x::y::tail.
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) direct_calls).
  { unfold direct_calls. apply in_flat_map. exists (id,f). now split. }
  pose proof (proj1 (forallb_forall _ _) direct_arity (i,es) Member) as Size.
  destruct es as [|x [|y tail]];try discriminate. now exists x,y,tail.
Qed.

Section Scan.
Context {A : Type} (atom : expr -> option A) (combine : positive -> list A -> option A).
Context (E : platform) (sc : scope) (env : environment) (M : heap) (n : nat)
  (fits : A -> Prop) (value_of : A -> rv).
Hypothesis atoms : forall e a, atom e = Some a ->
  fits a /\ supply E sc env M n e (value_of a).
Hypothesis combines : forall i args a, combine i args = Some a -> Forall fits args ->
  fits a /\ factory E M n i (map value_of args) (value_of a).

Lemma scan_supplies : forall d es args, scan_args (scan_call atom combine d) es = Some args ->
  Forall fits args /\ supplies E sc env M n es (map value_of args).
Proof.
  intros * Check. apply scan_args_exact in Check.
  induction Check as [|e a es args One Rest [Fit Tail]];[split;constructor|].
  destruct (scan_call_sound atom combine E sc env M n fits value_of atoms combines d e a One)
    as [Size Ready].
  split;[now constructor|]. constructor;[|exact Tail].
  exact (proj1 (proj1 (schedules_sound E sc env M n) _ _ _ (Ready _ [] source_strategy_ok))).
Qed.

Theorem scan_inputs : forall d i es a, atom (ECall (EFunction i) es) = None ->
  scan_call atom combine (S d) (ECall (EFunction i) es) = Some a ->
  factory_inputs E sc env M n i es (value_of a).
Proof.
  intros * No Check. cbn [scan_call] in Check. rewrite No in Check.
  destruct (scan_args _ _) as [args|] eqn:Parts;[|discriminate].
  destruct (scan_supplies d es args Parts) as [Fit Ready].
  exists (map value_of args). exact (conj Ready (proj2 (combines i args a Check Fit))).
Qed.
End Scan.
