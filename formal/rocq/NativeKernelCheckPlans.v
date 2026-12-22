From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Inductive call_plan E f env i es : option site_mode -> exec rv -> Prop :=
| InSourceOrder : forall mode, call_plan E f env i es mode (row_source E f env i es)
| InNestedOrder : forall mode route,
    call_plan E f env i es (Some mode) (site_route f i es E env mode route)
| InArgumentOrder : forall order run, arranged rv (entry_roles E (kernel E) f env es) order run ->
    call_plan E f env i es None
      (NativeCxxOrderBridge.begun_run (entry_roles E (kernel E) f env es) run (kernel E i)).

Definition post_ready id f i es env M :=
  classified_ready id f (i,es) env M \/ typed_call id f i es env M.

Lemma post_membership : forall id f i es env M, post_ready id f i es env M ->
  In (i,es) (fully_classified id f).
Proof.
  intros * [H|H]; apply in_or_app.
  - left; exact (classified_member _ _ _ _ _ H).
  - right; exact (typed_membership _ _ _ _ _ _ H).
Qed.

Definition covers_plans E f env i es mode :=
  match mode with
  | Some group => forall route,
      call_plan E f env i es mode (site_route f i es E env group route)
  | None => forall order, Permutation order (entry_roles E (kernel E) f env es) ->
      exists run, arranged rv (entry_roles E (kernel E) f env es) order run /\
        call_plan E f env i es mode
          (NativeCxxOrderBridge.begun_run (entry_roles E (kernel E) f env es) run (kernel E i)) end.

Theorem covers_every_plan : forall E f env i es mode, covers_plans E f env i es mode.
Proof.
  intros *; destruct mode as [group|]; cbn [covers_plans].
  - intros route;constructor.
  - intros order Perm. destruct (every_order rv _ _ Perm) as [run Plan].
    exists run. split;[exact Plan|now apply (InArgumentOrder E f env i es order)].
Qed.

Lemma nested_plans : forall E f env i es M n mode,
  nested_outcomes (row_source E f env i es) (site_route f i es E env mode) M n ->
  exists r, forall m, call_plan E f env i es (Some mode) m ->
    forall j, n <= j -> pure m M j (eq r) only_allocation.
Proof.
  intros * [r All]. exists r. intros m Plan j Le. inversion Plan; subst.
  - exact (proj1 (All (fun _ _ => []) j Le)).
  - exact (proj2 (All route j Le)).
Qed.

Definition plan_inputs id f i es env M (mode : option site_mode) :=
  match mode with
  | Some _ => classified_ready id f (i,es) env M
  | None => typed_call id f i es env M end.

Theorem shared_posts : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> post_ready id f i es env M ->
  exists mode (Q : rv -> Prop) (X : exception_kind -> Prop),
    plan_inputs id f i es env M mode /\ covers_plans E f env i es mode /\
    (forall e, X e -> substitution_fails e) /\
    forall m, call_plan E f env i es mode m -> forall j, n <= j -> pure m M j Q X.
Proof.
  intros * Owner B [Rows|Typed].
  - destruct (classified_outcomes id f i es E env M n Owner B Rows) as [mode Good].
    destruct (nested_plans _ _ _ _ _ _ _ _ Good) as [r All].
    exists (Some mode),(eq r),only_allocation. split;[exact Rows|].
    split;[apply covers_every_plan|]. split;[intros;now left|exact All].
  - destruct (typed_body id f i es E env M Owner Typed) as (Q & X & Fail & All).
    exists None,Q,X. split;[exact Typed|]. split;[apply covers_every_plan|].
    split;[exact Fail|]. intros m Plan j Le. inversion Plan;subst.
    + exact (proj1 (All j (below_later _ _ _ B Le))).
    + apply NativeCxxOrderBridge.pure_begun. intros h Ge.
      destruct (All h (below_later _ _ _ B (Nat.le_trans _ _ _ Le Ge))) as [_ Orders].
      apply (proj2 (Orders order (arrangement_permutation rv _ _ _ H))). exact H.
Qed.
