From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission NativeKernelCheckNodeOrders NativeKernelCheckPlans NativeKernelCheckPartition NativeKernelCheckOutcomes NativeKernelConditionObject NativeKernelCheckPayloads NativeKernelSelectOrders NativeKernelSelectInputs NativeKernelSelectConstructor NativeKernelFieldInitializers NativeKernelMotiveOrders NativeKernelIntegerMethod IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Inductive valid_call_exit M n (Q : rv -> Prop) : outcome state rv -> Prop :=
| CallNormal : forall j r, n <= j -> Q r -> valid_call_exit M n Q (Returned (State M j) r)
| CallException : forall j e, n <= j -> substitution_fails e ->
    valid_call_exit M n Q (Raised (State M j) e).

Lemma pure_call_exit : forall m M n Q X, pure m M n Q X -> (forall e, X e -> substitution_fails e) ->
  (exists o, ends m (State M n) o) /\ forall o, ends m (State M n) o -> valid_call_exit M n Q o.
Proof.
  intros * [o [[d Run] Post]] Allowed. split; [exists o,d;exact Run|].
  intros v [h Done]. specialize (Run (h+d) ltac:(lia)). rewrite (Done (h+d) ltac:(lia)) in Run.
  injection Run as ->. destruct o as [[N j] r|[N j] e| |]; try contradiction.
  - destruct Post as [Eq [Le Good]]. cbn in Eq. subst N. now constructor.
  - destruct Post as [Eq [Le Fail]]. cbn in Eq. subst N. constructor;[exact Le|now apply Allowed].
Qed.

Theorem shared_exits : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> post_ready id f i es env M ->
  exists mode Q, plan_inputs id f i es env M mode /\ covers_plans E f env i es mode /\
    forall m, call_plan E f env i es mode m -> forall j, n <= j ->
    (exists o, ends m (State M j) o) /\ forall o, ends m (State M j) o -> valid_call_exit M j Q o.
Proof.
  intros * Owner B Ready.
  destruct (shared_posts id f i es E env M n Owner B Ready) as (mode & Q & X & Input & Plans & Fail & Run).
  exists mode,Q. split;[exact Input|]. split;[exact Plans|].
  intros m Plan j Le. exact (pure_call_exit _ _ _ _ _ (Run m Plan j Le) Fail).
Qed.

Theorem plans_defined : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> post_ready id f i es env M ->
  exists mode, plan_inputs id f i es env M mode /\ covers_plans E f env i es mode /\
    forall m, call_plan E f env i es mode m -> forall j, n <= j ->
      ~ ends m (State M j) Undefined /\ ~ ends m (State M j) Terminated.
Proof.
  intros * Owner B Ready.
  destruct (shared_posts id f i es E env M n Owner B Ready) as (mode & Q & X & Input & Plans & Fail & Run).
  exists mode. split;[exact Input|]. split;[exact Plans|].
  intros m Plan j Le. exact (pure_excludes_ub _ _ _ _ _ _ (Run m Plan j Le)).
Qed.

Theorem plan_heaps : forall id f i es E env M n,
  In (id,f) kernel_functions -> below n M -> post_ready id f i es env M ->
  exists mode, plan_inputs id f i es env M mode /\ covers_plans E f env i es mode /\
    forall m, call_plan E f env i es mode m -> forall j, n <= j ->
      (forall s r, ends m (State M j) (Returned s r) -> memory s = M /\ j <= next s) /\
      (forall s e, ends m (State M j) (Raised s e) ->
        memory s = M /\ j <= next s /\ substitution_fails e).
Proof.
  intros * Owner B Ready.
  destruct (shared_exits id f i es E env M n Owner B Ready) as (mode & Q & Input & Plans & Run).
  exists mode. split;[exact Input|]. split;[exact Plans|]. intros m Plan j Le.
  destruct (Run m Plan j Le) as [_ All]. split.
  - intros s r R. specialize (All _ R). inversion All;subst;now split.
  - intros s e R. specialize (All _ R). inversion All;subst;auto.
Qed.
