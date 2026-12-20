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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma checked_returned : forall A m M n (o : option A) enc fit,
  checked_run m M n o enc fit -> forall s r, ends m (State M n) (Returned s r) ->
  memory s = M /\ n <= next s /\ exists a, o = Some a /\ r = RVal (enc a) /\ fit a.
Proof.
  intros * [res [[d Done] Post]] s r [h End].
  specialize (Done (d+h) ltac:(lia)). rewrite (End (d+h) ltac:(lia)) in Done.
  injection Done as <-. exact Post.
Qed.

Lemma checked_raised : forall A m M n (o : option A) enc fit,
  checked_run m M n o enc fit -> forall s e, ends m (State M n) (Raised s e) ->
  memory s = M /\ n <= next s /\ (only_allocation e \/ e = SubstitutionFailure /\ o = None).
Proof.
  intros * [res [[d Done] Post]] s e [h End].
  specialize (Done (d+h) ltac:(lia)). rewrite (End (d+h) ltac:(lia)) in Done.
  injection Done as <-. exact Post.
Qed.

Theorem common_checked_return : forall A m m' M n j (o : option A) enc fit,
  checked_run m M n o enc fit -> checked_run m' M j o enc fit ->
  forall s r t a, ends m (State M n) (Returned s r) -> ends m' (State M j) (Returned t a) ->
    memory s = memory t /\ r = a.
Proof.
  intros * H G s r t a First Second.
  destruct (checked_returned _ _ _ _ _ _ _ H s r First) as [L [_ [x [X [-> _]]]]].
  destruct (checked_returned _ _ _ _ _ _ _ G t a Second) as [R [_ [y [Y [-> _]]]]].
  rewrite X in Y. injection Y as <-. now rewrite L,R.
Qed.

Theorem cannot_mix_overflow : forall A m m' M n j (o : option A) enc fit,
  checked_run m M n o enc fit -> checked_run m' M j o enc fit ->
  forall s r t e, ends m (State M n) (Returned s r) -> ends m' (State M j) (Raised t e) ->
    only_allocation e.
Proof.
  intros * H G s r t e First Second.
  destruct (checked_returned _ _ _ _ _ _ _ H s r First) as [_ [_ [x [X _]]]].
  destruct (checked_raised _ _ _ _ _ _ _ G t e Second) as [_ [_ [Ok|[_ Fail]]]].
  - exact Ok.
  - rewrite X in Fail. discriminate.
Qed.

Definition quantified_route E sc env M k q p b i P f t T n (m : exec rv) :=
  nested_setup env M k q p b i P /\ entered_body M b k f /\ binder_type env M q t T /\
  below n M /\ exists co child order run,
    arranged rv (fact_args E sc env (under_args k q)) co child /\
    arranged rv (ordered_quantifier_args E sc env k q child) order run /\
    m = run (kernel E (quantify_id q)).

Lemma route_checked : forall E sc env M k q p b i P f t T n m,
  quantified_route E sc env M k q p b i P f t T n m ->
  checked_run m M n (f i (quantified_prop q T P)) enc_of_prop prop_fits.
Proof.
  intros * (Setup & Entry & Ty & B & co & child & order & run & Inner & Outer & ->).
  exact (independent_refinement E sc env M k q p b i P f t T n
    Setup Entry Ty B co child Inner order run Outer).
Qed.

Theorem quantify_agreement : forall E sc env M k q p b i P f t T n m j m',
  quantified_route E sc env M k q p b i P f t T n m ->
  quantified_route E sc env M k q p b i P f t T j m' ->
  forall s r, ends m (State M n) (Returned s r) ->
    (forall t' a, ends m' (State M j) (Returned t' a) -> memory s = memory t' /\ r = a) /\
    (forall t' e, ends m' (State M j) (Raised t' e) -> only_allocation e) /\
    ~ ends m' (State M j) Undefined /\ ~ ends m' (State M j) Terminated.
Proof.
  intros * H G s r Run.
  pose proof (route_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H) as X.
  pose proof (route_checked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G) as Y.
  split.
  - intros u a Done. exact (common_checked_return _ _ _ _ _ _ _ _ _ X Y s r u a Run Done).
  - split;[|exact (checked_defined _ _ _ _ _ _ _ Y)].
    intros u e Err. exact (cannot_mix_overflow _ _ _ _ _ _ _ _ _ X Y s r u e Run Err).
Qed.
