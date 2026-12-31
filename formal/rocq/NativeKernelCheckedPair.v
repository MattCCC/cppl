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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelIntegerFactoryProps NativeKernelIntegerFactoryShape NativeKernelIntegerFactoryCheck NativeKernelIntegerFactoryWidths NativeKernelIntegerFactoryLive NativeKernelIntegerFactoryZero NativeKernelIntegerFactorySchedules NativeKernelNestedRowResults NativeKernelIntegerFactoryFrame NativeKernelIntegerFactoryReturn NativeKernelRowRemainder NativeKernelFactoryLists NativeKernelFloatMonotonicity NativeKernelMonoInput NativeKernelMonoFactory NativeKernelMonoPremises NativeKernelMonoSchedules NativeKernelCondition NativeKernelPropositions NativeKernelRecursivePremiseSites NativeKernelRelativeOrder NativeKernelPremiseHeap NativeKernelRelativeDepth NativeKernelPremiseBox NativeKernelPremisePlaces NativeKernelPremiseEvidence NativeKernelClassifiedSites NativeKernelPremiseArguments NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelPremiseTrials CheckedSubstitution NativeKernelCheckedOperands NativeKernelConnectiveConstructors NativeKernelConnectiveSites NativeKernelQuantifiedPublication NativeKernelQuantifiedRefinement NativeKernelIndependentQuantifiers NativeKernelNestedLast NativeKernelQuantifiedSafety NativeKernelQuantifiedConstruction NativeKernelQuantifiedOverflow NativeKernelQuantifiedConstructors NativeKernelQuantifiedMap NativeKernelCheckedChain NativeKernelQuantifiedInvocation NativeKernelQuantifiedExits NativeKernelQuantifiedPartition NativeKernelFinalDepth NativeKernelQuantifiedFrame NativeKernelQuantifiedReads NativeKernelQuantifiedIncrement NativeKernelQuantifiedCalls NativeKernelFinalTrial NativeKernelBoxedField NativeKernelQuantifiedSites NativeKernelRemainingTargets NativeKernelIndexSyntax NativeKernelSubstitution NativeKernelRecursiveExits NativeKernelRecursiveResults NativeKernelPremiseDepth NativeKernelPremiseOperands NativeCxxParameterCell NativeKernelIndexInterleave NativeKernelIndexSiteFrames NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require NativeCxxUnitRules.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Lemma pair_checks : forall A B C (g : A -> B -> C) (x : option A) (y : option B)
  M n u v enc fit dec good,
  checked_operand M n u x enc fit -> checked_operand M n v y dec good ->
  contracts M n (overflows (lift2 g x y)) [u;v] [computes x enc fit;computes y dec good].
Proof.
  intros * L R. constructor.
  - eapply checked_argument;[exact L|intros ->;reflexivity].
  - constructor;[|constructor]. eapply checked_argument;[exact R|intros ->;now destruct x].
Qed.

Theorem connective_pair : forall E M n c u v x y, below n M ->
  checked_operand M n u x enc_of_prop prop_fits ->
  checked_operand M n v y enc_of_prop prop_fits ->
  all_spent [u;v] = [] ->
  ordered_checked E M n (connect_id c) [u;v] (lift2 (connect_prop c) x y) enc_of_prop prop_fits.
Proof.
  intros * B L R Empty.
  eapply checked_operands;[exact (pair_checks _ _ _ (connect_prop c) x y M n u v _ _ _ _ L R)|exact Empty|].
  intros j rs Le Values.
  destruct (checked_values_two _ _ _ Values) as (a & b & -> & A & D).
  destruct A as (P & -> & -> & Fit), D as (Q & -> & -> & Good).
  exact (construct_connective E c P Q M j (below_later _ _ _ B Le) Fit Good).
Qed.

Theorem equality_pair : forall E M n t T z u v x y, below n M ->
  fetch M t = Some (enc_ty T) -> ty_fits T ->
  (forall j, n <= j -> ends (act z) (State M j) (Returned (State M j) (RLoc t))) ->
  checked_operand M n u x enc_of_term term_fits ->
  checked_operand M n v y enc_of_term term_fits ->
  all_spent [z;u;v] = [] ->
  ordered_checked E M n equal_id [z;u;v] (lift2 (PEq T) x y) enc_of_prop prop_fits.
Proof.
  intros * B Read Ty Z L R Empty.
  assert (Args : contracts M n (overflows (lift2 (PEq T) x y)) [z;u;v]
    [eq (RLoc t);computes x enc_of_term term_fits;computes y enc_of_term term_fits]).
  { constructor.
    - exact (fixed_argument M n z (RLoc t) Z _).
    - exact (pair_checks _ _ _ (PEq T) x y M n u v _ _ _ _ L R). }
  eapply checked_operands;[exact Args|exact Empty|].
  intros j rs Le Values.
  destruct (checked_values_three _ _ _ _ Values) as (r & a & b & -> & <- & A & D).
  destruct A as (p & -> & -> & Fit), D as (q & -> & -> & Good).
  exact (construct_equality E t T p q M j (below_later _ _ _ B Le) Read Ty Fit Good).
Qed.

(* A returned proposition or term already has its parameter type.  Preserve
   every non-normal exit and the entire state of a normal exit. *)
Lemma checked_value_unit : forall A E M n u (x : option A) enc fit C,
  (forall a, coerce kernel_layout conversion_depth (RClass C) (enc a) = Some (enc a)) ->
  (forall a vs, enc a <> VInit vs) ->
  checked_operand M n u x enc fit ->
  checked_operand M n (value_unit E kernel_layout u (NativeCxxUnits.ByValue (RClass C))) x enc fit.
Proof.
  intros * Fixed Plain Run j Le.
  destruct (Run j Le) as [[q r|q e| |] [[d End] Good]]; try contradiction.
  - exists (Returned q r). split; [|exact Good].
    destruct Good as (_ & _ & a & _ & -> & _). exists d. intros h H.
    cbn [value_unit NativeCxxUnits.unit_of act]. unfold chain at 1. rewrite (End h H).
    cbv beta iota zeta delta [NativeCxxUnits.settle chain].
    rewrite NativeCxxUnitRules.into_value, (NativeCxxUnitRules.initialize_plain _ _ _ _ (Plain a)), Fixed. reflexivity.
  - exists (Raised q e). split; [|exact Good]. exists d. intros h H.
    cbn [value_unit NativeCxxUnits.unit_of act]. unfold chain at 1. now rewrite (End h H).
Qed.
