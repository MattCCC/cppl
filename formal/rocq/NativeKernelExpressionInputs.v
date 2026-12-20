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
From CppL Require Import NativeKernelScanInputs.
From CppL Require Import NativeKernelRowInputs.
From CppL Require Import NativeKernelClassifiedInputs NativeKernelBitSites NativeKernelBitScope NativeKernelBracedInteger NativeKernelRowEqualitySites NativeKernelRowEqualityNames NativeKernelBracedEquality NativeKernelNegationEquality NativeKernelDivisionEquality NativeKernelRemainingFive NativeKernelConversionPlans NativeKernelEqualityPartition.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.



Lemma planned_inputs : forall E sc env M n F d es rs,
  Forall2 (planned E sc env M n F d) es rs -> supplies E sc env M n es rs.
Proof.
  intros * All. induction All;constructor;[exact (planned_supply _ _ _ _ _ _ _ _ _ H)|assumption].
Qed.

Lemma dynamic_factory_inputs : forall E sc env M n p F d i es args a,
  below n M -> fmt_read env M p F -> float_build F i args a ->
  Forall2 (dynamic_part E sc env M n p F d) es args ->
  factory_inputs E sc env M n i es (part_result p a).
Proof.
  intros * B Read Step Parts.
  destruct (dynamic_inputs _ _ _ _ _ _ _ _ _ _ Parts) as [Fit Ready].
  exists (map (part_result p) args).
  exact (conj (planned_inputs _ _ _ _ _ _ _ _ _ Ready)
    (float_build_factory E M n p F _ _ _ B (proj2 Read) Step Fit)).
Qed.

Lemma implied_inputs : forall E sc env M n p F d x y P Q,
  below n M -> fmt_read env M p F ->
  dynamic_part E sc env M n p F d x (PropPart P) ->
  dynamic_part E sc env M n p F d y (PropPart Q) ->
  factory_inputs E sc env M n nan_id [x;y] (RVal (enc_of_prop (PImp P Q))).
Proof.
  intros * B Read Left Right.
  refine (dynamic_factory_inputs E sc env M n p F d _ [x;y] _ _ B Read (BuildImplies F P Q) _).
  constructor;[exact Left|]. constructor;[exact Right|constructor].
Qed.

Theorem nan_arguments : forall E sc env M n p F a o es P,
  below n M -> nan_frame env M p F a o -> nan_scope sc -> nan_inputs env M o F es P ->
  factory_inputs E sc env M n nan_id es (RVal (enc_of_prop P)).
Proof.
  intros * B [Read [C Op]] Names Input.
  pose proof (tested_binary E sc env M n p F a o B Read C Names Op) as Test.
  pose proof (finite_variable E sc env M n p F B Read C Names) as Fin.
  destruct Input as [b j Get| |].
  - pose proof (planned_test E sc env M n p F B Read C 14 true "FloatOp::IsNan" IsNan
      nan_index (Var j) (proj1 Names) (dynamic_operand E sc env M n p F b j 13 B Get)) as L.
    exact (implied_inputs E sc env M n p F 16 _ _ _ _ B Read L (Test 13 true)).
  - exact (implied_inputs E sc env M n p F 16 _ _ _ _ B Read (Fin 14 1%Z eq_refl)
      (consequent_plan E sc env M n p F a o B Read C Names Op 12)).
  - exact (implied_inputs E sc env M n p F 16 _ _ _ _ B Read
      (Fin 14 0%Z eq_refl) (Test 13 false)).
Qed.

Theorem nan_site_inputs : forall id f i es E env M n F,
  In (id,f) kernel_functions -> In (i,es) (nan_sites id f) ->
  below n M -> nan_bindings env M es F ->
  exists r, factory_inputs E (scope_of f) env M n i es r.
Proof.
  intros * Owner Site B (p & a & o & P & Frame & Args).
  pose proof (nan_site_scope id f _ Owner Site) as Names.
  destruct (nan_site_form id f i es Owner Site) as [-> _].
  exists (RVal (enc_of_prop P)).
  exact (nan_arguments E _ _ _ _ _ _ _ _ _ _ B Frame Names Args).
Qed.

Lemma equation_arguments : forall E sc env M n F d x r w s e f a b,
  below n M -> type_resolves sc -> named_argument E sc env M (EId x []) r ->
  gives M r (V_int w s) -> fits_width w ->
  planned_term E sc env M n F d e a -> planned_term E sc env M n F d f b ->
  factory_inputs E sc env M n equation_id [type_expr (EId x []);e;f]
    (RVal (enc_of_prop (PEq (TInt w s) a b))).
Proof.
  intros * Fresh Scope Name Get W [X Left] [Y Right].
  exists [RVal (enc_ty (TInt w s));RVal (enc_of_term a);RVal (enc_of_term b)].
  split;[|exact (braced_equality_factory E M n (TInt w s) a b Fresh W X Y)].
  apply (planned_inputs E sc env M n F d).
  constructor;[exact (planned_brace E sc env M n F d x r w s Scope Name Get)|].
  constructor;[exact Left|]. constructor;[exact Right|constructor].
Qed.

Lemma negation_arguments : forall E sc env M n p F a o,
  below n M -> negation_input env M a p o F -> negation_scope sc ->
  factory_inputs E sc env M n equation_id negation_args (RVal (enc_of_prop (negation_equation o F))).
Proof.
  intros * B Input [Scope Name].
  destruct Input as [Op [Read [C Plain]]].
  pose proof (conj Op (conj Read (conj C Plain)) : negation_input env M a p o F) as Frame.
  pose proof (planned_unary E sc env M n p F B Read C 14 "FloatOp::FNeg" FNeg
    (row_index 0) (Var 0) Name (dynamic_index E sc env M n p F 14 0 B eq_refl)) as Neg.
  pose proof (planned_predicate E sc env M n p F a o (S 14) negated_input
    (FloatFacts.f1 FNeg F (Var 0)) B Frame Neg) as L.
  pose proof (planned_predicate E sc env M n p F a o (S 14) (row_index 0) (Var 0)
    B Frame (dynamic_index E sc env M n p F (S 14) 0 B eq_refl)) as R.
  exact (equation_arguments E sc env M n F (S (S 14)) "kBit" (RVal (enc_int 1 1)) 1 false
    _ _ _ _ B (proj1 (bit_scope_sound sc Scope)) (bit_fixed E sc env M Scope Plain) eq_refl
    ltac:(unfold fits_width;lia) L R).
Qed.

Lemma division_arguments : forall E sc env M n a w s,
  below n M -> division_input env M a w s -> division_scope sc ->
  factory_inputs E sc env M n equation_id division_args (RVal (enc_of_prop (division_equation w s))).
Proof.
  intros * B Input Scope. pose (F := Binary32).
  destruct (division_resolves _ Scope) as (Add & Mul & Quot & Rem & TypeName).
  pose proof (planned_int_index E sc env M n F) as VarAt.
  pose proof (planned_integer_pair E sc env M n F a w s) as Pair.
  pose proof (Pair 13 "PrimOp::Quotient" OQuot _ _ _ _ B Input Quot
    (VarAt 13 1%Z B eq_refl) (VarAt 13 0%Z B eq_refl)) as Q.
  pose proof (Pair (S 13) "PrimOp::MulWrap" MulWrap _ _ _ _ B Input Mul Q
    (VarAt (S 13) 0%Z B eq_refl)) as Prod.
  pose proof (Pair (S 13) "PrimOp::Remainder" ORem _ _ _ _ B Input Rem
    (VarAt (S 13) 1%Z B eq_refl) (VarAt (S 13) 0%Z B eq_refl)) as R.
  pose proof (Pair (S (S 13)) "PrimOp::AddWrap" AddWrap _ _ _ _ B Input Add Prod R) as Total.
  destruct Input as [Name [Get [W Clear]]].
  exact (equation_arguments E sc env M n F (S (S (S 13))) "t" (RLoc a) w s _ _ _ _
    B TypeName (named_cell E sc env M "t" a ltac:(discriminate) Name) Get W Total
    (VarAt (S (S (S 13))) 1%Z B eq_refl)).
Qed.

Theorem equality_site_inputs : forall id f i es E env M n F P,
  In (id,f) kernel_functions -> In (i,es) (equation_sites id f) ->
  below n M -> equation_input env M F es P ->
  factory_inputs E (scope_of f) env M n i es (RVal (enc_of_prop P)).
Proof.
  intros * Owner Site B Input.
  pose proof (equation_resolves _ _ _ _ Owner Site) as Scope.
  destruct (equation_shape _ _ _ _ Owner Site) as [-> _].
  destruct Input as [a p o Frame|a w s Frame].
  - exact (negation_arguments E _ _ _ _ _ _ _ _ B Frame Scope).
  - exact (division_arguments E _ _ _ _ _ _ _ B Frame Scope).
Qed.
