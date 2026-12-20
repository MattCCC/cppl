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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
From CppL Require Import NativeKernelExistentialReads.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition goal_shifted P := checked_pshift index_bound 1 0 P.
Definition goal_value P := computes (goal_shifted P) enc_of_prop prop_fits.
Definition goal_exception P := overflows (goal_shifted P).

Lemma goal_inspects : forall E sc env M j b, cell_named env "goal" b ->
  forall d, Forall (inspection d (State M j)) (fact_args E sc env shift_args).
Proof.
  intros * Name d. rewrite (shift_roles E sc env b Name).
  constructor.
  - left. exists (RLoc b). exact (proj2 (named_cell E sc env M "goal" b ltac:(discriminate) Name) d j).
  - constructor;[left;exists (RVal (VInt (KI 32) 1));reflexivity|].
    constructor;[left;exists (RVal (VInt (KI 32) 0));reflexivity|constructor].
Qed.

Theorem goal_shift_orders : forall E sc env M j b, cell_named env "goal" b ->
  forall order run, arranged rv (fact_args E sc env shift_args) order run ->
  forall d, run (kernel E premise_shift) d (State M j) =
    act (fact_arg E sc env premise_right) d (State M j).
Proof.
  intros * Name order run Plan d.
  rewrite (inspect_order _ _ _ _ Plan d _ (goal_inspects E sc env M j b Name d)).
  rewrite (goal_shift_source E sc env M j b Name d),(shift_roles E sc env b Name).
  cbn [in_turn]. unfold chain at 1.
  rewrite (proj2 (named_cell E sc env M "goal" b ltac:(discriminate) Name) d j). reflexivity.
Qed.

Theorem goal_shift_spec : forall E sc env M j b P,
  below j M -> cell_named env "goal" b -> fetch M b = Some (enc_of_prop P) ->
  prop_fits P ->
  pure (act (fact_arg E sc env premise_right)) M j (goal_value P) (goal_exception P).
Proof.
  intros * B Name Get Fit.
  destruct (shift_once_spec E (RLoc b) P M j B Get Fit) as [o [[h Run] Post]].
  exists o. split;[|exact Post]. exists h. intros d Ge.
  rewrite (goal_shift_source E sc env M j b Name d). exact (Run d Ge).
Qed.

Lemma goal_shift_success : forall P r, goal_value P r ->
  goal_shifted P = Some (pshift 1 0 P) /\ r = RVal (enc_of_prop (pshift 1 0 P)) /\
  prop_fits (pshift 1 0 P).
Proof.
  intros * (R & OK & Value & Fit).
  pose proof (checked_pshift_refines _ _ _ _ _ OK) as Eq. now subst R.
Qed.

Lemma goal_shift_failure : forall P, goal_exception P SubstitutionFailure <-> goal_shifted P = None.
Proof.
  intros P. split.
  - intros [Storage|[_ Failed]];[discriminate Storage|exact Failed].
  - intros Failed. right. now split.
Qed.
