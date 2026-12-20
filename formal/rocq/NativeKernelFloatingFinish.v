From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxHeapLogic NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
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
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
From CppL Require Import NativeKernelExistentialPartition NativeKernelDynamicParts NativeKernelDynamicSchedule NativeKernelNanPlans NativeKernelNanLocals NativeKernelNanSites NativeKernelNanTests NativeKernelBitSites NativeKernelBitScope NativeKernelIntegerFactoryNames NativeKernelBracedInteger.
From CppL Require Import NativeKernelRowEqualitySites.
From CppL Require Import NativeKernelRowEqualityNames.
From CppL Require Import NativeKernelBracedEquality.
From CppL Require Import Semantics Typing.
From CppL Require Import NativeKernelNegationEquality NativeKernelDivisionEquality.
From CppL Require Import NativeKernelRemainingFive NativeKernelFromTypesSite NativeKernelFromTypesVerified NativeKernelFactoryLists NativeKernelConversionLists NativeKernelFactoryTypeCalls NativeKernelScheduledTruth NativeKernelScheduledExpressions.
From CppL Require Import NativeKernelConversionSupply NativeKernelConversionPlans NativeKernelComparisonSites NativeKernelEqualitySchedules NativeKernelCheckedModes NativeKernelCheckedPosts NativeKernelCheckedExits NativeKernelCheckPlans NativeKernelCheckExits NativeKernelEqualityPartition NativeKernelEqualityExits.
From CppL Require Import NativeKernelMaskedOperand NativeKernelManyMoves NativeKernelManyOrders NativeKernelObservedMoves.
From CppL Require Import NativeKernelStepOperands NativeKernelThreeActions.
From CppL Require Import NativeKernelFloatingClock NativeKernelMovingValues.
From CppL Require Import NativeKernelMovingLists.
From CppL Require Import NativeKernelFloatingSource.
From CppL Require Import NativeKernelFloatingReplay.
From CppL Require Import NativeKernelMovingFrames.
From CppL Require Import NativeKernelMovingEffects.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Theorem float_unary_list : forall E a b o T x M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) ->
  gives M b (enc_ty T) -> ty_fits T -> term_fits x ->
  pure (kernel E (term_header "Term::float_primitive" 0)
    [a;b;RVal (VInit [enc_of_term x])]) M n
    (yields (enc_of_term (FPrim o T [x]))) only_allocation.
Proof.
  intros * B A1 A2 Ty X. enter. unfold pure. fact_run.
  all: try close. all: leave; unfold yields; rewrite enc_term_fprim; reflexivity.
Qed.

Theorem float_binary_list : forall E a b o T x y M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) ->
  gives M b (enc_ty T) -> ty_fits T -> term_fits x -> term_fits y ->
  pure (kernel E (term_header "Term::float_primitive" 0)
    [a;b;RVal (VInit [enc_of_term x;enc_of_term y])]) M n
    (yields (enc_of_term (FPrim o T [x;y]))) only_allocation.
Proof.
  intros * B A1 A2 Ty X Y. enter. unfold pure. fact_run.
  all: try close. all: leave; unfold yields; rewrite enc_term_fprim; reflexivity.
Qed.

Definition helper_frame (two : bool) o F x y (body : environment -> exec rv) :=
  with_cell (op_value o) (fun op =>
  with_cell (V_fmt F) (fun _ =>
  with_cell (enc_of_term x) (fun _ =>
  if two then with_cell (enc_of_term y) (fun _ => body (helper_locals true (root op)))
  else body (helper_locals false (root op))))).

Definition helper_post {A} M two n o F (P : A -> Prop) :=
  returns (helper_spent M two n o F) (S (helper_next two n)) P.

Lemma close_helper_frame : forall M two n o F x y body P X,
  wp (body (helper_locals two n)) (helper_post M two n o F P) (helper_post M two n o F X)
    (State (helper_live M two n o F x y) (helper_next two n)) ->
  pure (helper_frame two o F x y body) M n P X.
Proof.
  intros * [[[N j] r|[N j] ex| |] [[d End] Good]];try contradiction;
    destruct Good as [Memory [Size H]];cbn [memory next] in *;subst N.
  - exists (Returned (State M j) r). split.
    + exists d. intros m Ge. specialize (End m Ge).
      destruct two;cbn [helper_live helper_heap helper_next app] in End;
        unfold helper_frame,with_cell;cbn [next memory root at_cell];
        rewrite End;unfold release;
        repeat (cbn [helper_spent helper_heap app memory next];rewrite Nat.eqb_refl);reflexivity.
    + split;[reflexivity|]. split;[destruct two;cbn [helper_next next] in *;lia|exact H].
  - exists (Raised (State M j) ex). split.
    + exists d. intros m Ge. specialize (End m Ge).
      destruct two;cbn [helper_live helper_heap helper_next app] in End;
        unfold helper_frame,with_cell;cbn [next memory root at_cell];
        rewrite End;unfold release;
        repeat (cbn [helper_spent helper_heap app memory next];rewrite Nat.eqb_refl);reflexivity.
    + split;[reflexivity|]. split;[destruct two;cbn [helper_next next] in *;lia|exact H].
Qed.

Definition floating_term (two : bool) o F x y :=
  if two then FloatFacts.f2 o F x y else FloatFacts.f1 o F x.

Lemma floating_term_fits : forall two o F x y, term_fits x ->
  (two = true -> term_fits y) -> term_fits (floating_term two o F x y).
Proof.
  intros [] o F x y X Y;cbn [floating_term FloatFacts.f2 FloatFacts.f1 term_fits ty_fits List.length every];
    repeat split;try assumption;try (apply Y;reflexivity);unfold fits_size;lia.
Qed.

Lemma helper_final_call : forall E M two n o F x y, below n M ->
  term_fits x -> (two = true -> term_fits y) ->
  pure (kernel E floating_term_id (floating_values (at_cell n) F (helper_values two x y)))
    (helper_spent M two n o F) (S (helper_next two n))
    (yields (enc_of_term (floating_term two o F x y))) only_allocation.
Proof.
  intros * B X Y.
  pose proof (helper_operator M two n o F VMoved VMoved) as Read.
  pose proof (helper_fresh M two n o F VMoved VMoved B) as Bound.
  assert (Fresh : below (S (helper_next two n)) (helper_spent M two n o F)).
  { eapply below_later;[exact Bound|lia]. }
  destruct two.
  - exact (float_binary_list E (RLoc (at_cell n)) (RVal (enc_ty (TFloat F))) o (TFloat F)
      x y _ _ Fresh Read eq_refl I X (Y eq_refl)).
  - exact (float_unary_list E (RLoc (at_cell n)) (RVal (enc_ty (TFloat F))) o (TFloat F)
      x _ _ Fresh Read eq_refl I X).
Qed.

Definition floating_body_plan E sc two env (m : exec rv) :=
  exists order run, arranged rv (fact_args E sc env (floating_arguments two)) order run /\
    m = run (kernel E floating_term_id).

Theorem helper_arranged_result : forall E sc M two n o F x y, below n M ->
  term_fits x -> (two = true -> term_fits y) ->
  forall m, floating_body_plan E sc two (helper_locals two n) m ->
  wp m (helper_post M two n o F (yields (enc_of_term (floating_term two o F x y))))
    (helper_post M two n o F only_allocation)
    (State (helper_live M two n o F x y) (helper_next two n)).
Proof.
  intros * B X Y m (order & run & Plan & ->).
  destruct (helper_final_call E M two n o F x y B X Y) as [r [End Post]].
  exists r. split;[|exact Post].
  exact (proj2 (helper_arranged rv E sc M two n o F x y B order run Plan
    (kernel E floating_term_id) r) End).
Qed.

Theorem helper_scoped : forall E sc M two n o F x y, below n M ->
  term_fits x -> (two = true -> term_fits y) ->
  forall body : environment -> exec rv,
    floating_body_plan E sc two (helper_locals two n) (body (helper_locals two n)) ->
    pure (helper_frame two o F x y body) M n
      (yields (enc_of_term (floating_term two o F x y))) only_allocation.
Proof.
  intros * B X Y body Plan. apply close_helper_frame.
  exact (helper_arranged_result E sc M two n o F x y B X Y _ Plan).
Qed.

Theorem framed_order : forall E sc M two n o F x y, below n M ->
  term_fits x -> (two = true -> term_fits y) ->
  let env := helper_locals two n in
  let us := fact_args E sc env (floating_arguments two) in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      pure (helper_frame two o F x y (fun _ => run (kernel E floating_term_id)))
        M n (yields (enc_of_term (floating_term two o F x y))) only_allocation.
Proof.
  intros * B X Y env us order Perm. split;[now apply every_order|].
  intros run Plan.
  apply (helper_scoped E sc M two n o F x y B X Y).
  exists order,run. now split.
Qed.
