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
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelExistentialFinish.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition existential_pair E sc env right :=
  [fact_arg E sc env (existential_field "binder");replay_operand (fact_arg E sc env existential_call) right].

Definition existential_schedule E sc env (m : exec rv) :=
  exists right order run, implication_schedule E sc env right /\
    arranged rv (existential_pair E sc env right) order run /\
    m = (fun d s => run (kernel E universal_id) d (State (memory s) (S (next s)))).

Theorem existential_choices : forall E sc env m,
  implication_schedule E sc env m ->
  forall order, Permutation order (existential_pair E sc env m) ->
    (exists run, arranged rv (existential_pair E sc env m) order run) /\
    forall run, arranged rv (existential_pair E sc env m) order run ->
      existential_schedule E sc env
        (fun d s => run (kernel E universal_id) d (State (memory s) (S (next s)))).
Proof.
  intros * Plan order Perm. split;[now apply every_order|].
  intros run Step. exists m,order,run. now split;[|split].
Qed.

Theorem existential_exact : forall E sc env M j a b T B P m,
  below j M -> existential_input env M a b T B P ->
  existential_schedule E sc env m ->
  close_from (State M j) (act (fact_arg E sc env existential_return)) m.
Proof.
  intros * Fresh Input (right & order & run & Nested & Outer & ->).
  pose proof (implication_schedule_exact E sc env M (S j) a b T B P right
    (below_later j (S j) M Fresh ltac:(lia)) Input Nested) as Eq.
  pose proof (existential_outer_depth E sc env M j a b T B P Fresh Input) as Depth.
  destruct (existential_binder E sc env M a b T B P Input) as [[_ Read] Get].
  assert (Safe : ends (act (fact_arg E sc env (existential_field "binder"))) (State M (S j))
    (Returned (State M (S j)) (RLoc (member a F_binder)))) by (exists 0;intros;apply Read).
  unfold existential_return,fact_arg,argument_role. cbn [operand_of act]. rewrite eval_function.
  destruct (late_replay rv E (fact_arg E sc env (existential_field "binder"))
    (fact_arg E sc env existential_call) right (State M j) (RLoc (member a F_binder)) Safe Eq Depth
    order run Outer (kernel E universal_id)) as [h Same].
  exists h. exact Same.
Qed.

Theorem existential_safe : forall E sc env M j a b T B P m,
  below j M -> existential_input env M a b T B P ->
  existential_schedule E sc env m ->
  pure m M j (existential_post T B P) (goal_exception P).
Proof.
  intros * Fresh Input Plan.
  exact (close_wp _ _ _ _ (existential_exact E sc env M j a b T B P m Fresh Input Plan)
    _ _ (existential_return_spec E sc env M j a b T B P Fresh Input)).
Qed.

Theorem existential_unique : forall E sc env M j a b T B P,
  below j M -> existential_input env M a b T B P ->
  exists o, ends (act (fact_arg E sc env existential_return)) (State M j) o /\
    forall m, existential_schedule E sc env m ->
      forall result, ends m (State M j) result <-> result = o.
Proof.
  intros * Fresh Input.
  destruct (existential_return_spec E sc env M j a b T B P Fresh Input) as [o [Run Post]].
  exists o. split;[exact Run|]. intros m Plan result.
  rewrite <- (close_exits _ _ _ _ (existential_exact E sc env M j a b T B P m Fresh Input Plan)).
  split;[|intros ->;exact Run]. intros [d End]. destruct Run as [h Done].
  specialize (End (d+h) ltac:(lia)). rewrite (Done (d+h) ltac:(lia)) in End. now injection End.
Qed.
