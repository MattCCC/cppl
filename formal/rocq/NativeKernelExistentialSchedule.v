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
  close_from (State M j) (raw_existential E sc env) m.
Proof.
  intros * Fresh Input (right & order & run & Nested & Outer & ->).
  pose proof (implication_schedule_exact E sc env M (S j) a b T B P right
    (below_later j (S j) M Fresh ltac:(lia)) Input Nested) as Eq.
  pose proof (raw_outer_depth E sc env M j a b T B P Fresh Input) as Depth.
  destruct (existential_binder E sc env M a b T B P Input) as [[_ Read] Get].
  assert (Safe : ends (act (fact_arg E sc env (existential_field "binder"))) (State M (S j))
    (Returned (State M (S j)) (RLoc (member a F_binder)))) by (exists 0;intros;apply Read).
  destruct (late_replay rv E (fact_arg E sc env (existential_field "binder"))
    (raw_conclusion E sc env) right (State M j) (RLoc (member a F_binder)) Safe Eq Depth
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
    _ _ (raw_return_contract E sc env M j a b T B P Fresh Input)).
Qed.

Theorem existential_unique : forall E sc env M j a b T B P,
  below j M -> existential_input env M a b T B P ->
  exists o, ends (raw_existential E sc env) (State M j) o /\
    forall m, existential_schedule E sc env m ->
      forall result, ends m (State M j) result <-> result = o.
Proof.
  intros * Fresh Input.
  destruct (raw_return_contract E sc env M j a b T B P Fresh Input) as [o [Run Post]].
  exists o. split;[exact Run|]. intros m Plan result.
  rewrite <- (close_exits _ _ _ _ (existential_exact E sc env M j a b T B P m Fresh Input Plan)).
  split;[|intros ->;exact Run]. intros [d End]. destruct Run as [h Done].
  specialize (End (d+h) ltac:(lia)). rewrite (Done (d+h) ltac:(lia)) in End. now injection End.
Qed.

(* For the actual ordered parameter initializations, copying the body can
   fail before a failing shift. Each order has the full exception contract.
   The raw uniqueness result above concerns operands before initialization. *)
Theorem existential_unit_schedules : forall E sc env M j a b T B P m,
  below j M -> existential_input env M a b T B P ->
  implication_unit_schedule E sc env m ->
  let us := existential_units E sc env (replay_operand (fact_arg E sc env existential_call) m) in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run ->
      pure (NativeCxxOrderBridge.begun_run us run (kernel E universal_id)) M j
        (existential_post T B P) (goal_exception P).
Proof.
  intros * Fresh Input Plan us order Perm. split;[now apply every_order|].
  intros run Outer. apply NativeCxxOrderBridge.pure_begun. intros n Le.
  destruct (existential_prepared E sc env M n a b T B P
    (replay_operand (fact_arg E sc env existential_call) m)
    (below_later _ _ _ Fresh Le) Input eq_refl
    (fun h L => nested_implication_units E sc env M h a b T B P m
      (below_later _ _ _ Fresh (Nat.le_trans _ _ _ Le L)) Input Plan)) as [_ Every].
  exact (proj2 (Every order Perm) run Outer).
Qed.

Theorem existential_unit_choices : forall E sc env first,
  Permutation first (fact_args E sc env shift_args) ->
  exists right, shift_schedule E sc env right /\
    let us := implication_units E sc env (replay_operand (fact_arg E sc env premise_right) right) in
    forall order, Permutation order us ->
      (exists run, arranged rv us order run) /\
      forall run, arranged rv us order run ->
        implication_unit_schedule E sc env (NativeCxxOrderBridge.begun_run us run (kernel E premise_imp)).
Proof.
  intros * Perm. destruct (implication_choices E sc env first Perm) as (right & Shift & _).
  exists right. split; [exact Shift|]. intros us order Reorder.
  split;[now apply every_order|]. intros run Plan.
  exists right,order,run. now split;[|split].
Qed.
