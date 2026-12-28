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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition premise_pair E sc env (right : exec rv) :=
  [fact_arg E sc env premise_left;replay_operand (fact_arg E sc env premise_right) right].

Definition shift_schedule E sc env (right : exec rv) :=
  exists order run, arranged rv (fact_args E sc env shift_args) order run /\
    right = run (kernel E premise_shift).

Definition implication_schedule E sc env (m : exec rv) :=
  exists right order run, shift_schedule E sc env right /\
    arranged rv (premise_pair E sc env right) order run /\
    m = (fun d s => run (kernel E premise_imp) d (State (memory s) (S (next s)))).

Lemma shift_schedule_exact : forall E sc env M j b right,
  cell_named env "goal" b -> shift_schedule E sc env right ->
  close_from (State M j) (act (fact_arg E sc env premise_right)) right.
Proof.
  intros * Name (order & run & Plan & ->). exists 0. intros d _.
  symmetry. exact (goal_shift_orders E sc env M j b Name order run Plan d).
Qed.

Theorem implication_schedule_exact : forall E sc env M j a b T B P m,
  below j M -> existential_input env M a b T B P ->
  implication_schedule E sc env m ->
  close_from (State M j) (raw_implication E sc env) m.
Proof.
  intros * Fresh Input (right & order & run & Shift & Outer & ->).
  destruct (existential_box E sc env M a b T B P Input) as (q & Get & Root & Read).
  assert (Safe : ends (act (fact_arg E sc env premise_left)) (State M (S j))
    (Returned (State M (S j)) (RLoc q))) by (exists 2;intros;now apply Read).
  pose proof (shift_schedule_exact E sc env M (S j) b right (proj1 (proj2 (proj2 Input))) Shift) as Eq.
  pose proof (existential_depth E sc env M j a b T B P Fresh Input) as Depth.
  destruct (late_replay rv E (fact_arg E sc env premise_left) (fact_arg E sc env premise_right) right
    (State M j) (RLoc q) Safe Eq Depth order run Outer (kernel E premise_imp)) as [h Same].
  exists h. exact Same.
Qed.

Theorem nested_implication : forall E sc env M j a b T B P m,
  below j M -> existential_input env M a b T B P ->
  implication_schedule E sc env m ->
  pure m M j (implication_result B P) (goal_exception P).
Proof.
  intros * Fresh Input Plan.
  exact (close_wp _ _ _ _ (implication_schedule_exact E sc env M j a b T B P m Fresh Input Plan)
    _ _ (proj1 (existential_raw_orders E sc env M j a b T B P Fresh Input))).
Qed.

Lemma implication_choices : forall E sc env first,
  Permutation first (fact_args E sc env shift_args) ->
  exists right, shift_schedule E sc env right /\
    forall second, Permutation second (premise_pair E sc env right) ->
      exists run, arranged rv (premise_pair E sc env right) second run /\
        implication_schedule E sc env
          (fun d s => run (kernel E premise_imp) d (State (memory s) (S (next s)))).
Proof.
  intros * Perm. destruct (every_order rv _ _ Perm) as [inner Left].
  exists (inner (kernel E premise_shift)).
  assert (Shift : shift_schedule E sc env (inner (kernel E premise_shift)))
    by (exists first,inner;now split).
  split;[exact Shift|]. intros second Reorder.
  destruct (every_order rv _ _ Reorder) as [run Right]. exists run. split;[exact Right|].
  exists (inner (kernel E premise_shift)),second,run. now split;[|split].
Qed.

(* A prepared schedule initializes the left operand in the order actually
   selected. The copy may itself ask for storage. *)
Definition implication_unit_schedule E sc env (m : exec rv) :=
  exists right order run, shift_schedule E sc env right /\
    let us := implication_units E sc env (replay_operand (fact_arg E sc env premise_right) right) in
    arranged rv us order run /\ m = NativeCxxOrderBridge.begun_run us run (kernel E premise_imp).

Theorem nested_implication_units : forall E sc env M j a b T B P m,
  below j M -> existential_input env M a b T B P ->
  implication_unit_schedule E sc env m ->
  pure m M j (implication_result B P) (goal_exception P).
Proof.
  intros * Fresh Input (right & order & run & Shift & Outer & ->).
  pose proof Input as [_ [_ [Goal [Val [_ [_ Fit]]]]]].
  apply NativeCxxOrderBridge.pure_begun. intros n Le.
  assert (Read : forall h, n <= h -> pure right M h (goal_value P) (goal_exception P)).
  { intros h L. exact (close_wp _ _ _ _ (shift_schedule_exact E sc env M h b right Goal Shift)
      _ _ (goal_shift_spec E sc env M h b P
        (below_later _ _ _ Fresh (Nat.le_trans _ _ _ Le L)) Goal Val Fit)). }
  destruct (implication_prepared E sc env M n a b T B P
    (replay_operand (fact_arg E sc env premise_right) right)
    (below_later _ _ _ Fresh Le) Input eq_refl Read) as [_ Every].
  exact (proj2 (Every order (arrangement_permutation _ _ _ _ Outer)) run Outer).
Qed.
