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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition existential_outer := [existential_field "binder";existential_call].
Definition existential_conclusion T B P := PAll T (existential_statement B P).
Definition existential_post T B P r :=
  goal_shifted P = Some (pshift 1 0 P) /\ states (existential_conclusion T B P) r.

Lemma existential_finish : forall E M n a T B P,
  below n M -> fetch M (member a F_binder) = Some (enc_ty T) -> ty_fits T ->
  forall t y, returns M n (implication_result B P) t y ->
  wp (kernel E universal_id [RLoc (member a F_binder);y])
    (returns M n (existential_post T B P)) (returns M n (goal_exception P)) t.
Proof.
  intros * Fresh Get Fit [N j] y [Heap [Le [OK [-> Good]]]]. cbn in Heap,Le. subst N.
  pose proof (proposition_all_spec E (RLoc (member a F_binder))
    (RVal (enc_of_prop (existential_statement B P))) T (existential_statement B P)
    M j (below_later _ _ _ Fresh Le) Get eq_refl Fit Good) as Call.
  eapply wp_pure;[exact Call| |].
  - intros m r Ge Out.
    exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le Ge) (conj OK (conj Out (conj Fit Good))))).
  - intros m e Ge X.
    exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le Ge) (or_introl X))).
Qed.

Lemma existential_plain_outer : forall E sc env M j a b T B P,
  below j M -> existential_input env M a b T B P ->
  pure (in_turn false (fact_args E sc env existential_outer) (kernel E universal_id))
    M j (existential_post T B P) (goal_exception P).
Proof.
  intros * Fresh Input.
  destruct (existential_binder E sc env M a b T B P Input) as [[_ Read] Get].
  pose proof (proj1 (existential_orders E sc env M j a b T B P Fresh Input)) as Imp.
  destruct Input as [_ [_ [_ [_ [Fit _]]]]].
  apply wp_chain. eapply wp_now;[exact (fun d => Read d j)|]. apply wp_chain.
  eapply wp_mono;[exact Imp| |].
  - exact (existential_finish E M j a T B P Fresh Get Fit).
  - intros t e X. exact X.
Qed.

Theorem existential_outer_depth : forall E sc env M j a b T B P,
  below j M -> existential_input env M a b T B P ->
  @same_depth_orders rv E (fact_args E sc env existential_outer) (State M j).
Proof.
  intros * Fresh Input.
  destruct (existential_binder E sc env M a b T B P Input) as [[_ Read] Get].
  pose proof (proj1 (existential_orders E sc env M (S j) a b T B P
    (below_later j (S j) M Fresh ltac:(lia)) Input)) as Imp.
  refine (member_orders rv E (fact_arg E sc env (existential_field "binder"))
    (fact_arg E sc env existential_call) (State M j) (RLoc (member a F_binder))
    (returns M (S j) (implication_result B P)) (returns M (S j) (goal_exception P))
    eq_refl eq_refl eq_refl eq_refl _ Imp _).
  - exists 0. intros. apply Read.
  - intros [N n] y [Heap _]. cbn in Heap. subst N.
    exists 0. intros. apply Read.
Qed.

Theorem existential_return_spec : forall E sc env M j a b T B P,
  below j M -> existential_input env M a b T B P ->
  pure (act (fact_arg E sc env existential_return)) M j
    (existential_post T B P) (goal_exception P).
Proof.
  intros * Fresh Input.
  pose proof (existential_outer_depth E sc env M j a b T B P Fresh Input) as Same.
  pose proof (existential_plain_outer E sc env M (S j) a b T B P
    (below_later j (S j) M Fresh ltac:(lia)) Input) as Plain.
  assert (Weak : forall X (Q : X -> Prop) t x, returns M (S j) Q t x -> returns M j Q t x)
    by (intros * (H & L & R);split;[exact H|split;[lia|exact R]]).
  unfold existential_return,fact_arg,argument_role. cbn [operand_of act]. rewrite eval_function.
  eapply wp_mono;[exact (proj1 (same_depth_posts rv _ _ _ Same (kernel E universal_id) _ _ Plain))|
    exact (Weak _ _)|exact (Weak _ _)].
Qed.
