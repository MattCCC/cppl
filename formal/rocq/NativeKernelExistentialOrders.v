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
From CppL Require Import NativeKernelQuantifiedConstruction.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition existential_statement B P := PImp B (pshift 1 0 P).
Definition implication_result B P r :=
  goal_shifted P = Some (pshift 1 0 P) /\ states (existential_statement B P) r.

Lemma implication_shifted : forall E M n q B P,
  below n M -> fetch M q = Some (enc_of_prop B) -> prop_fits B ->
  forall t y, returns M n (goal_value P) t y ->
  wp (kernel E premise_imp [RLoc q;y]) (returns M n (implication_result B P))
    (returns M n (goal_exception P)) t.
Proof.
  intros * Fresh Get Fit [N j] y [Heap [Le Value]]. cbn in Heap,Le. subst N.
  destruct (goal_shift_success _ _ Value) as [OK [-> Good]].
  pose proof (implication_spec E (RLoc q) (RVal (enc_of_prop (pshift 1 0 P))) B (pshift 1 0 P)
    M j (below_later _ _ _ Fresh Le) Get eq_refl Fit Good) as Call.
  eapply wp_pure;[exact Call| |].
  - intros m r Ge Out.
    exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le Ge) (conj OK (conj Out (conj Fit Good))))).
  - intros m e Ge X.
    exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le Ge) (or_introl X))).
Qed.

Theorem existential_depth : forall E sc env M j a b T B P,
  below j M -> existential_input env M a b T B P ->
  @same_depth_orders rv E (fact_args E sc env existential_args) (State M j).
Proof.
  intros * Fresh Input.
  destruct (existential_box E sc env M a b T B P Input) as (q & Get & Root & Read).
  destruct Input as [_ [_ [Goal [Val [_ [_ Fit]]]]]].
  pose proof (goal_shift_spec E sc env M (S j) b P (below_later j (S j) M Fresh ltac:(lia))
    Goal Val Fit) as Shift.
  refine (clean_interleaved rv E (fact_arg E sc env premise_left) (fact_arg E sc env premise_right)
    (State M j) (RLoc q) _ _ (conj eq_refl eq_refl) (conj eq_refl eq_refl) _ Shift _).
  - exists 2. intros d Ge. exact (Read d (S j) Ge).
  - intros [N n] y [Heap _]. cbn in Heap. subst N.
    exists 2. intros d Ge. exact (Read d n Ge).
Qed.

Lemma existential_plain : forall E sc env M j a b T B P,
  below j M -> existential_input env M a b T B P ->
  pure (in_turn false (fact_args E sc env existential_args) (kernel E premise_imp))
    M j (implication_result B P) (goal_exception P).
Proof.
  intros * Fresh Input.
  destruct (existential_box E sc env M a b T B P Input) as (q & Get & Root & Read).
  destruct Input as [_ [_ [Goal [Val [_ [Body Fit]]]]]].
  apply wp_chain. exists (Returned (State M j) (RLoc q)). split.
  - exists 2. intros d Ge. exact (Read d j Ge).
  - apply wp_chain. eapply wp_mono;[exact (goal_shift_spec E sc env M j b P Fresh Goal Val Fit)| |].
    + exact (implication_shifted E M j q B P Fresh Get Body).
    + intros t e X. exact X.
Qed.

Definition raw_implication E sc env :=
  operands E false (fact_args E sc env existential_args) (kernel E premise_imp).
Definition implication_units E sc env v :=
  statement_pair E C_Proposition (fact_arg E sc env premise_left) v.

Lemma implication_source : forall E sc env,
  recursive_source E sc env premise_imp existential_args =
    operands E false (implication_units E sc env (fact_arg E sc env premise_right))
      (kernel E premise_imp).
Proof. reflexivity. Qed.

Theorem implication_prepared : forall E sc env M j a b T B P v,
  below j M -> existential_input env M a b T B P ->
  spent v = [] -> (forall n, j <= n -> pure (act v) M n (goal_value P) (goal_exception P)) ->
  let us := implication_units E sc env v in
  pure (operands E false us (kernel E premise_imp)) M j (implication_result B P) (goal_exception P) /\
  all_orders us (kernel E premise_imp) (returns M j (implication_result B P))
    (returns M j (goal_exception P)) (State M j).
Proof.
  intros * Fresh Input Clean Shift us.
  destruct (existential_box E sc env M a b T B P Input) as (q & Get & Root & Read).
  destruct Input as [_ [_ [_ [_ [_ [Fit _]]]]]].
  eapply (statement_arguments E M j premise_imp C_Proposition _ v q (enc_of_prop B) (goal_value P)).
  - change (joined (spent v) [] = []). now rewrite Clean.
  - intros n Le. exists 2. intros d D. exact (Read d n D).
  - exact Get.
  - reflexivity.
  - exact (statement_copies B Fit).
  - split;[discriminate|reflexivity].
  - exact Shift.
  - intros r (R & OK & -> & Good). eexists. reflexivity.
  - intros n y Le Value. destruct (goal_shift_success _ _ Value) as [OK [-> Good]].
    eapply wp_pure.
    + exact (implication_spec E (RVal (enc_of_prop B)) (RVal (enc_of_prop (pshift 1 0 P)))
        B (pshift 1 0 P) M n (below_later _ _ _ Fresh Le) eq_refl eq_refl Fit Good).
    + intros m r Ge Out. exact (conj eq_refl (conj Ge (conj OK (conj Out (conj Fit Good))))).
    + intros m e Ge X. exact (conj eq_refl (conj Ge (or_introl X))).
  - intros e Err. now left.
Qed.

Theorem existential_raw_orders : forall E sc env M j a b T B P,
  below j M -> existential_input env M a b T B P ->
  pure (raw_implication E sc env) M j
    (implication_result B P) (goal_exception P) /\
  all_orders (fact_args E sc env existential_args) (kernel E premise_imp)
    (returns M j (implication_result B P)) (returns M j (goal_exception P)) (State M (S j)).
Proof.
  intros * Fresh Input.
  pose proof (existential_depth E sc env M j a b T B P Fresh Input) as Same.
  pose proof (existential_plain E sc env M (S j) a b T B P (below_later j (S j) M Fresh ltac:(lia))
    Input) as Plain.
  destruct (same_depth_posts rv _ _ _ Same (kernel E premise_imp) _ _ Plain) as [Source Orders].
  assert (Weak : forall X (Q : X -> Prop) t x, returns M (S j) Q t x -> returns M j Q t x)
    by (intros * (H & L & R);split;[exact H|split;[lia|exact R]]).
  split.
  - eapply wp_mono;[exact Source|exact (Weak _ _)|exact (Weak _ _)].
  - intros order Perm. split;[now apply every_order|].
    intros run Plan. eapply wp_mono;[exact (Orders order run Plan)|exact (Weak _ _)|exact (Weak _ _)].
Qed.

Theorem existential_orders : forall E sc env M j a b T B P,
  below j M -> existential_input env M a b T B P ->
  pure (recursive_source E sc env premise_imp existential_args) M j
    (implication_result B P) (goal_exception P) /\
  all_orders (fact_args E sc env existential_args) (kernel E premise_imp)
    (returns M j (implication_result B P)) (returns M j (goal_exception P)) (State M (S j)).
Proof.
  intros * Fresh Input. split.
  - rewrite implication_source. pose proof Input as [_ [_ [Goal [Val [_ [_ Fit]]]]]].
    exact (proj1 (implication_prepared E sc env M j a b T B P
      (fact_arg E sc env premise_right) Fresh Input eq_refl
      (fun m Le => goal_shift_spec E sc env M m b P (below_later _ _ _ Fresh Le) Goal Val Fit))).
  - exact (proj2 (existential_raw_orders E sc env M j a b T B P Fresh Input)).
Qed.
