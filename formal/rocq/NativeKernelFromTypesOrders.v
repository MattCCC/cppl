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
From CppL Require NativeCxxUnitRules.
From CppL Require Import NativeKernelFloatFactoryStrategy NativeKernelFactoryRoutes NativeKernelFloatFactoryResults NativeKernelIntegerFactoryParts NativeKernelPremiseHeap NativeKernelPremisePlaces NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelQuantifierPartition NativeKernelQuantifierSites NativeKernelPropositions NativeKernelSubstitution NativeKernelConnectiveConstructors NativeKernelFactoryTypeCalls NativeKernelBoxedField NativeKernelSpendingOrders NativeKernelCleanActions NativeKernelCleanInterleave NativeKernelTwoEvaluations NativeKernelRecursiveExits NativeKernelRowOwners.
From CppL Require Import CheckedSubstitution.
From CppL Require Import NativeKernelExistentialSite.
From CppL Require Import NativeKernelExistentialReads.
From CppL Require Import NativeKernelGoalShift.
From CppL Require Import NativeKernelExistentialOrders NativeKernelMaskedExact NativeKernelLateReplay NativeKernelMemberOrders.
From CppL Require Import NativeKernelExistentialNested.
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
From CppL Require Import NativeKernelEqualityPartition NativeKernelRemainingChecks NativeKernelIntegerMethod NativeKernelFacts NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelFinalTrial NativeKernelFinalDepth.
From CppL Require Import NativeKernelRowEqualitySites NativeKernelFromTypesSite.
From CppL Require Import NativeKernelFromTypesSpan.
From CppL Require Import NativeTypeAdmission.
From CppL Require Import NativeKernelFromTypesInputs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition convert_post k F w s := fitting_row (FloatFacts.float_row k [TFloat F;TInt w s]).

Lemma convert_finish : forall E M n r p k F w s,
  below n M -> fetch M r = Some (V_index k) -> fetch M p = Some (V_fmt F) ->
  fits_index k -> fits_width w ->
  forall t y, returns M n (refers M (V_int w s)) t y ->
  wp (kernel E convert_row_id [RLoc r;RLoc p;y])
    (returns M n (convert_post k F w s)) (returns M n only_allocation) t.
Proof.
  intros * B Row Format K W [N j] y [Heap [Le [c [-> Get]]]]. cbn in Heap,Le. subst N.
  pose proof (float_row_from_spec E (RLoc r) (RLoc p) c k F w s M j
    (below_later _ _ _ B Le) Row Format Get K W) as Body.
  eapply wp_pure;[exact Body| |];intros m x Ge X;
    exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le Ge) X)).
Qed.

Lemma convert_plain : forall E sc env M j r z p t k F w s,
  below j M -> convert_input env M r z p t k F w s ->
  pure (in_turn false (fact_args E sc env convert_args) (kernel E convert_row_id))
    M j (convert_post k F w s) only_allocation.
Proof.
  intros * B Input.
  destruct (convert_reads E sc _ _ _ _ _ _ _ _ _ _ Input)
    as ([_ Row] & [_ Field] & Format & q & Read & Get).
  destruct Input as (Name & Index & _ & _ & _ & _ & _ & K & W).
  rewrite (convert_roles E sc env r Name).
  apply wp_chain. eapply wp_now;[exact (fun d => Row d j)|].
  apply wp_chain. eapply wp_now;[exact (fun d => Field d j)|].
  apply wp_chain. eapply wp_mono.
  - exact (int_method_read E sc env M second_type q w (sign_number s) j Read Get B j (le_n j)).
  - exact (convert_finish E M j r (member p F_format) k F w s B Index Format K W).
  - intros u e X. exact X.
Qed.

Theorem convert_raw_orders : forall E sc env M j r z p t k F w s,
  below j M -> convert_input env M r z p t k F w s ->
  pure (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
    (kernel E) sc env None convert_row_id convert_args) M j
    (convert_post k F w s) only_allocation /\
  all_orders (fact_args E sc env convert_args) (kernel E convert_row_id)
    (returns M j (convert_post k F w s)) (returns M j only_allocation) (State M j).
Proof.
  intros * Fresh Input.
  assert (Plain : forall n, j <= n ->
    wp (in_turn false (fact_args E sc env convert_args) (kernel E convert_row_id))
      (returns M j (convert_post k F w s)) (returns M j only_allocation) (State M n)).
  { intros n Le.
    eapply wp_pure;[exact (convert_plain E sc env M n r z p t k F w s
      (below_later _ _ _ Fresh Le) Input)| |];intros m x Ge Good;
      exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le Ge) Good)). }
  split.
  - assert (Begun : wp (in_turn false (fact_args E sc env convert_args) (kernel E convert_row_id))
      (returns M j (convert_post k F w s)) (returns M j only_allocation)
      (NativeCxxOrderBridge.started (fact_args E sc env convert_args) (State M j))).
    { destruct (NativeCxxOrderBridge.started_state (fact_args E sc env convert_args) M j)
        as (n & -> & Le). exact (Plain n Le). }
    pose proof (convert_depth E sc env M j r z p t k F w s Fresh Input) as Same.
    destruct (same_depth_posts rv _ _ _ Same (kernel E convert_row_id) _ _ Begun) as [Source _].
    exact Source.
  - intros order Perm. split;[now apply every_order|]. intros run Plan.
    destruct (convert_turn E sc env M r z p t k F w s Input) as [h Turn].
    destruct (Plain j (le_n j)) as [o [[b End] Post]]. exists o. split;[|exact Post].
    exists (h+b). intros d Ge.
    rewrite (Turn d ltac:(lia) order run Plan (kernel E convert_row_id) (State M j) (conj eq_refl Fresh)).
    apply End. lia.
Qed.

Definition convert_units E sc env :=
  [value_unit E kernel_layout (fact_arg E sc env (EId "row" []))
     (NativeCxxUnits.ByValue (RInt (KU 32)));
   value_unit E kernel_layout (fact_arg E sc env row_format)
     (NativeCxxUnits.ByValue (REnum E_FloatFormat));
   value_unit E kernel_layout (fact_arg E sc env convert_last) NativeCxxUnits.ByReference].

Lemma convert_unit_orders : forall E sc env M j r z p t k F w s,
  below j M -> convert_input env M r z p t k F w s ->
  ordered_post E M j convert_row_id (convert_units E sc env) (convert_post k F w s).
Proof.
  intros * B Input.
  destruct (convert_reads E sc _ _ _ _ _ _ _ _ _ _ Input)
    as ([_ Row] & [_ Field] & Format & q & Read & Get).
  destruct Input as (_ & Index & _ & _ & _ & _ & _ & K & W).
  apply (orders_post _ _ _ _ _ _
    [eq (RVal (V_index k)); eq (RVal (V_fmt F)); refers M (V_int w s)]).
  - constructor.
    + intros n Le. apply (wp_now _ _ (State M n) (RVal (V_index k))); [|exact (conj eq_refl (conj (le_n _) eq_refl))].
      intros d. cbn [value_unit NativeCxxUnits.unit_of act]. unfold chain at 1. rewrite Row.
      cbv beta iota zeta delta [NativeCxxUnits.settle into chain obtain load memory]. rewrite Index.
      change (Some (Returned (State M n) (RVal (VInt (KU 32) (convert (KU 32) (Z.of_nat k))))) =
              Some (Returned (State M n) (RVal (V_index k)))).
      rewrite convert_in_kind; [reflexivity|]. unfold fits_index in K. range.
    + constructor.
      * intros n Le. apply (wp_now _ _ (State M n) (RVal (V_fmt F))); [|exact (conj eq_refl (conj (le_n _) eq_refl))].
        intros d. cbn [value_unit NativeCxxUnits.unit_of act]. unfold chain at 1. rewrite Field.
        cbv beta iota zeta delta [NativeCxxUnits.settle into chain obtain load memory]. now rewrite Format.
      * constructor; [|constructor]. intros n Le. apply NativeCxxUnitRules.wp_unit_reference.
        exact (int_method_read E sc env M second_type q w (sign_number s) j Read Get B n Le).
  - reflexivity.
  - intros m rs Le Values. inversion Values; subst. match goal with
    | H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H end.
    match goal with | H : Forall2 _ (_ :: _) _ |- _ => inversion H; subst; clear H end.
    match goal with | H : Forall2 _ [] _ |- _ => inversion H; subst end.
    match goal with | H : refers M _ _ |- _ => destruct H as (c & -> & Fetch);
      exact (float_row_from_spec E (RVal (V_index k)) (RVal (V_fmt F)) c k F w s M m
        (below_later _ _ _ B Le) eq_refl eq_refl Fetch K W) end.
Qed.

Theorem convert_orders : forall E sc env M j r z p t k F w s,
  below j M -> convert_input env M r z p t k F w s ->
  pure (recursive_source E sc env convert_row_id convert_args) M j
    (convert_post k F w s) only_allocation /\
  all_orders (fact_args E sc env convert_args) (kernel E convert_row_id)
    (returns M j (convert_post k F w s)) (returns M j only_allocation) (State M j).
Proof.
  intros * Fresh Input.
  split; [|exact (proj2 (convert_raw_orders E sc env M j r z p t k F w s Fresh Input))].
  pose proof (proj1 (convert_unit_orders E sc env M j r z p t k F w s Fresh Input)) as Run.
  destruct Input as [[ty [Obj | Ref]] _]; unfold recursive_source; rewrite eval_function;
    unfold convert_args,convert_prefix; cbn [app filter roles_in drops_self]; [rewrite Obj|rewrite Ref]; exact Run.
Qed.
