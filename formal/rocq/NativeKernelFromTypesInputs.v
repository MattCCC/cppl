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
From CppL Require Import NativeKernelNanPartition NativeKernelExistentialFinish NativeKernelExistentialSchedule.
From CppL Require Import NativeKernelEqualityPartition NativeKernelRemainingChecks NativeKernelIntegerMethod NativeKernelFacts NativeKernelRelativeOrder NativeKernelRelativeDepth NativeKernelRelativeReads NativeKernelRelativeTrials NativeKernelFinalTrial NativeKernelFinalDepth.
From CppL Require Import NativeKernelRowEqualitySites NativeKernelFromTypesSite.
From CppL Require Import NativeKernelFromTypesSpan.
From CppL Require Import NativeTypeAdmission.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition floating_object F := VObj C_FloatType [(F_format,V_fmt F)].
Definition convert_input env M r z p t k F w s :=
  cell_named env "row" r /\ fetch M r = Some (V_index k) /\
  cell_named env "floating" z /\ fetch M z = Some (VPtr (Some p)) /\
  fetch M p = Some (floating_object F) /\
  cell_named env "types" t /\
  (exists base before after,
    pair_window M t base before after (enc_ty (TFloat F)) (enc_ty (TInt w s))) /\
  fits_index k /\ fits_width w.

Definition prefix_parameters E sc env :=
  [fact_arg E sc env (EId "row" []);fact_arg E sc env row_format].

Lemma convert_roles : forall E sc env r,
  cell_named env "row" r ->
  fact_args E sc env convert_args =
    prefix_parameters E sc env ++ [fact_arg E sc env convert_last].
Proof.
  intros * [ty [Obj|Ref]];unfold convert_args,convert_prefix,fact_args,call_roles;
    cbn [app roles_in drops_self];first [now rewrite Obj|now rewrite Ref].
Qed.

Lemma convert_trial : forall E sc env,
  final_trial (prefix_parameters E sc env) (fact_arg E sc env convert_last).
Proof. intros. split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|repeat constructor]. Qed.

Lemma convert_reads : forall E sc env M r z p t k F w s, convert_input env M r z p t k F w s ->
  named_argument E sc env M (EId "row" []) (RLoc r) /\
  named_argument E sc env M row_format (RLoc (member p F_format)) /\
  fetch M (member p F_format) = Some (V_fmt F) /\
  exists q, named_argument E sc env M second_type (RLoc q) /\
    fetch M q = Some (enc_type (RawInt w (sign_number s))).
Proof.
  intros * (Row & Index & Float & Ptr & Object & Name & (base & before & after & Window) & K & W).
  split;[exact (named_cell E sc env M "row" r ltac:(discriminate) Row)|].
  split;[exact (named_arrow_cell E sc env M "floating" "format" F_format z p
    ltac:(discriminate) eq_refl eq_refl Float Ptr)|].
  split;[exact (fetch_member M p F_format _ (V_fmt F) Object eq_refl)|].
  destruct (span_second E sc env M t base before after _ _ Name Window) as (q & Get & _ & At).
  exists q. exact (conj At Get).
Qed.

Theorem convert_depth : forall E sc env M j r z p t k F w s,
  below j M -> convert_input env M r z p t k F w s ->
  @same_depth_orders rv E (fact_args E sc env convert_args) (State M j).
Proof.
  intros * B Input.
  destruct (convert_reads E sc _ _ _ _ _ _ _ _ _ _ Input)
    as (Row & Field & _ & q & Read & Get).
  rewrite (convert_roles E sc env r (proj1 Input)).
  assert (Stable : Forall (stable_read (live_heap M)) (prefix_parameters E sc env)).
  { constructor;[apply stable_constant;exact (named_constant _ _ _ _ _ _ Row)|].
    constructor;[apply stable_constant;exact (named_constant _ _ _ _ _ _ Field)|constructor]. }
  destruct (final_trial_orders rv E (live_heap M) _ _ (convert_trial E sc env) Stable
    (integer_method_stable E sc env M second_type q w (sign_number s) Read Get)) as [h Same].
  exists h. intros d Ge order run Plan body.
  exact (Same d Ge order run Plan body (State M j) (conj eq_refl B)).
Qed.
