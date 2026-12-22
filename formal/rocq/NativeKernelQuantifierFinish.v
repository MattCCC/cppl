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
From CppL Require Import NativeKernelDynamicSchedule.
From CppL Require Import NativeKernelDynamicParts.
From CppL Require Import NativeKernelNanLocals NativeKernelScaleSites NativeKernelRowOwners.
From CppL Require Import NativeKernelNanSites.
From CppL Require Import NativeKernelNanTests.
From CppL Require Import NativeKernelNanPlans NativeKernelNestedRowResults.
From CppL Require Import NativeKernelNanCases.
From CppL Require Import NativeKernelPredicatePartition NativeKernelScalePartition NativeKernelPredicateSelection NativeKernelCheckPartition.
From CppL Require Import NativeKernelNanPartition NativeKernelPairReplay NativeKernelTwoEvaluations NativeKernelBracedInteger NativeKernelRecursiveExits NativeKernelQuantifierMove.
From CppL Require Import NativeKernelQuantifierSites NativeKernelMaskedOperand.
From CppL Require Import NativeKernelQuantifierReads.
From CppL Require Import NativeKernelQuantifierTail NativeKernelFactoryTypeCalls.
From CppL Require Import NativeKernelQuantifierAction NativeKernelSpendingOrders NativeKernelSpendingTrials.
From CppL Require Import NativeKernelQuantifierReplay.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition outer_prop triple w s P := PAll (TInt w s) (inner_prop triple w s P).
Definition outer_result M i g j triple w s P :=
  moved_result M i g j (RVal (enc_of_prop (outer_prop triple w s P))).

Lemma quantified_fit : forall w s P triple,
  fits_width w -> prop_fits P -> prop_fits (outer_prop triple w s P).
Proof. intros * W Fit. destruct triple;repeat split;assumption. Qed.

Lemma quant_finish : forall E M j i g w s P triple t r,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  moved_result M i g j (RVal (enc_of_prop (inner_prop triple w s P))) t r ->
  wp (kernel E universal_id [RVal (enc_ty (TInt w s));r])
    (outer_result M i g j triple w s P) (moved_exception M i g j) t.
Proof.
  intros * B L W Fit [Mem [Le ->]]. destruct t as [N k]. cbn in Mem,Le. subst N.
  assert (After : below k (spent_heap M i g)).
  { exact (below_later _ _ _ (below_cons j i (Cell g VMoved) M B L) Le). }
  pose proof (quantified_fit w s P triple W Fit) as [Ty Inner].
  pose proof (proposition_all_spec E (RVal (enc_ty (TInt w s)))
    (RVal (enc_of_prop (inner_prop triple w s P))) (TInt w s) (inner_prop triple w s P) _ _ After eq_refl eq_refl Ty Inner) as Post.
  eapply wp_pure;[exact Post| |].
  - intros m Val Ge Eq. exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le Ge) Eq)).
  - intros m e Ge X. exact (conj eq_refl (conj (Nat.le_trans _ _ _ Le Ge) X)).
Qed.

Theorem quant_unwatched : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> quant_local env M a i w s ->
  wp (in_turn false (fact_args E sc env (quant_args triple)) (kernel E universal_id))
    (outer_result M i g j triple w s P) (moved_exception M i g j) (State (quant_heap M i g P) j).
Proof.
  intros * B L W Fit Resolve Local.
  pose proof (proj1 (local_reads env M a i w s g P Local)) as Get.
  pose proof (proj2 (quant_type_read E sc env _ a i w s Resolve (proj1 Local) Get)) as Read.
  apply wp_chain. eapply wp_now;[exact (fun d => Read d j)|]. apply wp_chain.
  eapply wp_mono;[exact (quant_action_spec E sc env M j a i g w s P triple B L W Fit Resolve Local)| |].
  - intros t r Post. exact (quant_finish E M j i g w s P triple t r B L W Fit Post).
  - intros t e X. exact X.
Qed.

Theorem quant_orders : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> quant_local env M a i w s ->
  let k := kernel E universal_id in
  let st := State (quant_heap M i g P) j in
  let Q := outer_result M i g j triple w s P in
  let X := moved_exception M i g j in
  wp (recursive_source E sc env universal_id (quant_args triple)) Q X st /\
  all_orders (fact_args E sc env (quant_args triple)) k Q X st.
Proof.
  intros * B L W Fit Resolve Local k st Q X.
  pose proof (quant_agreement E sc env M j a i g w s P triple B L W Fit Resolve Local) as Same.
  pose proof (quant_unwatched E sc env M j a i g w s P triple B L W Fit Resolve Local) as Plain.
  pose proof (same_depth_posts rv _ _ _ Same k Q X) as Posts. rewrite quant_moves in Posts.
  destruct (Posts Plain) as [Source Orders].
  split;[unfold recursive_source;rewrite eval_function;exact Source|].
  intros order Perm. split;[now apply every_order|]. exact (Orders order).
Qed.
