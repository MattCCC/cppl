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

Lemma inner_fit : forall w s P triple,
  fits_width w -> prop_fits P -> prop_fits (inner_prop triple w s P).
Proof. intros * W Fit. destruct triple;repeat split;assumption. Qed.

(* The constructor on the values of the operands: the type, and the object of
   `inner`, which holds the statement that the first call made. The object is
   left moved from on both ways out. *)
Lemma quant_finish : forall E M j i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  wp (kernel E universal_id [RVal (enc_ty (TInt w s));RMove (at_cell i)])
    (outer_result M i g j triple w s P) (moved_exception M i g j)
    (State (quant_heap M i g (inner_prop triple w s P)) j).
Proof.
  intros * B L W Fit.
  pose proof (inner_fit w s P triple W Fit) as Inner.
  refine (forall_moved E w s [(F_node,enc_prop_node (native_of_prop (inner_prop triple w s P)))]
    i g M j _ _ B L W (statement_copies _ Inner) _ _).
  - intros m Ge. exact (conj eq_refl (conj Ge eq_refl)).
  - intros m e Ge X. exact (conj eq_refl (conj Ge X)).
Qed.

Theorem quant_unwatched : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> outer_local env M a i w s ->
  wp (in_turn false (fact_args E sc env quant_args) (kernel E universal_id))
    (outer_result M i g j triple w s P) (moved_exception M i g j)
    (State (quant_heap M i g (inner_prop triple w s P)) j).
Proof.
  intros * B L W Fit Resolve Local.
  destruct (quant_finish E M j i g w s P triple B L W Fit) as [o [[h End] Post]].
  exists o. split;[|exact Post]. exists h. intros d Ge.
  rewrite (proj2 (quant_exact_now E sc env M j a i g w s (inner_prop triple w s P) Resolve Local
    _ _ (source_order rv _) (kernel E universal_id) d)).
  exact (End d Ge).
Qed.

Theorem quant_orders : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> outer_local env M a i w s ->
  let k := kernel E universal_id in
  let st := State (quant_heap M i g (inner_prop triple w s P)) j in
  let Q := outer_result M i g j triple w s P in
  let X := moved_exception M i g j in
  wp (recursive_source E sc env universal_id quant_args) Q X st /\
  all_orders (fact_args E sc env quant_args) k Q X st.
Proof.
  intros * B L W Fit Resolve Local k st Q X.
  pose proof (quant_agreement E sc env M j a i g w s (inner_prop triple w s P) Resolve Local) as Same.
  pose proof (quant_unwatched E sc env M j a i g w s P triple B L W Fit Resolve Local) as Plain.
  pose proof (same_depth_posts rv _ _ _ Same k Q X) as Posts. rewrite quant_moves in Posts.
  destruct (Posts Plain) as [_ Orders].
  split.
  { exact (moving_post "inner" ltac:(discriminate) E sc env M j a i g w s
      (inner_prop triple w s P) false B L W (inner_fit w s P triple W Fit) Resolve Local). }
  intros order Perm. split;[now apply every_order|]. exact (Orders order).
Qed.

(* The call that makes the statement under the outer binder, from the store in
   which `p` holds its own: the value the declaration gives to `inner`. *)
Theorem inner_orders : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> quant_local env M a i w s ->
  let k := kernel E (quant_inner triple) in
  let st := State (quant_heap M i g P) j in
  let Q := moved_result M i g j (RVal (enc_of_prop (inner_prop triple w s P))) in
  let X := moved_exception M i g j in
  wp (recursive_source E sc env (quant_inner triple) (quant_tail triple)) Q X st /\
  all_orders (fact_args E sc env (quant_tail triple)) k Q X st.
Proof.
  intros * B L W Fit Resolve Local k st Q X.
  destruct (local_reads env M a i w s g P Local) as [Get After].
  pose proof (inner_agreement E sc env M j a i g w s P triple Resolve Local) as Same.
  assert (Plain : wp (in_turn false (fact_args E sc env (quant_tail triple)) (kernel E (quant_inner triple)))
      Q X (State (quant_heap M i g P) j)).
  { destruct (quant_callee E M j a i g w s P triple B L W Fit Get After) as [o [[h End] Post]].
    exists o. split;[|exact Post]. exists h. intros d Ge.
    rewrite (proj2 (inner_exact_now E sc env M j a i g w s P triple Resolve Local
      _ _ (source_order rv _) (kernel E (quant_inner triple)) d)).
    exact (End d Ge). }
  pose proof (same_depth_posts rv _ _ _ Same k Q X) as Posts.
  rewrite (inner_moves E sc env M a i w s triple Local) in Posts.
  destruct (Posts Plain) as [_ Orders].
  split; [exact (quant_action_spec E sc env M j a i g w s P triple B L W Fit Resolve Local)|].
  intros order Perm. split;[now apply every_order|]. exact (Orders order).
Qed.
