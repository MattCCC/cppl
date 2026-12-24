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
From CppL Require Import NativeKernelQuantifierFinish NativeKernelPredicateRuns.
From CppL Require Import NativeKernelQuantifierFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition quantify_with a P (k : environment -> exec rv) :=
  with_cell (enc_of_prop P) (fun b => k (quant_env a b)).

(* The body of all2 or all3, each of its two calls run by the interpreter or
   with its operands in an order of its own. The second call is asked about for
   every place that the object of `inner` may get. *)
Definition quant_plan E sc env triple (m : exec rv) :=
  exists first rest,
    predicate_run E sc env (quant_inner triple) (quant_tail triple) first /\
    (forall c, let names := named_env c env in
      predicate_run E sc names universal_id quant_args (rest names)) /\
    m = named_statement E env first rest.

Lemma named_runs : forall E env (m : exec rv) (rest : environment -> exec rv) P Q X s,
  wp m (fun t r => r = RVal (enc_of_prop P) /\
      wp (rest (named_env (at_cell (next t)) env)) (popping (next t) Q) (popping (next t) X)
        (State ((next t,Cell 0 (enc_of_prop P)) :: memory t) (S (next t)))) X s ->
  wp (named_statement E env m rest) Q X s.
Proof.
  intros * Run. unfold named_statement. apply wp_chain,wp_chain.
  eapply wp_mono;[exact Run| |].
  - intros [M n] r [-> Rest].
    eapply wp_now;[intros d;apply statement_into|]. apply wp_cell. exact Rest.
  - intros t e Post. exact Post.
Qed.

(* From the store in which `p` holds a statement the block ends with the
   statement under both binders, or under all three, or raises only what the
   platform refuses. Either way `p` is moved from and `inner` is gone. *)
Theorem quant_block : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> quant_local env M a i w s ->
  forall m, quant_plan E sc env triple m ->
  wp m (outer_result M i g j triple w s P) (moved_exception M i g j) (State (quant_heap M i g P) j).
Proof.
  intros * B L W Fit Resolve Local m (first & rest & First & Rest & ->).
  destruct (inner_orders E sc env M j a i g w s P triple B L W Fit Resolve Local) as [Source Orders].
  apply (named_runs E env first rest (inner_prop triple w s P)).
  assert (Run : wp first (moved_result M i g j (RVal (enc_of_prop (inner_prop triple w s P))))
      (moved_exception M i g j) (State (quant_heap M i g P) j)).
  { destruct First as [Eq|(order & run & Arr & Eq)];rewrite Eq;[exact Source|].
    apply NativeCxxOrderBridge.wp_begun. unfold NativeCxxOrderBridge.started.
    rewrite (inner_moves E sc env M a i w s triple Local).
    exact (proj2 (Orders order (arrangement_permutation _ _ _ _ Arr)) run Arr). }
  eapply wp_mono;[exact Run| |].
  - intros [N k] r [Mem [Le Val]]. cbn [memory next] in *. subst N. split;[exact Val|].
    destruct (quant_named env M a i g w s j k B L Le Local) as [Named Fresh].
    destruct (quant_orders E sc (named_env (at_cell k) env) (spent_heap M i g) (S k) a k 0 w s P triple
      (below_later _ _ _ Fresh (Nat.le_succ_diag_r k)) (Nat.lt_succ_diag_r k) W Fit Resolve Named)
      as [Outer Every].
    specialize (Rest (at_cell k)). cbv zeta in Rest.
    assert (Last : wp (rest (named_env (at_cell k) env))
        (outer_result (spent_heap M i g) k 0 (S k) triple w s P)
        (moved_exception (spent_heap M i g) k 0 (S k))
        (State (quant_heap (spent_heap M i g) k 0 (inner_prop triple w s P)) (S k))).
    { destruct Rest as [Eq|(order & run & Arr & Eq)];rewrite Eq;[exact Outer|].
      apply NativeCxxOrderBridge.wp_begun. unfold NativeCxxOrderBridge.started. rewrite quant_moves.
      exact (proj2 (Every order (arrangement_permutation _ _ _ _ Arr)) run Arr). }
    eapply wp_mono;[exact Last| |].
    + intros [N m] x [Same [Ge Eq]]. cbn [memory next] in *. subst N.
      split;[reflexivity|]. split;[reflexivity|]. split;[cbn [next];lia|exact Eq].
    + intros [N m] e [Same [Ge Only]]. cbn [memory next] in *. subst N.
      split;[reflexivity|]. split;[reflexivity|]. split;[cbn [next];lia|exact Only].
  - intros t e Post. exact Post.
Qed.

Theorem quantify_frame : forall E sc M n a w s P triple,
  below n M -> fetch M a = Some (V_int w s) -> fits_width w -> prop_fits P ->
  type_resolves sc ->
  forall k : environment -> exec rv,
    let env := quant_env a (at_cell n) in
    quant_plan E sc env triple (k env) ->
    pure (quantify_with a P k) M n (eq (RVal (enc_of_prop (outer_prop triple w s P)))) only_allocation.
Proof.
  intros * B Get W Fit Resolve k env Plan.
  apply release_moved.
  exact (quant_block E sc env M (S n) a n 0 w s P triple
    (below_later _ _ _ B (Nat.le_succ_diag_r n)) (Nat.lt_succ_diag_r n) W Fit Resolve
    (quant_parameter M n a w s B Get) (k env) Plan).
Qed.

(* Both functions of the text: their parameters, their body, whose block
   quant_block_runs gives in this scope, and what the body does in the frame of
   the parameters. *)
Theorem quantified_body : forall E M n a w s P triple,
  below n M -> fetch M a = Some (V_int w s) -> fits_width w -> prop_fits P ->
  exists f, kernel_function (ints_quant triple) = Some f /\ fn_params f = quant_parameters /\
    fn_body f = Some (quant_stmt triple) /\ prop_fits (outer_prop triple w s P) /\
    declares_proposition (scope_of f) /\
    forall k : environment -> exec rv, let env := quant_env a (at_cell n) in
    quant_plan E (scope_of f) env triple (k env) ->
    pure (quantify_with a P k) M n (eq (RVal (enc_of_prop (outer_prop triple w s P)))) only_allocation.
Proof.
  intros * B Get W Fit. destruct (quant_source triple) as (f & Find & Args & Code & Resolve).
  exists f. split;[exact Find|]. split;[exact Args|]. split;[exact Code|].
  split;[exact (quantified_fit w s P triple W Fit)|].
  split;[exact (quant_class triple f Find)|].
  exact (quantify_frame E (scope_of f) M n a w s P triple B Get W Fit Resolve).
Qed.
