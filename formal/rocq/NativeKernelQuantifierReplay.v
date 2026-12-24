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
From CppL Require Import NativeKernelMaskedExact.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Two operands of which only the first may act: it gives nothing up and reads
   the same where the object that the second names is taken away. That trial is
   the only one a platform can make, and it cannot be told from the plain run. *)
Definition naming_reads u v name s a N x y :=
  (kind u = Name \/ kind u = Action) /\ kind v = Name /\ spent u = [] /\ spent v = [name] /\
  reads_now name s (RLoc a) /\ without [a] (memory s) = Some N /\
  reads_now (act u) (State N (next s)) x /\ readable N x = true /\
  reads_now (act u) s x /\ reads_now (act v) s y.

Theorem naming_exact : forall A E u v name s a N x y, naming_reads u v name s a N x y ->
  forall order run, arranged A [u;v] order run ->
  forall k d, operands E false [u;v] k d s = run k d s /\ run k d s = k [x;y] d s.
Proof.
  intros * (U & V & Empty & Spent & Addr & Mask & Trial & Whole & L & R) order run Plan k d.
  rewrite (simple_pair_exact _ _ _ _ _ _ L R order run Plan k d).
  split;[|reflexivity].
  exact (masked_pair_exact A E u v name s a N x y U V Empty Spent Addr Mask Trial Whole L R k d).
Qed.

Lemma moving_trials : forall x, x <> "std::is_same_v" ->
  forall E sc env M j a i g w s P triple,
  type_resolves sc -> moving_local x env M a i w s ->
  naming_reads (fact_arg E sc env (quant_first triple)) (fact_arg E sc env (moving_expr x))
    (moving_name x sc env) (State (quant_heap M i g P) j) (at_cell i) (spent_heap M i g)
    (quant_value triple a w s) (RMove (at_cell i)).
Proof.
  intros x Ne E sc env M j a i g w s P triple Resolve Local.
  destruct (moving_reads x env M a i w s g P Local) as [Get After].
  pose proof (proj1 Local) as Names.
  split;[destruct triple;[now left|now right]|]. split;[reflexivity|].
  split;[destruct triple;reflexivity|]. split;[reflexivity|].
  split;[exact (moving_object x sc env _ j a i Names)|].
  split;[exact (quant_mask M i g P)|].
  split;[intros d;exact (proj2 (moving_first_read x E sc env _ a i w s triple Resolve Names After) d j)|].
  split;[exact (quant_whole _ _ _ _ triple After)|].
  split;[intros d;exact (proj2 (moving_first_read x E sc env _ a i w s triple Resolve Names Get) d j)|].
  exact (moving_read x Ne E sc env _ j a i Names).
Qed.

(* The two operands of the call that binds the statement under the outer binder. *)
Lemma quant_trials : forall E sc env M j a i g w s P,
  type_resolves sc -> outer_local env M a i w s ->
  naming_reads (fact_arg E sc env quant_type) (fact_arg E sc env moved_inner)
    (moving_name "inner" sc env) (State (quant_heap M i g P) j) (at_cell i) (spent_heap M i g)
    (RVal (enc_ty (TInt w s))) (RMove (at_cell i)).
Proof.
  intros * Resolve Local.
  exact (moving_trials "inner" ltac:(discriminate) E sc env M j a i g w s P false Resolve Local).
Qed.

Lemma spent_mask : forall M i g, without [at_cell i] (spent_heap M i g) = Some (spent_heap M i g).
Proof.
  intros. unfold spent_heap,at_cell. cbn [without].
  rewrite (assign_here false i g VMoved [] VMoved VMoved M eq_refl). reflexivity.
Qed.

Lemma quant_after : forall E sc env M j a i g w s v,
  type_resolves sc -> quant_local env M a i w s ->
  forall t r, moved_result M i g j v t r ->
  spending_post (fact_arg E sc env quant_type) (quant_name sc env) (at_cell i)
    (spent_heap M i g) (RVal (enc_ty (TInt w s))) t.
Proof.
  intros * Resolve Local [N k] r [Mem _]. cbn in Mem. subst N.
  pose proof (proj1 Local) as Names.
  split;[exact (quant_object sc env _ k a i Names)|].
  split;[exact (spent_mask M i g)|].
  assert (Get : fetch (spent_heap M i g) a = Some (V_int w s)).
  { unfold spent_heap. rewrite fetch_there by exact (proj1 (proj2 Local)). exact (proj2 (proj2 Local)). }
  intros d. exact (proj2 (quant_type_read E sc env _ a i w s Resolve Names Get) d k).
Qed.

Lemma quant_moves : forall E sc env, free false (fact_args E sc env quant_args) = false.
Proof. reflexivity. Qed.

Lemma tail_moves : forall x E sc env M a i w s triple, moving_local x env M a i w s ->
  free false (fact_args E sc env [quant_first triple;moving_expr x]) = false.
Proof.
  intros * Local. rewrite (moving_roles x E sc env M a i w s triple Local).
  destruct triple;reflexivity.
Qed.

(* For every outcome and at every depth the interpreter's evaluation of the call
   is what every order of its two operands gives: the call on the values. *)
Theorem moving_exact : forall x, x <> "std::is_same_v" ->
  forall E sc env M j a i g w s P triple,
  type_resolves sc -> moving_local x env M a i w s ->
  let us := fact_args E sc env [quant_first triple;moving_expr x] in
  let st := State (quant_heap M i g P) j in
  forall order run, arranged rv us order run -> forall k d,
    operands E false us k d st = run k d st /\
    run k d st = k [quant_value triple a w s;RMove (at_cell i)] d st.
Proof.
  intros x Ne E sc env M j a i g w s P triple Resolve Local us st order run Plan.
  unfold us in *. rewrite (moving_roles x E sc env M a i w s triple Local) in *.
  exact (naming_exact rv E _ _ _ _ _ _ _ _
    (moving_trials x Ne E sc env M j a i g w s P triple Resolve Local) order run Plan).
Qed.

Theorem quant_exact_now : forall E sc env M j a i g w s P,
  type_resolves sc -> outer_local env M a i w s ->
  let us := fact_args E sc env quant_args in
  let st := State (quant_heap M i g P) j in
  forall order run, arranged rv us order run -> forall k d,
    operands E false us k d st = run k d st /\
    run k d st = k [RVal (enc_ty (TInt w s));RMove (at_cell i)] d st.
Proof.
  intros * Resolve Local.
  exact (moving_exact "inner" ltac:(discriminate) E sc env M j a i g w s P false Resolve Local).
Qed.

(* The same for the call that makes the statement: `p` is what it moves. *)
Theorem inner_exact_now : forall E sc env M j a i g w s P triple,
  type_resolves sc -> quant_local env M a i w s ->
  let us := fact_args E sc env (quant_tail triple) in
  let st := State (quant_heap M i g P) j in
  forall order run, arranged rv us order run -> forall k d,
    operands E false us k d st = run k d st /\
    run k d st = k [quant_value triple a w s;RMove (at_cell i)] d st.
Proof. exact (moving_exact "p" ltac:(discriminate)). Qed.

Lemma inner_moves : forall E sc env M a i w s triple, quant_local env M a i w s ->
  free false (fact_args E sc env (quant_tail triple)) = false.
Proof. exact (tail_moves "p"). Qed.

Lemma moving_agreement : forall x, x <> "std::is_same_v" ->
  forall E sc env M j a i g w s P triple,
  type_resolves sc -> moving_local x env M a i w s ->
  @same_depth_orders rv E (fact_args E sc env [quant_first triple;moving_expr x])
    (State (quant_heap M i g P) j).
Proof.
  intros x Ne E sc env M j a i g w s P triple Resolve Local. unfold same_depth_orders.
  rewrite (tail_moves x E sc env M a i w s triple Local).
  exists 0. intros d _ order run Plan k.
  exact (proj1 (moving_exact x Ne E sc env M j a i g w s P triple Resolve Local order run Plan k d)).
Qed.

Theorem quant_agreement : forall E sc env M j a i g w s P,
  type_resolves sc -> outer_local env M a i w s ->
  @same_depth_orders rv E (fact_args E sc env quant_args) (State (quant_heap M i g P) j).
Proof.
  intros * Resolve Local.
  exact (moving_agreement "inner" ltac:(discriminate) E sc env M j a i g w s P false Resolve Local).
Qed.

Theorem inner_agreement : forall E sc env M j a i g w s P triple,
  type_resolves sc -> quant_local env M a i w s ->
  @same_depth_orders rv E (fact_args E sc env (quant_tail triple)) (State (quant_heap M i g P) j).
Proof. exact (moving_agreement "p" ltac:(discriminate)). Qed.
