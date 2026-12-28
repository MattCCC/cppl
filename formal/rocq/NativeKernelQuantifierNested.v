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
From CppL Require Import NativeKernelQuantifierScope NativeKernelQuantifierPartition NativeKernelMaskedExact NativeKernelInnerReplay.
From CppL Require Import NativeKernelQuantifierInner.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Two runs of the block agree at a depth where the first calls do and, after a
   return of that call, the calls that bind its statement. *)
Lemma named_agree : forall A E env (m m' : exec rv) (rest rest' : environment -> exec A) d s P,
  m d s = m' d s ->
  (forall t r, m d s = Some (Returned t r) -> r = RVal (enc_of_prop P) /\
    let c := next t in let u := State ((c,Cell 0 (enc_of_prop P)) :: memory t) (S c) in
    rest (named_env (at_cell c) env) d u = rest' (named_env (at_cell c) env) d u) ->
  named_statement E env m rest d s = named_statement E env m' rest' d s.
Proof.
  intros * Same After. unfold named_statement. unfold chain at 1 3. unfold chain. rewrite <- Same.
  destruct (m d s) as [[t r|t e| |]|];try reflexivity.
  destruct (After t r eq_refl) as [-> Rest]. rewrite statement_into.
  unfold with_cell. cbv zeta in Rest. rewrite Rest. reflexivity.
Qed.

(* Whatever the first call returns, at any depth, is the statement under the
   inner binder, or binders, with `p` moved from. *)
Lemma callee_returned : forall E M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  fetch (quant_heap M i g P) a = Some (V_int w s) ->
  fetch (spent_heap M i g) a = Some (V_int w s) ->
  forall d t r,
    kernel E (quant_inner triple) [quant_value triple a w s;RMove (at_cell i)] d
      (State (quant_heap M i g P) j) = Some (Returned t r) ->
    moved_result M i g j (RVal (enc_of_prop (inner_prop triple w s P))) t r.
Proof.
  intros * B L W Fit Get After d t r Run.
  destruct (quant_callee E M j a i g w s P triple B L W Fit Get After) as [o [[h End] Post]].
  pose proof (kernel_deeper E _ _ _ d (Nat.max d h) _ (Nat.le_max_l d h) Run) as Deep.
  rewrite (End _ (Nat.le_max_r d h)) in Deep. injection Deep as ->. exact Post.
Qed.

Definition quant_raw_run E sc env triple : exec rv :=
  named_statement E env (operands E false (fact_args E sc env (quant_tail triple)) (kernel E (quant_inner triple)))
    (fun names => operands E false (fact_args E sc names quant_args) (kernel E universal_id)).

(* At the operand interface the move still names its object. *)
Theorem nested_quant_raw_orders : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> quant_local env M a i w s ->
  forall m, quant_nested E sc env triple m ->
  let st := State (quant_heap M i g P) j in
  let src := quant_raw_run E sc env triple in
  (forall d, src d st = m d st) /\
  wp m (outer_result M i g j triple w s P) (moved_exception M i g j) st.
Proof.
  intros * B L W Fit Resolve Local m (first & inner & rest & First & Rest & ->) st src.
  destruct (local_reads env M a i w s g P Local) as [Get After].
  assert (Same : forall d, src d st =
      named_statement E env (inner (kernel E (quant_inner triple))) rest d st).
  { intros d. unfold src,quant_raw_run,st.
    destruct (inner_exact_now E sc env M j a i g w s P triple Resolve Local first inner First
      (kernel E (quant_inner triple)) d) as [Eq Direct]. cbv zeta in Eq,Direct.
    apply (named_agree rv E env _ _ _ _ d _ (inner_prop triple w s P)).
    - exact Eq.
    - intros [N k] r Run.
      assert (Kernel : kernel E (quant_inner triple) [quant_value triple a w s;RMove (at_cell i)] d
          (State (quant_heap M i g P) j) = Some (Returned (State N k) r)).
      { rewrite <- Direct,<- Eq. exact Run. }
      destruct (callee_returned E M j a i g w s P triple B L W Fit Get After d _ _ Kernel)
        as [Mem [Le Val]]. cbn [memory next] in *. subst N. split;[exact Val|].
      destruct (quant_named env M a i g w s j k B L Le Local) as [Named _].
      specialize (Rest (at_cell k)). cbv zeta in Rest. destruct Rest as (second & outer & Second & ->).
      exact (proj1 (quant_exact_now E sc (named_env (at_cell k) env) (spent_heap M i g) (S k) a k 0 w s
        (inner_prop triple w s P) Resolve Named second outer Second (kernel E universal_id) d)). }
  split;[exact Same|].
  apply (quant_block E sc env M j a i g w s P triple B L W Fit Resolve Local).
  exists (inner (kernel E (quant_inner triple))),rest. split.
  - right. exists first,inner. split; [exact First|].
    unfold NativeCxxOrderBridge.begun_run,NativeCxxOrderBridge.started.
    rewrite (inner_moves E sc env M a i w s triple Local). reflexivity.
  - split;[|reflexivity]. intros c names. right.
    destruct (Rest c) as (second & outer & Second & Eq).
    exists second,outer. split; [exact Second|].
    unfold NativeCxxOrderBridge.begun_run,NativeCxxOrderBridge.started.
    rewrite quant_moves. exact Eq.
Qed.

Theorem nested_quant_raw_frame : forall E sc M n a w s P triple,
  below n M -> fetch M a = Some (V_int w s) -> fits_width w -> prop_fits P ->
  type_resolves sc ->
  forall k : environment -> exec rv, let env := quant_env a (at_cell n) in
  quant_nested E sc env triple (k env) ->
  let src := fun names => quant_raw_run E sc names triple in
  (forall d, quantify_with a P src d (State M n) = quantify_with a P k d (State M n)) /\
  pure (quantify_with a P k) M n (eq (RVal (enc_of_prop (outer_prop triple w s P)))) only_allocation.
Proof.
  intros * B Get W Fit Resolve k env Plan src.
  pose proof (quant_parameter M n a w s B Get) as Local.
  destruct (nested_quant_raw_orders E sc env M (S n) a n 0 w s P triple
    (below_later _ _ _ B (Nat.le_succ_diag_r n)) (Nat.lt_succ_diag_r n) W Fit Resolve Local
    (k env) Plan) as [Same Post].
  split;[|apply release_moved;exact Post].
  intros d. specialize (Same d).
  unfold quantify_with,with_cell. cbn [next memory].
  unfold src. unfold env,quant_heap in Same. now rewrite Same.
Qed.

Definition quant_source_run E sc env triple : exec rv :=
  named_statement E env (recursive_source E sc env (quant_inner triple) (quant_tail triple))
    (fun names => recursive_source E sc names universal_id quant_args).

Definition after_group (m : exec rv) : exec rv :=
  fun d st => m d (State (memory st) (S (next st))).

Definition nested_units E sc env triple (m : exec rv) :=
  exists first inner rest,
    arranged rv (quant_units "p" E sc env triple) first inner /\
    (forall c, let names := named_env c env in
      exists second outer, arranged rv (quant_units "inner" E sc names false) second outer /\
        rest names = after_group (outer (kernel E universal_id))) /\
    m = named_statement E env (after_group (inner (kernel E (quant_inner triple)))) rest.

Lemma nested_unit_choices : forall E sc env triple first,
  Permutation first (quant_units "p" E sc env triple) ->
  exists inner, arranged rv (quant_units "p" E sc env triple) first inner /\
    forall pick : environment -> evaluation rv,
      (forall c, let names := named_env c env in
        exists order, arranged rv (quant_units "inner" E sc names false) order (pick names)) ->
      nested_units E sc env triple
        (named_statement E env (after_group (inner (kernel E (quant_inner triple))))
          (fun names => after_group (pick names (kernel E universal_id)))).
Proof.
  intros * Perm. destruct (every_order rv _ _ Perm) as [inner A].
  exists inner. split; [exact A|]. intros pick Seen.
  eexists; eexists; eexists. split; [exact A|]. split;[|reflexivity].
  intros c names. destruct (Seen c) as [order Plan].
  exists order,(pick names). split; [exact Plan|reflexivity].
Qed.

(* The interpreter's own run of the block and every run with orders of its own
   are the same at every depth and for every outcome. *)
Theorem nested_quant_orders : forall E sc env M j a i g w s P triple,
  below j M -> i < j -> fits_width w -> prop_fits P ->
  type_resolves sc -> quant_local env M a i w s ->
  forall m, nested_units E sc env triple m ->
  let st := State (quant_heap M i g P) j in
  let src := quant_source_run E sc env triple in
  (forall d, src d st = m d st) /\
  wp m (outer_result M i g j triple w s P) (moved_exception M i g j) st.
Proof.
  intros * B L W Fit Resolve Local m (first & inner & rest & First & Rest & ->) st src.
  destruct (local_reads env M a i w s g P Local) as [Get After].
  assert (Same : forall d, src d st =
      named_statement E env (after_group (inner (kernel E (quant_inner triple)))) rest d st).
  { intros d. unfold src,quant_source_run,st.
    apply (named_agree rv E env _ _ _ _ d _ (inner_prop triple w s P)).
    - symmetry. exact (quant_inner_exact E sc env M j a i g w s P triple Resolve Local first inner First d).
    - intros [N k] r Run.
      change (recursive_source E sc env (quant_inner triple) [quant_first triple;moving_expr "p"]
        d (State (quant_heap M i g P) j) = Some (Returned (State N k) r)) in Run.
      rewrite (quant_source_unit "p" ltac:(discriminate) E sc env M j a i g w s P triple
        Resolve Local) in Run.
      destruct (quant_after_move E M j a i g w s P triple B L W Fit After) as (o & [m End] & Post).
      pose proof (kernel_deeper _ _ _ _ d (d+m) _ ltac:(lia) Run) as Deep.
      rewrite (End (d+m) ltac:(lia)) in Deep. injection Deep as ->.
      destruct Post as [Mem [Le Val]]. cbn [memory next] in *. subst N. split;[exact Val|].
      destruct (quant_named env M a i g w s j k B L Le Local) as [Named _].
      specialize (Rest (at_cell k)). cbv zeta in Rest. destruct Rest as (second & outer & Second & ->).
      unfold after_group. cbn [memory next].
      rewrite (quant_prepared "inner" ltac:(discriminate) E sc (named_env (at_cell k) env)
        (spent_heap M i g) (S (S k)) a k 0 w s (inner_prop triple w s P) false
        Resolve Named second outer Second).
      exact (quant_source_unit "inner" ltac:(discriminate) E sc (named_env (at_cell k) env)
        (spent_heap M i g) (S k) a k 0 w s (inner_prop triple w s P) false Resolve Named d). }
  split;[exact Same|].
  destruct (quant_block E sc env M j a i g w s P triple B L W Fit Resolve Local src) as [o [[h End] Post]].
  { exists (recursive_source E sc env (quant_inner triple) (quant_tail triple)),
      (fun names => recursive_source E sc names universal_id quant_args).
    split;[now left|]. split;[intros c;now left|reflexivity]. }
  exists o. split;[|exact Post]. exists h. intros d Ge. rewrite <- Same. exact (End d Ge).
Qed.

Theorem nested_quant_frame : forall E sc M n a w s P triple,
  below n M -> fetch M a = Some (V_int w s) -> fits_width w -> prop_fits P ->
  type_resolves sc ->
  forall k : environment -> exec rv, let env := quant_env a (at_cell n) in
  nested_units E sc env triple (k env) ->
  let src := fun names => quant_source_run E sc names triple in
  (forall d, quantify_with a P src d (State M n) = quantify_with a P k d (State M n)) /\
  pure (quantify_with a P k) M n (eq (RVal (enc_of_prop (outer_prop triple w s P)))) only_allocation.
Proof.
  intros * B Get W Fit Resolve k env Plan src.
  pose proof (quant_parameter M n a w s B Get) as Local.
  destruct (nested_quant_orders E sc env M (S n) a n 0 w s P triple
    (below_later _ _ _ B (Nat.le_succ_diag_r n)) (Nat.lt_succ_diag_r n) W Fit Resolve Local
    (k env) Plan) as [Same Post].
  split;[|apply release_moved;exact Post].
  intros d. specialize (Same d).
  unfold quantify_with,with_cell. cbn [next memory].
  unfold src. unfold env,quant_heap in Same. now rewrite Same.
Qed.
