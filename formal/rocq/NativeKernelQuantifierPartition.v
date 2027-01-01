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

(* What a call of the two bodies meets: the name that it moves stands for the
   newest object, which holds a statement, and `t` for an integer type in
   another. The frames of the calls are such inputs: quant_parameter gives them
   for `p`, quant_named for `inner`. *)
Definition quant_inputs (es : list expr) env N :=
  exists x e M a i g w s P, es = [e;moving_expr x] /\ N = quant_heap M i g P /\
    moving_local x env M a i w s.

Lemma quant_below : forall j M i g P,
  below j (quant_heap M i g P) -> i < j /\ below j M.
Proof.
  intros * B.
  assert (L : i < j).
  { apply (B i (Cell g (enc_of_prop P))). unfold quant_heap. cbn [lookup]. now rewrite Nat.eqb_refl. }
  split;[exact L|]. intros k c H.
  destruct (Nat.eq_dec k i) as [->|Other];[exact L|].
  apply (B k c). unfold quant_heap. cbn [lookup]. now rewrite (proj2 (Nat.eqb_neq k i) Other).
Qed.

Theorem quant_at_site : forall id f k es,
  In (id,f) kernel_functions -> In (k,es) (quant_calls id f) ->
  forall E env N j, quant_inputs es env N ->
    @same_depth_orders rv E (entry_roles E (kernel E) f env es) (State N j).
Proof.
  intros * Owner Site E env N j (x & e & M & a & i & g & w & s & P & Eq & -> & Local).
  destruct (quant_shape id f k es Owner Site) as [[[_ ->]|[triple [_ ->]]] [_ Resolve]];
    injection Eq as _ <-.
  - exact (quant_agreement E _ _ _ _ _ _ _ _ _ _ Resolve Local).
  - exact (inner_agreement E _ _ _ _ _ _ _ _ _ _ triple Resolve Local).
Qed.

Theorem quant_raw_exact : forall id f k es,
  In (id,f) kernel_functions -> In (k,es) (quant_calls id f) ->
  forall E env N j, quant_inputs es env N ->
    forall order run, arranged rv (entry_roles E (kernel E) f env es) order run ->
    forall o, ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables
      (kernel E) (scope_of f) env None k es) (State N j) o <->
    ends (run (kernel E k)) (if free false (entry_roles E (kernel E) f env es)
      then NativeCxxOrderBridge.begun (entry_roles E (kernel E) f env es) (State N j) else State N j) o.
Proof.
  intros * Owner Site E env N j Inputs order run Plan o.
  exact (same_depth_exits _ _ _ _ (quant_at_site id f k es Owner Site E env N j Inputs)
    order run Plan (kernel E k) o).
Qed.

Definition prepared_quant E sc env k es :=
  let us := fact_args E sc env es in
  match modes_for (param_kinds kernel_tables) k (filter (fun e => negb (drops_self env e)) es) with
  | Some modes => prepared (value_unit E kernel_layout) modes us
  | None => us
  end.

Lemma quant_named_units : forall x E sc env M a i w s triple,
  moving_local x env M a i w s ->
  prepared_quant E sc env (quant_inner triple) [quant_first triple;moving_expr x] =
    quant_units x E sc env triple.
Proof.
  intros * Local. unfold prepared_quant.
  rewrite (moving_roles x E sc env M a i w s triple Local).
  destruct triple; [|reflexivity].
  destruct (named_cell E sc env M "t" a ltac:(discriminate) (proj1 (proj1 Local))) as [Keep _].
  cbn [filter quant_first]. now rewrite Keep.
Qed.

(* For each of the four text sites the machine and every order of its
   parameter units have exactly the same exits, including exceptions. *)
Theorem quant_exact : forall id f k es,
  In (id,f) kernel_functions -> In (k,es) (quant_calls id f) ->
  forall E env N j, quant_inputs es env N ->
    forall order run, arranged rv (prepared_quant E (scope_of f) env k es) order run ->
    forall o, ends (recursive_source E (scope_of f) env k es) (State N j) o <->
    ends (run (kernel E k)) (State N (S j)) o.
Proof.
  intros * Owner Site E env N j (x & e & M & a & i & g & w & s & P & Eq & -> & Local) order run Plan o.
  apply (same_tail_ends _ (State (quant_heap M i g P) j) _
    (fun d st => run (kernel E k) d (State (memory st) (S (next st))))).
  exists 0. intros d _. cbn [memory next].
  destruct (quant_shape id f k es Owner Site) as [[[-> ->]|[triple [-> ->]]] [_ Resolve]];
    injection Eq as _ <-.
  - rewrite (quant_named_units "inner" E _ env M a i w s false Local) in Plan.
    rewrite (quant_prepared "inner" ltac:(discriminate) E _ env M (S j) a i g w s P false
      Resolve Local order run Plan).
    exact (quant_source_unit "inner" ltac:(discriminate) E _ env M j a i g w s P false Resolve Local d).
  - rewrite (quant_named_units "p" E _ env M a i w s triple Local) in Plan.
    rewrite (quant_prepared "p" ltac:(discriminate) E _ env M (S j) a i g w s P triple
      Resolve Local order run Plan).
    exact (quant_source_unit "p" ltac:(discriminate) E _ env M j a i g w s P triple Resolve Local d).
Qed.

Definition quant_body id f := scale_body id f ++ quant_sites id f.

Lemma quant_split : forall id f, Permutation (body_sites f)
  (quant_body id f ++ nan_class id f ++ after_quant_moves id f).
Proof.
  intros id f. transitivity (scale_body id f ++ nan_class id f ++ after_nan id f).
  - exact (nan_split id f).
  - unfold quant_body. rewrite <- app_assoc. apply Permutation_app_head.
    transitivity (nan_class id f ++ quant_sites id f ++ after_quant_moves id f).
    + apply Permutation_app_head. exact (quant_split_sites id f).
    + apply Permutation_app_swap_app.
Qed.

Theorem quant_partition : Permutation direct_calls
    (by_function (fun id f => quant_body id f ++ nan_class id f) ++ by_function after_quant_moves).
Proof. apply partition_by_function. intros id f. rewrite <- app_assoc. exact (quant_split id f). Qed.

Theorem quant_totals :
  (length direct_calls,length (by_function quant_body),length (by_function nan_class),
    length (by_function after_quant_moves)) = (974,865,103,6).
Proof. vm_compute. reflexivity. Qed.

(* No call is left for the class of this module (quant_sites_none), so a call
   that it covers is one that the classes before cover. *)
Definition quant_ready id f p env st :=
  scale_ready id f p env st \/ In p (quant_sites id f).

Lemma quant_member : forall id f p env st, quant_ready id f p env st -> In p (quant_body id f).
Proof.
  intros * [R|R];apply in_or_app;[left;exact (scale_member _ _ _ _ _ R)|now right].
Qed.

Theorem quant_result : forall id f i es,
  In (id,f) kernel_functions ->
  forall E env M j t v, below j M -> quant_ready id f (i,es) env (State M j) ->
  ends (call_with_modes kernel_names kernel_global kernel_layout E kernel_tables (kernel E)
    (scope_of f) env None i es) (State M j) (Returned t v) ->
  let us := entry_roles E (kernel E) f env es in
  forall order, Permutation order us ->
    (exists run, arranged rv us order run) /\
    forall run, arranged rv us order run -> ends (run (kernel E i))
      (if free false us then NativeCxxOrderBridge.begun us (State M j) else State M j) (Returned t v).
Proof.
  intros * Owner E env M j t v B [X|Site] Src.
  - exact (scale_result id f i es Owner E env M j t v B X Src).
  - destruct (quant_sites_none id f (i,es) Owner Site).
Qed.
