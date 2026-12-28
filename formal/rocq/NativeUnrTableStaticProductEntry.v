From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments.
From CppL Require Import NativeUnrTableStaticTypes NativeUnrTableStaticSites.
From CppL Require Linear Semantics.
From CppL Require Import NativeUnrTableStaticEntry NativeUnrTableStaticBounds.
From CppL Require NativeKernelLinearWrap.
From CppL Require NativeKernelLinearStatic NativeKernelLinearConstraints.
From CppL Require LinearCanonical.
From CppL Require Import NativeUnrTablePathRanges NativeUnrTableStaticMath.
Local Abbreviation actual i := (allocator (environment i)).
From CppL Require Import NativeUnrTableBuildWrapRange NativeUnrTableStaticRow.
Local Abbreviation iter q idx := (RVal (VIter q idx)).
Local Abbreviation turns := (NativeUnrSource.turns_over 123 125).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableStaticInvocation.
From CppL Require Import NativeUnrTableStaticProductRanges.
From CppL Require Import NativeUnrTableBuildEntry NativeUnrTableBuildOperands NativeUnrTableBuildContinue NativeUnrTableBuildText.
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here.
Local Opaque static_math static_found static_body narrowed_start bounds_command.

Definition after_first_value := Eval vm_compute in match product_method with
  SBlock (SSeq _ (SSeq _ rest)) => rest | _ => SSkip end.
Definition receive_lhs a p result :=
  NativeUnrLibrary.into kernel_layout RAny result (fun v =>
    NativeUnrSource.with_object kernel_tables NativeUnrRun.kernel_marks None RAny v
      (fun q => run_statement product_kind None (("lhs",LObj expression_kind q)::product_env a p)
        after_first_value (fun _ => done CNext))
      (fun c => then_ (done c) (done CNext) product_leave)).
Definition receive_rhs a p l result :=
  NativeUnrLibrary.into kernel_layout RAny result (fun v =>
    NativeUnrSource.with_object kernel_tables NativeUnrRun.kernel_marks None RAny v
      (fun q => run_statement product_kind None (("rhs",LObj expression_kind q)::product_lhs a p l)
        after_second_value (fun _ => done CNext)) product_one).
Definition product_start a p k := Invoke 445 [RLoc (at_cell a);RLoc p] k.

Local Lemma vector_member : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
    (EMember (EId "primitive" []) "arguments") = false.
Proof. vm_compute. reflexivity. Qed.

Lemma first_operand_call : forall E M n a p fields cl w s x y k K,
  lookup (root p) M = Some cl -> current p cl = true ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.MulFits w s [x;y]) ->
  passage E [] (Running (product_start a p k) K (State M n))
    (Running (value_call (at_cell a) p cl 0 (receive_lhs a p)) (Caller k::K) (State M (S n))).
Proof.
  intros * Get Live Obj Prim.
  destruct (primitive_parts _ _ _ _ _ _ _ Prim) as [Ty Vector].
  pose proof (NativeCxxLogic.fetch_member _ _ F_op _
    (VEnum E_PrimOp (Z.of_nat (op_number Syntax.MulFits))) Prim eq_refl) as Op.
  unfold product_start. nested_call. expose_source.
  eapply pass_peek; [exact Prim|reflexivity|]. expose_source.
  eapply pass_load; [exact Op|reflexivity|reflexivity|]. expose_source.
  change (NativeUnrMarks.table_here NativeUnrRun.kernel_marks _ _)
    with (NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
      (EMember (EId "primitive" []) "arguments")).
  rewrite vector_member. expose_source.
  eapply pass_inside_load; [exact Vector|reflexivity|
    cbn [NativeCxxValue.member NativeCxxValue.path]; destruct (NativeCxxValue.path p); discriminate|expose_source].
  value_reads p Vector Get Live Obj.
Qed.

Lemma second_operand_call : forall E M n a p fields cl w s x y K lhs z,
  NativeCxxLogic.below n M ->
  lookup (root p) M = Some cl -> current p cl = true ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.MulFits w s [x;y]) ->
  passage E [] (Running (receive_lhs a p (successful lhs z)) K (State M n))
    (Running (value_call (at_cell a) p cl 1 (receive_rhs a p n)) (Automatic n::K)
             (State ((n,Cell 0 (expression_ok lhs z))::M) (S (S n)))).
Proof.
  intros * Low Get Live Obj Prim.
  set (N := (n,Cell 0 (expression_ok lhs z))::M).
  assert (Ext : NativeCxxLogic.extends M N) by (unfold N;
    eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Low|lia]).
  pose proof (NativeCxxLogic.fetch_extends _ _ _ _ Prim Ext) as Again.
  pose proof (NativeCxxLogic.fetch_extends _ _ _ _ Obj Ext) as Owner.
  pose proof (Ext _ _ Get) as Now.
  destruct (primitive_parts _ _ _ _ _ _ _ Again) as [Ty Vector].
  expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|]. expose_source.
  value_reads p Vector Now Live Owner.
Qed.

Definition product_answer b :=
  RVal (VExp (RInt KBool) (RClass C_CoreError) true (VBool b)).

Lemma product_skip : forall E M n a p o w s xs k K,
  o <> Syntax.MulFits -> fetch M p = Some (NativeKernelLinear.enc_prim o w s xs) ->
  passage E [] (Running (product_start a p k) K (State M n))
    (Running (k (product_answer false)) K (State M n)).
Proof.
  intros * Different Prim.
  pose proof (NativeCxxLogic.fetch_member _ _ F_op _
    (VEnum E_PrimOp (Z.of_nat (op_number o))) Prim eq_refl) as Op.
  unfold product_start. nested_call. expose_source.
  eapply pass_peek; [exact Prim|reflexivity|]. expose_source.
  eapply pass_load; [exact Op|reflexivity|reflexivity|]. expose_source.
  assert (Skip : Z.eqb (Z.of_nat (op_number o)) 13 = false) by (destruct o; reflexivity || contradiction).
  rewrite Skip. expose_source. step_control. apply resting.
Qed.

Lemma product_ranges : forall i u sigma own (A : state) B (m op j : nat) cq gq t
    M a p l r lhs x rhs y ds limits G fuel St K D dc dg left T tc tg right,
  NativeKernelLinear.builder_at M a ds limits G fuel St -> range_link a M B m cq gq t ->
  NativeCxxLogic.below l M -> l < r ->
  natural_table T_terms D dc dg left (map fst lhs) -> rows left = enc_terms lhs -> rows_fit lhs -> fits_wide x ->
  natural_table T_terms T tc tg right (map fst rhs) -> rows right = enc_terms rhs -> rows_fit rhs -> fits_wide y ->
  exists f d lo hi,
    S (S (S r)) <= f /\ S (S (S f)) <= d /\ fits_range lo /\ fits_range hi /\
    reads_to i u sigma own (receive_rhs a p l (successful rhs y)) K (State (held_sub l lhs x M) r)
      (check_ranges a p l r f d) (Automatic d::Automatic f::Automatic r::K)
      (State (range_heap (held_sub r rhs y (held_sub l lhs x M)) f d lo hi) (S d)).
Proof.
  intros i u sigma own A B m op j cq gq t M a p l r lhs x rhs y ds limits G fuel St K
    D dc dg left T tc tg right Model Link Low Time Input Ls Lfit X Other Rs Rfit Y.
  set (N := held_sub r rhs y (held_sub l lhs x M)).
  assert (Ext : NativeCxxLogic.extends M N) by (unfold N,held_sub;
    do 2 (eapply NativeCxxLogic.extends_cons; [|exact Low|lia]); apply NativeCxxLogic.extends_refl).
  assert (Current : NativeCxxLogic.below (S r) N).
  { unfold N,held_sub. do 2 (apply NativeCxxLogic.below_cons; [|lia]).
    eapply NativeCxxLogic.below_later; [exact Low|lia]. }
  assert (Stay : range_link a N B m cq gq t).
  { destruct Link as (Table & Earlier & Field). split; [exact Table|]. split; [exact Earlier|].
    eapply NativeCxxLogic.fetch_extends; eassumption. }
  pose proof (NativeKernelLinearConstraints.builder_at_extends _ _ _ _ _ _ _ _ Model Ext) as Lift.
  assert (Left : lookup l N = Some (Cell 0 (expression_ok lhs x))).
  { unfold N,held_sub. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Right : lookup r N = Some (Cell 0 (expression_ok rhs y))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  destruct (both_ranges i u sigma own A B m op j cq gq t N (S r) a p l r lhs x rhs y ds limits G fuel St
      (Automatic r::K) D dc dg left T tc tg right Lift Stay Current Left Right Input Ls Lfit X Other Rs Rfit Y)
    as (f & d & lo & hi & Early & Late & First & Second & Done).
  exists f,d,lo,hi. split; [exact Early|]. split; [exact Late|]. split; [exact First|]. split; [exact Second|].
  eapply reads_join; [|exact Done]. apply reads_client. expose_source. apply pass_begin. apply resting.
Qed.
