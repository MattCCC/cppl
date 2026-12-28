(* An exact conversion finishes at equal. Keep the recursive picks and
   the updates to the Builder cell through the return or the unwind. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathPrepared NativeUnrTablePathGuard NativeUnrTablePathContinuation.
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathConvertReturn.
From CppL Require Typing.
From CppL Require Import NativeUnrTablePathConvertText.
From CppL Require Import NativeUnrTablePathConvertValue NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTablePathConverted NativeUnrTablePathRangeInsert NativeUnrTablePathRanges
  NativeUnrTableStaticTypes.
From CppL Require Semantics.
From CppL Require Import NativeUnrTablePathConvertTarget.
From CppL Require NativeKernelLinearTranslation.
From CppL Require Import NativeUnrTablePathEqualityCall NativeUnrTablePathWrapSources NativeUnrTablePathWrapDonor.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).

Definition completed_heap L ix d v :=
  (S d,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: operand_store L d v.

Lemma completed_update : forall a N n ix r f fw fs d v M,
  let L := read_heap a N n ix r f fw fs in
  a < n -> n < f -> f < d ->
  (exists cell, M = update a cell (completed_heap L ix d v)) ->
  exists H, M = completed_heap (read_heap a H n ix r f fw fs) ix d v /\
    (exists cell, H = update a cell N).
Proof.
  intros * Low Fresh Old (cell & ->).
  exists (update a cell N). split; [|now exists cell].
  unfold completed_heap,operand_store,L,read_heap,conversion_heap,after_types,typed_state,conversion_frame,frame_at.
  cbn [tick born memory next]. rewrite !NativeUnrTableTree.update_cons_ne by lia. reflexivity.
Qed.

Lemma finish_converted : forall i entry plan head sigma own h k K a N n ix r f fw fs d v call c result,
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in
  let M := completed_heap L ix d v in
  let F := operand_stack f d stack in
  let target := (sigma,ends call F (State M c) result) in
  let node := response_point (actual i) sigma own h call F result 0 in
  a < n -> n < f -> f < d -> (Z.of_nat (S r) < 4294967296)%Z ->
  through_call i entry (table_reply i plan) head target ->
  client_at i node target ->
  NativeKernelLinear.level_at M a r ->
  (match result with
   | Normal x => exists ok val, x = RVal (VExp RUnit (RClass C_CoreError) ok val) /\ equal_resume n call
   | Thrown _ => True
   end) ->
  operand_exit i entry plan head sigma own h call F M c result k K a r [] c result.
Proof.
  intros * Low Fresh Old Small Run At Level Shape.
  assert (Base : NativeKernelLinear.level_at L a r).
  { unfold NativeKernelLinear.level_at,M,completed_heap,operand_store in Level.
    rewrite !NativeCxxLogic.fetch_there in Level by (cbn [root]; lia). exact Level. }
  refine (operand_ends i entry plan head sigma own h call F M c result k K a r [] c result
    N n ix f fw fs Low Fresh Base Small Run At _).
  destruct result as [x|e]; cbn [snd ends].
  - destruct Shape as (ok & value & -> & Back). rewrite Back. apply pass_leave. apply pass_leave. apply resting.
  - apply pass_drop. apply pass_drop. apply resting.
Qed.

Definition operand_is v op :=
  exists rows z, v = enc_expression rows z /\ expr_same rows z op /\ rows_fit rows /\ fits_wide z.

Lemma equal_operands : forall a L ix d v op,
  let M := completed_heap L ix d v in
  a < d -> fits_index ix -> operand_is v op ->
  NativeKernelLinear.expression_at M a (RLoc (at_cell (S d))) (Linear.evar ix) /\
  NativeKernelLinear.expression_at M a (RLoc (payload d)) op.
Proof.
  intros * Old Fit (rows & z & -> & Same & Rows & Constant).
  split.
  - exists [(ix,1%Z)],0%Z. split; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|].
    split; [change (S d <> a); lia|]. split; [|split; [now apply NativeKernelLinearVariable.evar_rows_fit|
      unfold fits_wide; lia]].
    apply NativeKernelLinearTranslation.same_equiv. apply NativeKernelLinearVariable.evar_same.
  - exists rows,z. split.
    { cbn [NativeCxxLogic.gives]. unfold M,completed_heap. rewrite NativeCxxLogic.fetch_there by
        (change (d <> S d); lia).
      exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
    split; [change (d <> a); lia|].
    exact (conj (NativeKernelLinearTranslation.same_equiv _ _ _ Same) (conj Rows Constant)).
Qed.

Definition equal_post St ix op (x : value) U := x = VUnit /\ U = Linear.equal St (Linear.evar ix) op.

Definition equal_delivery i entry plan head sigma own h k K a N n ix r f fw fs d v p c op ds limits G St
    (done : closing) :=
  let stack := conversion_stack n k K in
  let L := read_heap a N n ix r f fw fs in let M := completed_heap L ix d v in
  let F := operand_stack f d stack in
  let first := at_host i sigma own h (converted_tail a n p f d equal_result) F in
  exists call es events saved,
    let site := (sigma,Running (equal_cmd a d call) F (State M (S c))) in
    let at_call := at_host i sigma own saved (equal_cmd a d call) F in
    let prefix := head ++ es in
    equal_resume n call /\ requests es = [] /\ requests events = [] /\
    host_walk first events at_call /\ through_call i entry (table_reply i plan) prefix site /\
    client_at i at_call site /\
    (exists rs z, v = enc_expression rs z /\
      copy_sources M d (S c) rs z
        (compared_return i entry plan prefix sigma own saved F M (S c) a d ix (payload d) rs z call k K r)
        (actual i)) /\
    forall policy, exists qs tau H tick result cell,
      let R := completed_heap (read_heap a H n ix r f fw fs) ix d v in
      let held := replaced a cell tick saved in let history := prefix ++ qs in
      let target := (tau,ends call F (State R tick) result) in
      let node := response_point (actual i) tau own held call F result 0 in
      let picks := combine_turns site plan policy in
      through_call i site (table_reply i policy) qs target /\
      through_call i entry (table_reply i picks) history target /\
      client_at i node target /\ (exists v, H = update a v N) /\ S c <= tick /\
      member_outcome i a ds limits G r RUnit (equal_post St ix op) qs R result /\
      done picks history target /\
      operand_exit i entry picks history tau own held call F R tick result k K a r [] tick result.

Theorem equality_return : forall i entry plan head sigma own h k K a N n ix r f fw fs d v p c op ds limits G St done,
  let stack := conversion_stack (S n) k K in
  let L := read_heap a N (S n) ix r f fw fs in let M := completed_heap L ix d v in
  let F := operand_stack f d stack in
  let opening := converted_tail a (S n) p f d equal_result in
  let start := (sigma,Running opening F (State M c)) in
  a < S n -> S n < f -> f < d -> (Z.of_nat (S r) < 4294967296)%Z -> fits_index ix ->
  operand_is v op ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  through_call i entry (table_reply i plan) head start ->
  client_at i (at_host i sigma own h opening F) start ->
  resumes i entry n done ->
  equal_delivery i entry plan head sigma own h k K a N (S n) ix r f fw fs d v p c op ds limits G St done.
Proof.
  intros * Low Fresh Old Small Fit Value Model Before At Finish.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Read).
  assert (Root : a < c) by exact (NativeCxxLogic.fetch_root _ _ _ _ Read (running_below _ _ _ _ _ _ _ _ At)).
  unfold M,completed_heap,operand_store in Read.
  rewrite !NativeCxxLogic.fetch_there in Read by (cbn [root at_cell]; lia).
  destruct (finish_equal (actual i) a (S n) p f d F L c ix v fields Read ltac:(lia))
    as (call & Back & Text).
  set (cmd := equal_cmd a d call).
  destruct (client_progress i entry head plan sigma own h opening F M c (fun _ => cmd)
    F (State M (S c)) (Normal (RVal VUnit)) [] Before At Text)
    as (es & events & saved & Cost & Paid & Walk & Run & Ready).
  destruct (equal_operands a L ix d v op ltac:(lia) Fit Value) as [Left Right].
  pose proof (project_member i entry (head ++ es) plan sigma own saved M (S c) a equal_method
    [RLoc (at_cell (S d));RLoc (payload d)] call F ds limits G r RUnit (equal_post St ix op) St n done
    Run Ready Model Finish (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))
    (fun E => NativeKernelLinearConstraints.equal_at ds limits G M (S c) a r St _ _ _ _
       (NativeUnrRun.choosing_as E) (running_below _ _ _ _ _ _ _ _ Ready) ltac:(lia) Model Left Right)) as Reply.
  exists call,es,events,saved.
  split; [exact Back|]. split; [exact Cost|]. split; [exact Paid|].
  split; [exact Walk|]. split; [exact Run|]. split; [exact Ready|].
  split.
  { destruct Value as (rows & z & Eq & Same & Rows & Constant). exists rows,z.
    split; [exact Eq|]. apply returned_copy. apply use_operand.
    - unfold M,completed_heap,operand_store. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
      rewrite Eq. apply NativeCxxHeapLogic.lookup_cons_eq.
    - intros store spot tree Get Clock Held Bound.
      assert (Source : fetch M (payload d) = Some (enc_expression rows z)).
      { unfold M,completed_heap. rewrite NativeCxxLogic.fetch_there by (change (d <> S d);lia).
        rewrite Eq. exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _). }
      refine (run_comparison i entry plan (head ++ es) sigma own saved F M (S c) a d ix (payload d)
        rows z call k K r store spot tree ds limits G St Model (NativeCxxLogic.fetch_here _ _ _ [] _)
        ltac:(lia) Source ltac:(change (d <> a);lia) Constant Get Held Bound Run Ready _).
      intros picks trace held Q tick result tag Put Level Shape All End.
      destruct (completed_update _ _ _ _ _ _ _ _ _ _ _ Low Fresh Old (ex_intro _ tag Put))
        as (H & -> & _).
      refine (finish_converted i entry _ _ sigma own held k K a H (S n) ix r f fw fs d v call tick result
        Low Fresh Old Small All End Level _).
      destruct result as [out|e]; [|exact I]. destruct Shape as (ok & value & Eq').
      exists ok,value. exact (conj Eq' Back). }
  intro policy. destruct (Reply policy) as (qs & tau & T & tick & result & cell &
    Local & Through & End & Store & Later & Out & Closed).
  destruct (completed_update _ _ _ _ _ _ _ _ _ _ _ Low Fresh Old Store) as (H & -> & New).
  exists qs,tau,H,tick,result,cell.
  split; [exact Local|]. split; [exact Through|]. split; [exact End|]. split; [exact New|].
  split; [exact Later|]. split; [exact Out|]. split; [exact Closed|].
  refine (finish_converted i entry _ _ tau own _ k K a H (S n) ix r f fw fs d v call tick result
    Low Fresh Old Small Through End _ _).
  - destruct result as [x|e].
    + destruct Out as [(b & U & _ & Builder & _)|(err & _ & _ & Level)]; [|exact Level].
      exact (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder))).
    + exact (proj2 (proj2 Out)).
  - destruct result as [x|e]; [|exact I].
    destruct Out as [(b & U & -> & _)|(err & -> & _)];
      [exists true,b|exists false,err]; exact (conj eq_refl Back).
Qed.
