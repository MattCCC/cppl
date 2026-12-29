(* Declarations in the two wrap branches accumulate above the operand
   and converted expression. Only the older Builder can change during
   insertion or equality. Peel these declarations in their source order
   on both normal return and unwind. *)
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
From CppL Require Import NativeUnrTablePathConvertTarget NativeUnrTablePathConvertLift.
From CppL Require Import NativeUnrTablePathConvertMachine NativeUnrTablePathWrapTerm
  NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableSubtractCopy
  NativeUnrTableSubtractText NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTablePathWrapText NativeUnrTablePathConvertEqual.
From CppL Require NativeKernelLinearTranslation NativeKernelLogic.
From CppL Require Import NativeUnrTablePathWrapCopy.
From CppL Require NativeUnrTableFactory.
From CppL Require Import NativeUnrTablePathWrapPush.
From CppL Require Import NativeUnrTablePathWrapStore.
From CppL Require Import NativeUnrTablePathWrapIndex.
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

Local Abbreviation anchored n K := (In (S n) (NativeUnrBufferStack.automatics K)).
Local Abbreviation settled := (Normal (RVal VUnit)).

Inductive wrap_frame k K a n ix r f fw fs d v :
    list frame -> NativeCxxLogic.heap -> (control -> command) -> Prop :=
| frame_base N cont :
    a < n -> n < f -> f < d ->
    (forall x, cont (CReturn x) = operand_leave n (CReturn x)) ->
    wrap_frame k K a n ix r f fw fs d v (operand_stack f d (conversion_stack n k K))
      (completed_heap (read_heap a N n ix r f fw fs) ix d v) cont
| frame_extra F M cont b cell :
    a < b -> wrap_frame k K a n ix r f fw fs d v F M cont ->
    wrap_frame k K a n ix r f fw fs d v (Automatic b :: F) ((b,cell)::M) (fun u => Leave (cont u)).

Lemma replace_frame : forall k K a n ix r f fw fs d v F M cont cell,
  wrap_frame k K a n ix r f fw fs d v F M cont ->
  wrap_frame k K a n ix r f fw fs d v F (update a cell M) cont.
Proof.
  intros * Stack. induction Stack as [N ret Low Fresh Old Back|F M ret b local Apart _ IH].
  - destruct (completed_update a N n ix r f fw fs d v _ Low Fresh Old (ex_intro _ cell eq_refl))
      as (H & Store & Changed).
    rewrite Store. now constructor.
  - rewrite NativeUnrTableTree.update_cons_ne by lia. now constructor.
Qed.

Definition exit_through (cont : control -> command) F M c result :=
  ends (fun x => cont (CReturn x)) F (State M c) result.

Lemma peel_wrap : forall E k K a n ix r f fw fs d v F M cont c result,
  wrap_frame k K a n ix r f fw fs d v F M cont ->
  NativeKernelLinear.level_at M a r ->
  exists N,
    let L := read_heap a N n ix r f fw fs in
    a < n /\ n < f /\ NativeKernelLinear.level_at L a r /\
    passage E [] (exit_through cont F M c result)
      (ends (fun x => Leave (Leave (return_from_type n x))) (reading_stack f (conversion_stack n k K))
        (State L c) result).
Proof.
  intros * Stack. induction Stack as [N ret Low Fresh Old Back|F M ret b local Apart _ IH]; intro Level.
  - exists N. split; [exact Low|]. split; [exact Fresh|]. split.
    { unfold NativeKernelLinear.level_at,completed_heap,operand_store in Level.
      rewrite !NativeCxxLogic.fetch_there in Level by (cbn [root];lia). exact Level. }
    destruct result as [out|e]; cbn [exit_through ends].
    + rewrite Back. apply pass_leave. apply pass_leave. apply resting.
    + apply pass_drop. apply pass_drop. apply resting.
  - unfold NativeKernelLinear.level_at in Level.
    rewrite NativeCxxLogic.fetch_there in Level by (cbn [root];lia).
    destruct (IH Level) as (N & Low & Fresh & Base & Rest).
    exists N. split; [exact Low|]. split; [exact Fresh|]. split; [exact Base|].
    destruct result as [out|e]; cbn [exit_through ends] in *.
    + apply pass_leave. exact Rest.
    + apply pass_drop. exact Rest.
Qed.

Lemma finish_wrap : forall i entry plan head sigma own h k K a n ix r f fw fs d v F M cont c call prior result,
  let node := response_point (actual i) sigma own h call F prior 0 in
  let site := (sigma,ends call F (State M c) prior) in
  wrap_frame k K a n ix r f fw fs d v F M cont ->
  NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  through_call i entry (table_reply i plan) head site ->
  client_at i node site ->
  ends call F (State M c) prior = exit_through cont F M c result ->
  operand_exit i entry plan head sigma own h call F M c prior k K a r [] c result.
Proof.
  intros * Stack Level Small Run At Same.
  destruct (peel_wrap (actual i) _ _ _ _ _ _ _ _ _ _ _ _ _ _ c result Stack Level)
    as (N & Low & Fresh & Base & End).
  refine (operand_ends i entry plan head sigma own h call F M c prior k K a r [] c result
    N n ix f fw fs Low Fresh Base Small Run At _).
  cbn [snd]. now rewrite Same.
Qed.

Definition wrap_equal i entry plan head sigma own h k K M c a b d call F ds limits G r post (done : closing) :=
  let site := (sigma,Running (reduced_equality a d b call) F (State M c)) in
  forall policy, exists qs tau N tick result cell,
    let held := replaced a cell tick h in let history := head ++ qs in
    let target := (tau,ends call F (State N tick) result) in
    let node := response_point (actual i) tau own held call F result 0 in
    let picks := combine_turns site plan policy in
    through_call i site (table_reply i policy) qs target /\
    through_call i entry (table_reply i picks) history target /\
    client_at i node target /\ (exists v, N = update a v M) /\ c <= tick /\
    member_outcome i a ds limits G r RUnit post qs N result /\
    done picks history target /\
    operand_exit i entry picks history tau own held call F N tick result k K a r [] tick result.

Theorem return_equal : forall i entry plan head sigma own h k K M c a b d call F ds limits G r post done
    n ix f fw fs v cont,
  wrap_frame k K a n ix r f fw fs d v F M (fun u => Leave (cont u)) ->
  (Z.of_nat (S r) < 4294967296)%Z -> reduced_return cont call ->
  member_result i entry head plan sigma own h M c a equal_method
    [RLoc (at_cell (S d));RLoc (at_cell b)] call F ds limits G r RUnit post done ->
  wrap_equal i entry plan head sigma own h k K M c a b d call F ds limits G r post done.
Proof.
  intros * Stack Small Back Reply policy.
  destruct (Reply policy) as (qs & tau & N & tick & result & cell &
    Local & Through & End & Store & Later & Out & Closed).
  exists qs,tau,N,tick,result,cell.
  split; [exact Local|]. split; [exact Through|]. split; [exact End|]. split; [exact Store|].
  split; [exact Later|]. split; [exact Out|]. split; [exact Closed|].
  destruct Store as [tag ->].
  refine (finish_wrap i entry _ _ tau own _ k K a n ix r f fw fs d v F _ _ tick call result result
    (replace_frame _ _ _ _ _ _ _ _ _ _ _ _ _ _ tag Stack) _ Small Through End _).
  - destruct result as [x|e]; [|exact (proj2 (proj2 Out))].
    destruct Out as [(b' & U & _ & Builder & _)|(err & _ & _ & Level)]; [|exact Level].
    exact (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder))).
  - destruct result as [x|e]; [|reflexivity].
    destruct Out as [(b' & U & -> & _)|(err & -> & _)]; cbn [exit_through ends]; now rewrite Back.
Qed.
