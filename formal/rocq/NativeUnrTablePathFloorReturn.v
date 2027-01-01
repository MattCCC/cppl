(* A narrowing conversion computes both wrap bounds. The two floor calls
   run consecutively with the same continuation policy, then the live
   Builder and both wide locals enter the common index and append path. *)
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
From CppL Require NativeKernelModulusClock NativeKernelFloorTotal NativeKernelLinearWrap
  NativeKernelSpanArithmetic NativeKernelConversionSites NativeKernelConversionWitness.
From CppL Require Import NativeUnrTablePathFloor NativeUnrTablePathFloorHost
  NativeUnrTablePathWrapExit NativeUnrTablePathWrapFinish.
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

Definition bounded_wrap i entry plan head sigma own h k K a N n ix r f fw fs d v p rest c w s x expr
    ds limits G U (done : closing) :=
  let cmd := converted_tail a n p f d rest in
  let F := operand_stack f d (conversion_stack n k K) in
  let M := completed_heap (read_heap a N n ix r f fw fs) ix d v in
  let site := (sigma,Running cmd F (State M c)) in let start := at_host i sigma own h cmd F in
  forall policy, exists es tau lo hi saved,
    let send := ready_limits a n p f d lo hi in let L := limit_stack lo hi F in
    let B := limit_store w s fw fs M lo hi in
    let target := (tau,Running send L (State B (S hi))) in
    let final := at_host i tau own saved send L in
    let picks := combine_turns site plan policy in let trace := head ++ es in
    let first := (start,head) in
    c < lo /\ lo < hi /\ through_call i site (table_reply i policy) es target /\
    through_call i entry (table_reply i picks) trace target /\ client_at i final target /\
    done picks trace target /\ requests es = [] /\ followed start es final /\
    exists rs z,
      v = enc_expression rs z /\ expr_same rs z expr /\
      indexed_wrap i entry first picks tau own L B a n p f d true lo hi
        (limits_leave n) (S hi) w s x expr ds limits G r U ix rs z done /\
      finished_index i entry first picks tau own k K a d true (S hi) w s x expr ds limits G r U ix rs z done.

Theorem run_bounds : forall i entry plan head sigma own h k K a N n ix r f fw fs d v p body rest c w s x expr
    ds limits G U done,
  let cmd := converted_tail a (S n) p f d rest in
  let F := operand_stack f d (conversion_stack (S n) k K) in
  let M := completed_heap (read_heap a N (S n) ix r f fw fs) ix d v in
  let site := (sigma,Running cmd F (State M c)) in
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand
      (inspect_target (inspect_machine body rest))))) ->
  a < S n -> S n < f -> f < d -> (Z.of_nat (S r) < 4294967296)%Z -> fits_index ix -> operand_is v expr ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.machine_width w -> NativeKernelLinear.machine_width fw ->
  NativeKernelTrees.term_fits x -> root p <> a -> Linear.bounded (List.length (Linear.svars U)) expr ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) ->
  fetch M (at_cell (S f)) = Some (type_value fw fs) ->
  NativeKernelLinear.builder_at M a ds limits G r U ->
  through_call i entry (table_reply i plan) head site ->
  client_at i (at_host i sigma own h cmd F) site ->
  resumes i entry n done ->
  bounded_wrap i entry plan head sigma own h k K a N (S n) ix r f fw fs d v p rest c w s x expr
    ds limits G U done.
Proof.
  intros * Decl Low Fresh Old Small Fit (rs & z & -> & Same & Rows & Constant) OK Width Source
    Term Apart Bound Prim From Model Prefix At Finish policy.
  pose proof (floor_site _ _ Decl) as ->.
  assert (Target : fetch M (target_place p) = Some (type_value w s))
    by (eapply NativeCxxLogic.fetch_member; [exact Prim|reflexivity]).
  destruct (both_limits i policy sigma own h F M a (S n) p f d c w s fw fs ds limits G r U
    Target From Width Source Model At)
    as (es & tau & lo & hi & saved & Later & Last & Run & End & Quiet & Follow & _).
  pose proof (join_same _ _ _ _ _ _ _ _ Prefix Run ltac:(intros [Lost|Lost]; discriminate)) as Whole.
  set (B := limit_store w s fw fs M lo hi).
  set (L := limit_stack lo hi F). set (trace := head ++ es).
  set (picks := combine_turns site plan policy).
  set (first := (at_host i sigma own h cmd F,head)).
  assert (Slot : anchored n L) by
    (exact (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl))))))))).
  exists es,tau,lo,hi,saved. split; [exact Later|]. split; [exact Last|].
  split; [exact Run|]. split; [exact Whole|]. split; [exact End|]. split; [exact (Finish _ _ _ Whole Slot)|].
  split; [exact Quiet|]. split; [exact Follow|].
  exists rs,z. split; [reflexivity|]. split; [exact Same|].
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Read : fetch M (at_cell (S d)) = Some (enc_expression [(ix,1%Z)] 0))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  assert (Early : S d < c) by exact (NativeCxxLogic.fetch_root _ _ _ _ Read Below).
  assert (Kept : forall q val, fetch M q = Some val -> fetch B q = Some val).
  { intros q val Get. pose proof (NativeCxxLogic.fetch_root _ _ _ _ Get Below) as Before.
    unfold B,limit_store,limit_cell,floor_heap. rewrite !NativeCxxLogic.fetch_there by lia. exact Get. }
  assert (More : NativeKernelLinear.builder_at B a ds limits G r U)
    by (apply builder_above; [apply builder_above; [exact Model|lia]|lia]).
  assert (Step : indexed_wrap i entry first picks tau own L B a (S n) p f d true lo hi
    (limits_leave (S n)) (S hi) w s x expr ds limits G r U ix rs z done).
  { refine (run_index i entry first picks trace tau own saved L B a (S n) p f d true lo hi
      (limits_leave (S n)) (S hi) w s x expr ds limits G r U ix rs z
      (limit_value true w s fw fs) (limit_value false w s fw fs) done n (ex_intro _ es (conj eq_refl Follow))
      Whole End Finish Slot ltac:(lia) Apart More (Kept _ _ Read) Fit _ (Kept _ _ Prim)
      Same Rows Constant Bound OK Width Term _ _ _).
    - unfold B,limit_store,limit_cell,floor_heap,M,completed_heap,operand_store.
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq.
    - split.
      + unfold B,limit_store,limit_cell,floor_heap. rewrite NativeCxxLogic.fetch_there by (change (lo <> hi);lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _).
      + exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    - exact (proj2 (proj2 (proj2 (proj2 (floor_range true _ s _ fs Width Source))))).
    - exact (proj2 (proj2 (proj2 (proj2 (floor_range false _ s _ fs Width Source))))). }
  split; [exact Step|].
  pose proof (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ More))) as Level.
  eapply close_index; [|exact Level|exact Small|lia|exact Step].
  unfold L,B,limit_stack,limit_store,limit_cell,floor_heap,limits_leave.
  apply frame_extra; [lia|]. apply frame_extra; [lia|].
  apply frame_base; [exact Low|exact Fresh|exact Old|reflexivity].
Qed.
