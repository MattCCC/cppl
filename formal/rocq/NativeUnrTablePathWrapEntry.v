(* The unbounded source case enters the wrap without auxiliary bounds.
   The converted variable and operand still inhabit the same two cells. *)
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
From CppL Require LinearConsistency.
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


Definition rejoin a n p f d rest u :=
  then_ (then_ (done u) (done CNext))
    (run_statement division_kind None (conversion_env a n p f d)
       (SSeq if_within rest) (fun _ => done CNext)) (operand_leave n).
Lemma rejoin_return : forall a n p f d rest v,
  rejoin a n p f d rest (CReturn v) = operand_leave n (CReturn v).
Proof. reflexivity. Qed.

Definition no_limits i entry plan head sigma own h k K a N n ix r f fs d v p body rest c w s x expr
    ds limits G U done :=
  let cmd := wrap_code a n p f d body rest in
  let F := operand_stack f d (conversion_stack n k K) in
  let M := completed_heap (read_heap a N n ix r f 0 fs) ix d v in
  let first := (at_host i sigma own h cmd F, head) in
  exists rs z,
    v = enc_expression rs z /\ expr_same rs z expr /\
    indexed_wrap i entry first plan sigma own F M a n p f d false 0 0
      (rejoin a n p f d rest) c w s x expr ds limits G r U ix rs z done.

Theorem without_limits : forall i entry plan head sigma own h k K a N n ix r f fs d v p body rest c w s x expr
    ds limits G U done,
  let cmd := wrap_code a (S n) p f d body rest in
  let F := operand_stack f d (conversion_stack (S n) k K) in
  let M := completed_heap (read_heap a N (S n) ix r f 0 fs) ix d v in
  let site := (sigma,Running cmd F (State M c)) in
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand
      (inspect_target (inspect_machine body rest))))) ->
  a < d -> fits_index ix -> operand_is v expr ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.machine_width w ->
  NativeKernelTrees.term_fits x -> root p <> a -> Linear.bounded (List.length (Linear.svars U)) expr ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) ->
  NativeKernelLinear.builder_at M a ds limits G r U ->
  through_call i entry (table_reply i plan) head site ->
  client_at i (at_host i sigma own h cmd F) site ->
  resumes i entry n done ->
  no_limits i entry plan head sigma own h k K a N (S n) ix r f fs d v p body rest c w s x expr
    ds limits G U done.
Proof.
  intros * Decl Old Fit (rs & z & -> & Same & Rows & Constant) OK Width Term Apart Bound Prim Model Run At Finish.
  destruct (pushed_site _ _ Decl) as (first & second & -> & Shape).
  exists rs,z. split; [reflexivity|]. split; [exact Same|].
  refine (run_index i entry (at_host i sigma own h cmd F,head) plan head sigma own h F M a (S n) p f d
    false 0 0 (rejoin a (S n) p f d rest) c w s x expr ds limits G r U ix rs z 1%Z 0%Z done n
    (follow_here _ _) Run At Finish _ Old Apart Model (NativeCxxLogic.fetch_here _ _ _ [] _) Fit
    _ Prim Same Rows Constant Bound OK Width Term (conj eq_refl eq_refl) _ _).
  - exact (or_intror (or_intror (or_intror (or_intror (or_intror (or_introl eq_refl)))))).
  - unfold M,completed_heap,operand_store.
    rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq.
  - unfold fits_wide; lia.
  - unfold fits_wide; lia.
Qed.
