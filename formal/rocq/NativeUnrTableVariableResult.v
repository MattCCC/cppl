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

From CppL Require Import NativeUnrTableArguments.
From CppL Require Import NativeUnrTableBirth NativeUnrTableRegistrationInput NativeUnrTableRegistrationHost
  NativeUnrTableRegistrationNext NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain
  NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathBorrow NativeUnrTablePathGuard
  NativeUnrTablePathRepeat NativeUnrTablePathProduct NativeUnrTablePathCoverage
  NativeUnrTablePathWrite.
From CppL Require NativeKernelLinearFactors NativeKernelLinearConstraints NativeKernelLinearLevels
  NativeKernelSubtractDiagnostic NativeUnrBufferFuel Normalize NativeUnrTablePathValue NativeKernelCheckRefinement.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
From CppL Require Import NativeUnrTablePathMove.
From CppL Require Import NativeUnrTablePathEmplace NativeUnrTableCompared NativeUnrTablePickedWalk
  NativeUnrTablePickedPolicy NativeUnrTableBuilder NativeUnrTableDepth NativeUnrTableRegistrationFlow.
From CppL Require Linear NativeKernelLinearValueModel NativeKernelLinearSteps NativeUnrBufferStack NativeUnrBufferClosures.
From CppL Require Import NativeUnrTablePathValue NativeUnrTablePathReturn NativeUnrTablePathState.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).
From CppL Require NativeUnrTableValueLookup NativeUnrTablePathRanges.

Local Abbreviation cache_link := NativeUnrTableValueLookup.cache_link.
Local Abbreviation range_link := NativeUnrTablePathRanges.range_link.


Definition physical_variable i sigma own h k K M n a ty p ds limits G budget St prior w s
    ms index fs coefficient ts terms slot gen cq gq A method j xc xg rc rg :=
  let cmd := borrow_call a ty (factor_slot p) k in
  let site := (sigma,Running cmd K (State M n)) in let first := at_host i sigma own h cmd K in
  exists policy es tau held N d r,
    let target := (tau, ends k K (State N d) r) in
    let final := response_point (actual i) tau own held k K r 0 in
    followed first es final /\ through_call i site (table_reply i policy) es target /\
    client_at i final target /\
    variable_result i ds limits G budget St prior w s ms index fs coefficient ts terms a M n es (State N d) r /\
    (forall ix, r = Normal (as_index ix) ->
      exists D m vt B tree dt g X mx xt R mr rt,
        carrying i site policy es tau own held (k (as_index ix)) K N d
          a 0 D m slot gen vt cq gq tree dt g A B method j /\
        cache_link a N X mx xc xg xt /\ range_link a N R mr rc rg rt).

Lemma carried_tables : forall i origin plan history sigma own h cmd K M n
    a D m slot gen vt cq gq tree dt g A B method j,
  carrying i origin plan history sigma own h cmd K M n
    a 0 D m slot gen vt cq gq tree dt g A B method j ->
  variable_link a M D m slot gen vt /\ table_in (memory B) cq gq tree /\
  NativeCxxLogic.below (next B) (memory B) /\
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)).
Proof.
  intros * (_ & At & Area & _ & Vars).
  split; [exact Vars|]. split; [exact (proj1 Area)|]. split; [exact (proj1 (proj2 Area))|].
  pose proof (projected_view i sigma (fun _ => cmd) K own h M n (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
    by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
  exact (map_fetch _ _ _ _ _ (linked_view _ _ _ _ _ _ _ _ _ Area Tidy View)).
Qed.
