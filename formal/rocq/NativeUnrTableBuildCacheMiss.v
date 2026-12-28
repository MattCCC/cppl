(* A miss either leaves during polynomial, returns its literal,
   or starts the factor traversal with both real locals in scope. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeCxxFrames Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableBuildPrefixFlow NativeUnrTableCache.
From CppL Require NativeUnrTablePathConvertScope NativeUnrTablePathValue NativeKernelPolynomial NativeKernelLinearValue NativeKernelLinearSteps.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableBuildWrapTail NativeUnrTableBuildWrapRange.
From CppL Require Import NativeUnrTableSubtractCopy NativeUnrTableBuildBounded.
From CppL Require LinearConsistency NativeUnrTableValueLookup
  NativeUnrTablePathCoverage NativeUnrTableCombination NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableBuildTogether
  NativeUnrTableValuesReceipt NativeUnrTableValuesClient NativeUnrTableSave
  NativeUnrTableBuildCacheModel NativeUnrTablePathFind.
From CppL Require Import NativeUnrTableBuildCached NativeUnrTableBuildWrapBound
  NativeUnrTableBuildWrapEnd NativeUnrTableBuildPush NativeUnrTableBuildWrapInsert.
From CppL Require NativeUnrTableBuildMonomials NativeUnrTablePathMove Semantics.
From CppL Require Import NativeUnrTableBuildCacheTail.
From CppL Require Import NativeUnrTableBuildReturn NativeUnrTableBuildCacheFinite.
From CppL Require Import NativeUnrTableBuildCacheRead.
From CppL Require Import NativeUnrTableBuildCacheScalar NativeUnrTableBuildCacheExact.
From CppL Require Import NativeUnrTableBuildCacheFinish.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.

Local Abbreviation index St := (List.length (Linear.svars St)).

Theorem miss_branches : forall i sigma own h M c a term ty n f key K v w s ds limits G r St
    extra B m (op part : nat) cq gq t,
  let cmd := value_miss a term ty n f key in
  let poly := Normalize.read w s v in
  let origin := (sigma,Running cmd K (State M c)) in
  let first := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell f) = Some (norm_value v) -> NativeKernelTrees.term_fits v ->
  fetch M ty = Some (type_value w s) -> fits_width w ->
  NativeUnrTablePathCoverage.cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  fetch M (at_cell key) = Some (enc_typed w s v) ->
  NativeUnrTableValueLookup.cache_link a M B m cq gq t -> client_at i first origin ->
  read_failure i sigma own h M c a term ty n f key K \/
  (Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\
   match poly with
   | ([],z) =>
       exists policy tau N nextc result,
         S c <= nextc /\ cache_path i policy own origin first tau (prepared_exit n) K N nextc result /\
         NativeKernelLinearMembers.moved a M N /\
         literal_update i a M N ds limits G r St cq gq w s v (Semantics.twrap w s z) result
   | _ => expression_started i sigma own h M c a term ty n f key K w s poly
   end).
Proof.
  intros i sigma own h M c a term ty n f key K v w s ds limits G r St
    extra B m op part cq gq t cmd poly origin first
    Ow Fit Builder Norm Size Ty Width Room Bound Key Link At.
  destruct (read_miss i sigma own h M c a term ty n f key K v w s ds limits G r St
    Ow Fit Builder Norm Size Ty Width At)
    as [Rejected|(OK & Items & Ready)]; [now left|].
  right. split; [exact OK|]. split; [exact Items|].
  fold poly in Items,Ready. destruct poly as [[|mono ms] z]; [|exact Ready].
  destruct Ready as (d & tau & es & events & last & Later & Below & Path & Cost & Run & Here).
  pose proof (NativeKernelLinearSteps.residue_wide w s z OK (proj1 (proj2 Items))) as Wide.
  destruct (literal_saved i tau own last K M a term ty n f key (prepared_exit n) d w s v z
    (S (S d)) ds limits G r St extra B m op part cq gq t
    Ow Fit Below Builder Ty OK Wide Room Bound Size Key Link Here)
    as (step & final & N & nextc & result & _ & Time & Suffix & Update).
  destruct (join_cache i (turn (actual i)) tau own last
    (expression_body (prepared_env a term ty n f key) (prepared_exit n) d)
    (expression_stack d K) (expression_cells M d w s ([],z) 0 [] 0) (S (S d))
    step origin first final (prepared_exit n) K N nextc result es events Path Cost Run Suffix)
    as [policy Joined].
  exists policy,final,N,nextc,result. split; [lia|exact (conj Joined Update)].
Qed.
