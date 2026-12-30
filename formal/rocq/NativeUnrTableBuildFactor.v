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
From CppL Require Import NativeUnrTableBuildWrapProduct NativeUnrTableScaleMultiply NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildBounded NativeUnrTableBuildWrapTools NativeUnrTableDepth.
From CppL Require NativeUnrTablePathMove NativeUnrTableIndexGuard.
From CppL Require Import NativeUnrTableBuildRecord.
From CppL Require Import NativeUnrTableBuildPush NativeUnrTableSubtractLoop NativeUnrTablePathSingleton NativeUnrTableNaturalInsert NativeUnrTableSubtractCopy.
From CppL Require NativeKernelLogic NativeUnrTablePathWrapText NativeUnrTablePathWrapTerm
  NativeUnrTablePathFind NativeUnrTableCoefficients.
From CppL Require Import NativeUnrTableBuildWrapInsert NativeUnrTablePathConvertText.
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
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Definition factor_value ix := VExp (RInt (KU 32)) (RClass C_CoreError) true (V_index ix).
Definition factor_cells M d w s poly g rs b ix :=
  (b, Cell 0 (factor_value ix))::expression_cells M d w s poly g rs 0.
Definition factor_write d b args k :=
  Invoke 137 (inserting (result_terms (S d)) (payload b) args) k.
Definition inserted_terms rs ix z r :=
  NativeUnrTablePathWrapTerm.placed_rows rs (NativeKernelLinear.below_count ix rs) ix z r.

(* A factor with a previously registered variable can belong anywhere in
   this expression. Its rank is determined by the actual tree descent. *)
Theorem insert_factor_segment : forall i u sigma own h k K M d w s poly g rs b ix c D cq tag t keys args z,
  let L := factor_cells M d w s poly g rs b ix in
  let cmd := factor_write d b args k in
  let before := at_host i sigma own h cmd K in let start := (sigma,Running cmd K (State L c)) in
  S d < b -> fits_index ix -> fits_wide z ->
  natural_table T_terms D cq tag t keys -> holds_terms (memory (blocks D)) t rs ->
  NativeKernelLinear.has_key ix rs = false ->
  insert_arguments T_terms L 137 args (V_wide z) (V_wide z) ->
  client_at i before start ->
  exists full tree keys' g' held result es events,
    let each := inserted_terms rs ix z result in
    let N := factor_cells M d w s poly g' each b ix in
    let ready := response_point (actual i) sigma own held k K result 0 in
    let target := (sigma,ends k K (State N (S c)) result) in
    let from := Site (result_terms (S d)) cq (autos D) (blocks D) (operation D) (asked D) in
    let out := Site (result_terms (S d)) cq (autos D) (blocks full) (operation full) (asked full) in
    walk segment event segment_step (AtSite from before) events (AtClient out ready) /\
    serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)] =
      (match result with Normal _ => None | Thrown e => Some e end) /\
    requests es = requests events /\
    requests es = [(c,0,[Row (i_key T_terms) (i_value T_terms)])] /\
    charged (actual i) result (requests es) /\
    through_call i start (table_reply i u) es target /\ client_at i ready target /\
    natural_table T_terms full cq tag tree keys' /\ holds_terms (memory (blocks full)) tree each.
Proof.
  intros * Fresh Index Wide Table (_ & _ & _ & Rows & Fit & Sorted) Absent Args At.
  set (stored := HStore (State [] c) (State L c)
    (State (memory (blocks D)) (next (blocks D))) (operation D) (asked D)).
  assert (Natural : natural_table T_terms stored cq tag t keys) by exact Table.
  assert (Own : own_object (result_terms (S d)))
    by (split; [reflexivity|constructor; [eexists; reflexivity|constructor]]).
  assert (Key : fetch L (payload b) = Some (V_index ix)).
  { unfold L,factor_cells,fetch. change (root _) with b. rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  assert (Map : map_at T_terms (rows t) g (State L c) (result_terms (S d))).
  { rewrite Rows. exists (enc_expression rs 0). split; [|split; [left|];reflexivity].
    cbn [memory]. unfold L,factor_cells.
    rewrite NativeCxxHeapLogic.lookup_cons_ne by (change (S d <> b);lia).
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (insert_segment i u (autos D) T_terms sigma own h k K L c (memory (blocks D))
    (next (blocks D)) (operation D) (asked D) cq tag t keys g (result_terms (S d)) (payload b)
    ix 137 args (V_wide z) (V_wide z) Natural Map Own Key Index Args (wide_coerces _ Wide) At)
    as (full & physical & es & body & ns & saved & N & endc & result & t' & keys' & gen &
      Walk & Safe & Costs & Alike & _ & _ & _ & _ & Clock & Later & Charge &
      Through & Ready & New & Field & Written & Body & Put & _).
  assert (Rank : forall j hit, stands keys ix j hit ->
    hit = false /\ j = NativeKernelLinear.below_count ix rs).
  { intros j hit Search.
    destruct Table as (_ & _ & _ & (Keys & _) & _).
    unfold indexed in Keys. rewrite Rows in Keys.
    destruct (NativeUnrTableCoefficients.coefficient_rank _ _ _ _ _ Keys Sorted Search) as [Pos Found].
    split; [rewrite <- Found; exact Absent|symmetry; exact Pos]. }
  destruct (NativeUnrTablePathWrapTerm.place_missing _ stored _ _ rs keys _ _ _ _ _ _ _ _ _
    (proj1 (proj2 (proj2 Table))) (proj1 (proj2 (proj2 New))) Rows Rank Alike Put)
    as (Spent & Tick & WrittenRows).
  assert (Cost : endc = S c) by exact (eq_trans (eq_sym Clock) Tick). clear Clock. subst endc.
  pose proof (closed_term _ _ _ _ _ _ Body) as Exit.
  pose proof (truns_questions _ _ _ _ _ _ Exit) as Bill. rewrite Spent in Bill.
  assert (Other : root (result_terms (S d)) <> b) by (change (S d <> b); lia).
  unfold L,factor_cells in Written.
  destruct (term_under _ _ _ _ _ _ _ _ _ _ _ _ Other Written Field)
    as (V & -> & Store & Map1).
  unfold expression_cells in Store.
  pose proof (saved_working _ _ _ _ _ _ _ _ _ _ _ _ _ Store Map1 WrittenRows) as Same. subst V.
  assert (Fit' : rows_fit (inserted_terms rs ix z result)).
  { destruct result; [|exact Fit]. apply NativeKernelLinear.every_insert; [exact Fit|exact (conj Index Wide)]. }
  exists full,t',keys',gen,(at_clock saved (S c)),result,es,(body ++ [exit_event physical]).
  replace (State (memory (blocks D)) (next (blocks D))) with (blocks D) in Walk by (destruct (blocks D); reflexivity).
  split; [exact Walk|]. split.
  { destruct Put as (_ & _ & _ & _ & j & [(a & AtKey & _)|(AtKey & _ & _ & Insert)]).
    { now discriminate (proj1 (Rank _ _ AtKey)). }
    cbn [next client] in Insert.
    destruct (serve (actual i) c 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|].
    - destruct Insert as [Value _]. subst physical. destruct result;[contradiction|]. f_equal. exact Alike.
    - destruct Insert as [Value _]. subst physical. destruct result;[reflexivity|contradiction]. }
  split; [exact Costs|].
  split; [exact (eq_trans Costs Bill)|]. rewrite Costs.
  exact (conj Charge (conj Through (conj Ready (conj New
    (held_table _ _ _ _ _ _ New WrittenRows Fit'))))).
Qed.

Theorem insert_factor : forall i u sigma own h k K M d w s poly g rs b ix c D cq t keys args z,
  let L := factor_cells M d w s poly g rs b ix in
  let cmd := factor_write d b args k in
  let before := at_host i sigma own h cmd K in let start := (sigma,Running cmd K (State L c)) in
  S d < b -> fits_index ix -> fits_wide z ->
  natural_table T_terms D cq 0 t keys -> holds_terms (memory (blocks D)) t rs ->
  NativeKernelLinear.has_key ix rs = false ->
  insert_arguments T_terms L 137 args (V_wide z) (V_wide z) ->
  client_at i before start ->
  exists full tree keys' g' held result es events,
    let each := inserted_terms rs ix z result in
    let N := factor_cells M d w s poly g' each b ix in
    let ready := response_point (actual i) sigma own held k K result 0 in
    let target := (sigma,ends k K (State N (S c)) result) in
    physical_path before events ready /\ requests es = requests events /\
    requests es = [(c,0,[Row (i_key T_terms) (i_value T_terms)])] /\
    charged (actual i) result (requests es) /\
    through_call i start (table_reply i u) es target /\ client_at i ready target /\
    natural_table T_terms full cq 0 tree keys' /\ holds_terms (memory (blocks full)) tree each.
Proof.
  intros * Fresh Index Wide Table Held Absent Args At.
  destruct (insert_factor_segment i u sigma own h k K M d w s poly g rs b ix c D cq 0 t keys args z
    Fresh Index Wide Table Held Absent Args At)
    as (full & tree & keys' & g' & saved & result & es & events & Walk & _ & Rest).
  exists full,tree,keys',g',saved,result,es,events.
  exact (conj (physical_member _ _ _ _ _ Walk) Rest).
Qed.
