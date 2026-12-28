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
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableStaticTypes.
From CppL Require NativeKernelLinearValueModel.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathState.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTablePathConvertText NativeUnrTableSubtractLoop.
From CppL Require NativeUnrTablePathFind.
From CppL Require Import NativeUnrTableBuildMonomials NativeUnrTableBuildFactor
  NativeUnrTableBuildFactorCalls NativeUnrTableBuildReturn NativeUnrTableBuildWrapBound NativeUnrScope.
From CppL Require NativeUnrTableClientRoute NativeUnrTableSubtractCopy.
Module P := NativeUnrTablePathValue.
From CppL Require NativeKernelLogic NativeKernelRing Semantics.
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

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Abbreviation sleeping a M n := (memory (frame_at a M n false)).
Local Abbreviation choices i := (turn (actual i)).

Lemma chosen_operand : forall i sigma own k K s,
  owed i -> fit (environment i) ->
  reads_to i (turn (actual i)) sigma own (Choose k) K s (k (turn (actual i) (next s))) K (tick s).
Proof.
  intros * Ow Fit. cbv beta delta [reads_to]. intros origin target h At.
  assert (Turn : client_trace (NativeCxxOrderBridge.turning (actual i) (turn (actual i)))
    (Running (Choose k) K s) [Tick] (Running (k (turn (actual i) (next s))) K (tick s))).
  { econstructor; [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|constructor]. }
  pose proof (trace_course i _ _ _ _ Turn sigma) as Run.
  assert (Local : NativeUnrTableClientRoute.before_return i origin (List.length [Tick])).
  { intros [|e pre] y Steps Len; [inversion Steps; exact I | cbn in Len;lia]. }
  destruct (NativeUnrTableClientRoute.client_route i origin [Tick] target Run Ow Fit Local I own h At)
    as (h' & Walk & _ & Back).
  exists [Tick],[Tick],h'. split; [exact (physical_client _ _ _ Walk)|].
  split; [reflexivity|]. split; [reflexivity|].
  split; [apply keep_course; [exact Run | intros [Bad|Bad];discriminate]|exact Back].
Qed.

(* Both the factor and the coefficient remain alive through emplace. On
   success the next iteration inherits the actual tree. On refusal the
   factor goes out of scope as the exception reaches the loop. *)
Definition factor_stored i own ret K origin initial M d w s poly rs ix z cq :=
  exists tau gen result,
    let each := match result with
                | Normal _ => insert_at (NativeKernelLinear.below_count ix rs) (ix,z) rs
                | Thrown _ => rs end in
    bound_path i (choices i) tau own ret K origin initial
      (expression_cells M d w s poly gen each 0) result /\
    match result with
    | Normal CNext => exists full tree, natural_table T_terms full cq 0 tree (map fst each) /\
        holds_terms (memory (blocks full)) tree each
    | Thrown _ => True
    | _ => False
    end.

Lemma factor_before : forall i own ret K origin initial M d w s poly rs ix z cq
    mid point es events,
  physical_path initial events point -> requests events = requests es ->
  through_call i origin (table_reply i (choices i)) es mid ->
  factor_stored i own ret K mid point M d w s poly rs ix z cq ->
  factor_stored i own ret K origin initial M d w s poly rs ix z cq.
Proof.
  intros * Path Cost Run (tau & gen & result & Later & Table).
  exists tau,gen,result. split; [eapply wrapped_prefix; eassumption|exact Table].
Qed.

Lemma finish_factor : forall i sigma own h ret K M d w s poly g rs b ix c D cq t keys args z,
  let L := factor_cells M d w s poly g rs b ix in let F := Automatic b::K in
  let cmd := factor_write d b args (after_factor ret) in
  let before := at_host i sigma own h cmd F in let start := (sigma,Running cmd F (State L c)) in
  S d < b -> fits_index ix -> fits_wide z ->
  natural_table T_terms D cq 0 t keys -> holds_terms (memory (blocks D)) t rs ->
  NativeKernelLinear.has_key ix rs = false ->
  insert_arguments T_terms L 137 args (V_wide z) (V_wide z) ->
  client_at i before start ->
  factor_stored i own ret K start before M d w s poly rs ix z cq.
Proof.
  intros * Fresh Index Wide Table Kept Absent Args At.
  destruct (insert_factor i (choices i) sigma own h (after_factor ret) F M d w s poly g rs b ix c
    D cq t keys args z Fresh Index Wide Table Kept Absent Args At)
    as (full & tree & keys' & gen & held & result & es & events & Path & Cost & _ & Paid &
        Through & Ready & New & Map).
  exists sigma,gen. destruct result as [v|err].
  - exists (Normal CNext). split.
    + refine (wrapped_control i (choices i) sigma own ret K _ _ _ (Normal CNext)
        _ _ _ _ _ _ _ _ (S c) [] Path (eq_sym Cost) Through Ready _ _).
      * apply pass_leave,resting.
      * intros e Bad;discriminate Bad.
    + exists full,tree. split; [|exact Map].
      destruct New as (Order & Key & Header & _ & Below).
      pose proof (NativeUnrTableSubtractCopy.local_header full tree _ Map
        (NativeUnrTableSubtractCopy.unique_terms _ _ _ Map) Below) as Aligned.
      exact (conj Order (conj Key (conj Header (conj (proj1 (proj2 (proj2 (proj2 Aligned)))) Below)))).
  - exists (Thrown err). split; [|exact I].
    refine (wrapped_control i (choices i) sigma own ret K _ _ _ (Thrown err)
      _ _ _ _ _ _ _ _ (S c) [] Path (eq_sym Cost) Through Ready _ _).
    + apply pass_drop,resting.
    + rewrite app_nil_r. intros ex Eq Err. injection Eq as <-. exact (Paid err eq_refl Err).
Qed.

Lemma store_at : forall i sigma own h cmd F u ret K M d w s poly g rs b ix c D cq t keys args z,
  let L := factor_cells M d w s poly g rs b ix in
  let before := at_host i sigma own h cmd F in let start := (sigma,Running cmd F u) in
  S d < b -> fits_index ix -> fits_wide z ->
  natural_table T_terms D cq 0 t keys -> holds_terms (memory (blocks D)) t rs ->
  NativeKernelLinear.has_key ix rs = false ->
  insert_arguments T_terms L 137 args (V_wide z) (V_wide z) ->
  client_at i before start ->
  passage (actual i) [] (Running cmd F u)
    (Running (factor_write d b args (after_factor ret)) (Automatic b::K) (State L c)) ->
  factor_stored i own ret K start before M d w s poly rs ix z cq.
Proof.
  intros * Fresh Index Wide Table Kept Absent Args At Enter.
  destruct (reads_client i (choices i) sigma own _ _ _ _ _ _ Enter h At)
    as (es & events & last & Path & No & Free & Through & Ready).
  refine (factor_before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path
    (eq_trans Free (eq_sym No)) Through _).
  exact (finish_factor i sigma own last ret K M d w s poly g rs b ix c D cq t keys args z
    Fresh Index Wide Table Kept Absent Args Ready).
Qed.

Lemma single_stored : forall i sigma own h M n a term ty f key d K w s poly g rs b ix ret D cq t keys,
  let N := expression_cells M d w s poly g rs 0 in let env := prepared_env a term ty n f key in
  let k := P.front_resume (expression_names env d) subtract_kind None first_tail ret in
  let cmd := k (NativeUnrTablePathFind.as_index ix) in
  let before := at_host i sigma own h cmd K in let start := (sigma,Running cmd K (State N b)) in
  S d < b -> fits_index ix ->
  natural_table T_terms D cq 0 t keys -> holds_terms (memory (blocks D)) t rs ->
  NativeKernelLinear.has_key ix rs = false -> client_at i before start ->
  factor_stored i own ret K start before M d w s poly rs ix 1 cq.
Proof.
  intros * Fresh Index Table Kept Absent At.
  assert (One : fits_wide 1) by (vm_compute;split;discriminate || reflexivity).
  refine (store_at i sigma own h cmd K _ ret K M d w s poly g rs b ix (S (S b)) D cq t keys
    [RVal (V_wide 1)] 1 Fresh Index One Table Kept Absent _ At
    (single_write (actual i) M n a term ty f key d K w s poly g rs b ix ret Index)).
  apply EmplaceValue. exact (simple_wide _ One).
Qed.

Lemma exact_stored : forall i sigma own h M n a term ty f key d K w s poly g rs b ix ret
    D cq t keys j ps cf fs,
  let N := expression_cells M d w s poly g rs 0 in let env := prepared_env a term ty n f key in
  let k := P.loop_resume (expression_names env d) subtract_kind None exact_step (P.item_at d 0 j) ps ret in
  let tail := P.loop_return (expression_names env d) subtract_kind None exact_step ps ret in
  let cmd := k (NativeUnrTablePathFind.as_index ix) in
  let before := at_host i sigma own h cmd K in let start := (sigma,Running cmd K (State N b)) in
  S d < b -> fits_index ix -> nth_error (fst poly) j = Some (fs,cf) -> fits_wide cf ->
  natural_table T_terms D cq 0 t keys -> holds_terms (memory (blocks D)) t rs ->
  NativeKernelLinear.has_key ix rs = false -> client_at i before start ->
  factor_stored i own tail K start before M d w s poly rs ix cf cq.
Proof.
  intros * Fresh Index Position Wide Table Kept Absent At.
  refine (store_at i sigma own h cmd K _ tail K M d w s poly g rs b ix (S (S b)) D cq t keys
    _ cf Fresh Index Wide Table Kept Absent _ At
    (exact_write (actual i) M n a term ty f key d K w s poly g rs b ix ret j ps Index)).
  apply EmplaceLocal; [|exact (simple_wide _ Wide)].
  assert (Read : lookup d (factor_cells M d w s poly g rs b ix) =
      Some (Cell 0 (P.read_object w s poly))).
  { unfold factor_cells,expression_cells.
    do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  eapply NativeCxxLogic.fetch_member; [exact (P.read_item _ _ _ _ _ _ _ _ Read Position)|reflexivity].
Qed.

Theorem centered_stored : forall i sigma own h M n a term ty f key d K w s poly g rs b ix ret
    D cq t keys j ps cf fs ds limits G r St,
  let N := expression_cells M d w s poly g rs 0 in let env := prepared_env a term ty n f key in
  let k := P.loop_resume (expression_names env d) subtract_kind None finite_step (P.item_at d 0 j) ps ret in
  let tail := P.loop_return (expression_names env d) subtract_kind None finite_step ps ret in
  let cmd := k (NativeUnrTablePathFind.as_index ix) in
  let before := at_host i sigma own h cmd K in let start := (sigma,Running cmd K (State N b)) in
  owed i -> fit (environment i) -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  S d < b -> fits_index ix -> nth_error (fst poly) j = Some (fs,cf) -> fits_wide cf ->
  natural_table T_terms D cq 0 t keys -> holds_terms (memory (blocks D)) t rs ->
  NativeKernelLinear.has_key ix rs = false -> client_at i before start ->
  factor_stored i own tail K start before M d w s poly rs ix (Linear.centered w cf) cq.
Proof.
  intros * Ow Fit Below Model Ty OK Fresh Index Position Wide Table Kept Absent At.
  set (L := factor_cells M d w s poly g rs b ix).
  destruct (bounded_write (actual i) M n a term ty f key d K w s poly g rs b ix ret j ps cf fs
    Fresh Position Wide Index) as (choose & Head & Both).
  pose proof (reads_join i (choices i) sigma own _ _ _ _ _ _ _ _ _
    (reads_client _ _ _ _ _ _ _ _ _ _ Head)
    (chosen_operand i sigma own choose (Automatic b::K) (State L (S b)) Ow Fit)) as Begin.
  destruct (Begin h At) as (pre & out & front & Path & No & Free & Through & Ready).
  refine (factor_before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Path
    (eq_trans Free (eq_sym No)) Through _).
  destruct (Both (choices i (S b))) as (next_call & Enter & Resume).
  destruct (expression_builder M a d ds limits G r St ty w s poly g rs 0 Below Model Ty)
    as (Build & Read).
  assert (Builder : NativeKernelLinear.builder_at L a ds limits G r St).
  { destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Found).
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Found Below) as Earlier.
    change (a < d) in Earlier. apply builder_above; [exact Build|lia]. }
  assert (TypeAt : fetch L ty = Some (type_value w s)).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Below).
    unfold L,factor_cells. rewrite NativeCxxLogic.fetch_there by lia. exact Read. }
  destruct (scalar_invoked i sigma own front (choose (choices i (S b))) (Automatic b::K) L
    (S (S b)) next_call a ds limits G r St ty w s cf true Ow Fit Builder TypeAt OK Wide Ready Enter)
    as (clock & answer & _ & Value & tau & held & es & events & Walk & Cost & Run & Linked & Paid).
  destruct answer as [v|err].
  - cbn [scalar_reply] in Value. subst v. refine (factor_before _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Walk (eq_sym Cost) Run _).
    pose proof (NativeKernelLinearSteps.centered_wide _ _ _ OK Wide) as Center.
    refine (store_at i tau own held _ (Automatic b::K) _ tail K M d w s poly g rs b ix clock D cq t
      keys [RVal (V_wide (Linear.centered w cf))] _ Fresh Index Center Table Kept Absent _
      Linked (Resume _ clock)).
    apply EmplaceValue. exact (simple_wide _ Center).
  - exists tau,g,(Thrown err). split; [|exact I].
    refine (wrapped_control i (choices i) tau own tail K _ _ _ (Thrown err)
      _ _ _ _ _ _ _ _ clock [] Walk (eq_sym Cost) Run Linked _ _).
    + apply pass_drop,resting.
    + rewrite app_nil_r. intros ex Eq Err. injection Eq as <-. exact (Paid err eq_refl Err).
Qed.
