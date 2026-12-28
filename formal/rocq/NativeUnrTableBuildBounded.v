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


Definition finite_tail := Eval vm_compute in match expression_cases with
  | SSeq (SIf _ _ _ _ (SIf _ _ _ _ (SIf _ _ _ _ (SBlock (SSeq _ tail))))) _ => tail
  | _ => SSkip end.
Definition value_store := Eval vm_compute in match expression_cases with
  | SSeq _ tail => tail | _ => SSkip end.

Definition finite_ask := Eval vm_compute in match finite_tail with
  | SSeq _ tail => tail | _ => SSkip end.
Definition finite_record := Eval vm_compute in match finite_ask with
  | SSeq _ tail => tail | _ => SSkip end.
Definition finite_end env d ret :=
  run_statement subtract_kind None (expression_names env d) finite_tail (fun _ => done CNext) ret.
Definition finite_store env d ret v :=
  NativeUnrLibrary.assign_from kernel_layout (constant_field (at_cell (S d))) v
    (fun _ => run_statement subtract_kind None (expression_names env d) finite_ask (fun _ => done CNext) ret).
Definition finite_result env d ret v :=
  NativeUnrSource.declare_names kernel_layout division_scope (TyConst TyAuto) ["least";"greatest"] v
    (expression_names env d)
    (fun e => run_statement subtract_kind None e finite_record (fun _ => done CNext)) ret.
Definition centered_args ty z := [RLoc ty; RVal (V_wide z)].
Definition constant_at d := constant_field (extend 0 (at_cell d) PSome).

Lemma begin_centered : forall E M n a term ty f key d K w s poly g rs c ret,
  let N := expression_cells M d w s poly g rs 0 in let env := prepared_env a term ty n f key in
  fits_wide (snd poly) ->
  passage E [] (Running (finite_end env d ret) K (State N c))
    (Running (Invoke 432 (centered_args ty (snd poly)) (finite_store env d ret)) K (State N (S c))).
Proof.
  intros * Wide.
  assert (Read : lookup d N = Some (Cell 0 (NativeUnrTablePathValue.read_object w s poly))).
  { unfold N,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Read) as Found.
  assert (Const : fetch N (constant_at d) = Some (V_wide (snd poly))).
  { unfold fetch. change (root _) with d. rewrite Read. reflexivity. }
  assert (Arrow : NativeUnrMarks.iterator_here kernel_marks division_scope (EId "read" []) = false)
    by (vm_compute; reflexivity).
  expose_source. apply pass_order. intro u.
  eapply NativeUnrTablePathConvertScope.arguments_in_order with (rs:=centered_args ty (snd poly)).
  constructor; [intro h; apply resting|]. constructor; [|constructor]. intro h.
  expose_source. rewrite Arrow. expose_source.
  do 2 (eapply pass_load; [exact Found|reflexivity|reflexivity|expose_source]).
  eapply pass_part; [exact Read|reflexivity|expose_source].
  eapply pass_load; [exact Const|reflexivity|reflexivity|expose_source].
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Wide)).
  apply resting.
Qed.

Lemma finite_call : forall E M n a term ty f key d K w s poly g rs c ret z fields,
  let N := expression_cells M d w s poly g rs 0 in let env := prepared_env a term ty n f key in
  fits_wide z -> fetch (expression_cells M d w s poly g rs z) (at_cell a) = Some (VObj C_Builder fields) ->
  passage E [] (Running (finite_store env d ret (RVal (V_wide z))) K (State N c))
    (Running (wrap_call a (at_cell (S d)) ty (finite_result env d ret)) K
      (State (expression_cells M d w s poly g rs z) c)).
Proof.
  intros * Wide Builder.
  assert (Root : fetch N (at_cell (S d)) = Some (enc_expression rs 0))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide 0) Root eq_refl) as Old.
  expose_source. eapply pass_peek; [exact Old|reflexivity|expose_source].
  rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Wide)).
  eapply pass_write with (M:=expression_cells M d w s poly g rs z); [exact Root|reflexivity|apply NativeCxxLogic.assign_here; reflexivity|].
  expose_source. eapply pass_peek; [exact Builder|reflexivity|apply resting].
Qed.

Definition range_value l h := VPair (V_wide l) (V_wide h).
Definition range_cells M (b : nat) l h := (b,Cell 0 (range_value l h))::M.
Definition range_names env d b :=
  ("greatest",LRef RAny (NativeCxxValue.member (at_cell b) s_second))::
  ("least",LRef RAny (NativeCxxValue.member (at_cell b) s_first))::expression_names env d.
Definition finite_ready env d b ret :=
  run_statement subtract_kind None (range_names env d b) finite_record
    (fun _ => done CNext) (fun u => Leave (ret u)).

Lemma finite_binds : forall E M env d b l h ret K,
  passage E [] (Running (finite_result env d ret (wide_result l h)) K (State M b))
    (Running (finite_ready env d b ret) (Automatic b::K) (State (range_cells M b l h) (S b))).
Proof.
  intros. expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|apply resting].
Qed.

(* The centered constant is the only change to the caller's expression.
   Its existing terms table is borrowed by wrap_range and remains live. *)
Theorem centered_range : forall i u sigma own h K M a term ty n f key d w s poly g rs c ret z
    ds limits G r St D donor,
  let env := prepared_env a term ty n f key in
  let cmd := finite_store env d ret (RVal (V_wide z)) in
  let first := at_host i sigma own h cmd K in
  let origin := (sigma,Running cmd K (State (expression_cells M d w s poly g rs 0) c)) in
  NativeCxxLogic.below d M -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ok w = true -> fits_wide z ->
  holds_terms (memory (blocks D)) donor rs -> NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  every (fun x => fst x < List.length (Linear.svars St)) rs -> client_at i first origin ->
  exists b low high es events final,
    let code := finite_ready env d b ret in
    let finish := at_host i sigma own final code (Automatic b::K) in
    let P := expression_cells M d w s poly g rs z in
    let target := (sigma,Running code (Automatic b::K) (State (range_cells P b low high) (S b))) in
    c <= b /\ fits_wide low /\ fits_wide high /\
    physical_path first events finish /\ requests es = [] /\ requests events = [] /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target.
Proof.
  intros * Below Model Ty OK Zfit Held Small Bounds At.
  set (P := expression_cells M d w s poly g rs z).
  set (Q := expression_cells M d w s poly g rs 0).
  pose proof (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) as Early. change (a < d) in Early.
  assert (Builder : NativeKernelLinear.builder_at P a ds limits G r St).
  { unfold P,expression_cells. apply builder_above; [apply builder_above; [exact Model|lia]|lia]. }
  pose proof (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fs Get].
  assert (Read : fetch P ty = Some (type_value w s)).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Below).
    unfold P,expression_cells. rewrite !NativeCxxLogic.fetch_there by lia. exact Ty. }
  set (k := finite_result env d ret).
  set (call := wrap_call a (at_cell (S d)) ty k).
  assert (First : reads_to i u sigma own cmd K (State Q c) call K (State P c)).
  { apply reads_client. exact (finite_call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Zfit Get). }
  destruct (First h At) as (xs & ys & entry & Walk & No & Free & Through & Begin).
  destruct (wrap_range_invoked i u sigma own entry K P c a (at_cell (S d)) ty k ds limits G r St rs z w s
      D donor Builder (NativeCxxLogic.fetch_here _ _ _ [] _) Zfit Read OK Held Small Bounds Begin)
    as (qs & ps & saved & b & l & v & Path & Nq & Np & Invoked & Back & Paid & Later & L & H).
  pose proof (finite_binds (actual i) P env d b l v ret K) as Last.
  destruct (reads_client i u sigma own _ _ _ _ _ _ Last saved Back) as
    (us & vs & final & Exit & Nu & Nv & Bound & End).
  exists b,l,v,(xs ++ qs ++ us),(ys ++ ps ++ vs),final.
  split; [exact Later|]. split; [exact L|]. split; [exact H|].
  split; [eapply physical_join; [exact Walk|eapply physical_join; [exact Path|exact Exit]]|].
  split; [unfold requests in *; rewrite !flat_map_app,No,Nq,Nu; reflexivity|].
  split; [unfold requests in *; rewrite !flat_map_app,Free,Np,Nv; reflexivity|].
  split; [|exact End]. apply keep_course; [|intros [Bad|Bad]; discriminate Bad].
  eapply course_app; [exact (proj1 Through)|].
  eapply course_app; [exact (proj1 Invoked)|exact (proj1 Bound)].
Qed.
