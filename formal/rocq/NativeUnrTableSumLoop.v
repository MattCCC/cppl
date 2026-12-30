(* Checker::contradiction. The automatic index is retired on every way out
   of the loop. The table then goes through the final scan or its destructor. *)
From Stdlib Require Import Sorting.Sorted List String Bool ZArith Arith Lia Sorting.Permutation.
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
  NativeUnrTableSubtractBridge NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps NativeUnrTableSubtractResult
  NativeUnrTableSubtractLoop NativeUnrTableCoefficients NativeUnrTableCombination NativeUnrTableAccumulate NativeUnrTableConstant NativeUnrTableSumExit
  NativeUnrTableCombineRows NativeUnrTableIndexGuard NativeUnrTableIteration NativeUnrTableScaleText NativeUnrTableZeroScan.
From CppL Require NativeKernelContradiction NativeUnrTableRegistrationRange.
From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.

Local Abbreviation F_active_ := ltac:(kernel_symbol "active_") (only parsing).


Definition outer_after a ty q pc ctl :=
  Leave ((match ctl with
    | CNext => combine_run sum_kind None (sum_constants a ty (sum_local q) (checker pc))
        final_scan test_constant
    | _ => done ctl
    end) leave_sum).
Definition turn_frames a ty q pc ret K :=
  Turns (outer_turn (index_scope a ty q pc)) (outer_after a ty q pc) ::
  Automatic (S (S a)) :: scale_stack a ret K.
Definition sum_input ms := VObj C_FarkasSum [(F_multipliers,row_vector ms)].
Definition check_call pc q := Invoke 317 [RLoc pc; RLoc q].

Local Opaque NativeUnrMarks.table_here NativeUnrMarks.table_entry.
Definition contradiction_text := Eval vm_compute in
  match kernel_function 317 with
  | Some f => match fn_body f with Some s => s | _ => SSkip end
  | _ => SSkip end.
Definition sum_body pc q :=
  combine_run sum_kind None [("sum",sum_local q);("this",checker pc)]
    contradiction_text (fun _ => done CNext) (fun u => NativeUnrSource.returned sum_kind u Return).

Lemma call_sum : forall E M n pc q ms ret K,
  fetch M q = Some (sum_input ms) ->
  passage E [] (Running (check_call pc q ret) K (State M n))
    (Running (sum_body pc q) (Caller ret :: K) (State M n)).
Proof.
  intros * Get. unfold check_call. nested_call. expose_source.
  eapply pass_peek; [exact Get|reflexivity|]. apply resting.
Qed.
Lemma start_sum_split : forall E M n K pc q m ms ret,
  fetch M q = Some (sum_input (m::ms)) ->
  let ty := table_type T_terms in
  exists k F,
    passage E [] (Running (check_call pc q ret) K (State M n))
      (Running (Begin (map_value T_terms []) k) F (State M n)) /\
    passage E [] (Running (Begin (map_value T_terms []) k) F (State M n))
      (Running (outer_turn (index_scope n ty q pc)) (turn_frames n ty q pc ret K)
        (State (indexed_sum M n 0 [] 0 0) (S (S (S n))))).
Proof.
  intros * Get ty. eexists _,_. split.
  - refine (passage_join _ _ _ _ [] _ (call_sum E M n pc q _ ret K Get) _).
    expose_source.
    rewrite vector_unmarked. expose_source.
    eapply pass_load; [exact (NativeCxxLogic.fetch_member _ _ F_multipliers _ _ Get eq_refl)|reflexivity|reflexivity|].
    expose_source. apply resting.
  - unfold ty. apply pass_begin. expose_source. apply pass_begin. expose_source.
    apply pass_begin. expose_source. step_control. apply resting.
Qed.

Lemma start_sum : forall E M n K pc q m ms ret,
  fetch M q = Some (sum_input (m::ms)) ->
  let ty := table_type T_terms in
  passage E [] (Running (check_call pc q ret) K (State M n))
    (Running (outer_turn (index_scope n ty q pc)) (turn_frames n ty q pc ret K)
      (State (indexed_sum M n 0 [] 0 0) (S (S (S n))))).
Proof.
  intros * Get ty.
  destruct (start_sum_split E M n K pc q m ms ret Get) as (k & F & Before & After).
  exact (passage_join _ _ _ _ [] _ Before After).
Qed.

Definition empty_diagnostic := "a contradiction must combine at least one constraint".
Definition empty_reason := [Text (String.length empty_diagnostic)].
Definition empty_outcome E n : ending rv :=
  match serve E n 0 empty_reason with
  | Some e => Thrown e
  | None => Normal (RVal (VExp RUnit RStr false (VStr empty_diagnostic)))
  end.

Lemma reject_empty : forall E M n pc q ret K,
  fetch M q = Some (sum_input []) ->
  passage E [(n,0,empty_reason)] (Running (check_call pc q ret) K (State M n))
    (ends ret K (State M (S n)) (empty_outcome E n)).
Proof.
  intros * Get. refine (passage_join _ _ _ _ [(n,0,empty_reason)] _ (call_sum E M n pc q _ ret K Get) _).
  expose_source. rewrite vector_unmarked. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_member _ _ F_multipliers _ _ Get eq_refl)|reflexivity|reflexivity|].
  expose_source. apply pass_acquire. cbn [next].
  change "a contradiction must combine at least one constraint" with empty_diagnostic.
  unfold empty_outcome,empty_reason.
  destruct (serve E n 0 [Text (String.length empty_diagnostic)]).
  - refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].
  - expose_source. step_control. apply resting.
Qed.

Lemma turn_again : forall E M n a ty g rs c j q pc ret K,
  let env := index_scope a ty q pc in let F := turn_frames a ty q pc ret K in
  fits_size (S j) ->
  passage E [] (Running (more_control env CNext) F (State (indexed_sum M a g rs c j) n))
    (Running (outer_turn env) F (State (indexed_sum M a g rs c (S j)) n)).
Proof.
  intros * J. refine (passage_join _ _ _ _ [] _
    (next_index E M n F a ty q pc j g rs c (Turn None) J) _).
  step_control. apply resting.
Qed.

Lemma turn_finished : forall E M n a ty g rs c ms q pc ret K,
  let env := index_scope a ty q pc in let F := turn_frames a ty q pc ret K in
  let N := indexed_sum M a g rs c (List.length ms) in
  fetch N (vector_at q) = Some (row_vector ms) ->
  fits_size (List.length ms) ->
  passage E [] (Running (outer_turn env) F (State N n))
    (Running (scan_start a ty (sum_local q) (checker pc))
      (scale_stack a ret K) (State (sum_heap M a g rs c) (S n))).
Proof.
  intros * Ms L.
  pose proof (more_indices E N n F a ty q pc ms _ (turn_index env)
    (NativeCxxLogic.fetch_here _ _ _ [] _) Ms L L) as Stop.
  rewrite Nat.ltb_irrefl in Stop.
  refine (passage_join _ _ _ _ [] _ Stop _). step_control. apply pass_leave. apply resting.
Qed.

Local Ltac unwind_turn :=
  refine (crossing _ _ (Action Unwind) _ _ [] _ _ _);
    [exact I|intros; reflexivity|].

Definition turn_error (r : ending control) : ending rv :=
  match r with Normal (CReturn v) => Normal v | Thrown e => Thrown e | _ => Normal (RVal VUnit) end.

Lemma turn_failed : forall E M n a ty g rs c j q pc ret K r,
  let env := index_scope a ty q pc in let F := turn_frames a ty q pc ret K in
  test_passed false r ->
  passage E [] (step_finish (more_control env) F (State (indexed_sum M a g rs c j) n) r)
    (ends ret K (State M n) (turn_error r)).
Proof.
  intros * [[msg ->]|[err ->]].
  - cbn [step_finish more_control]. step_control. apply pass_leave. apply pass_leave.
    apply pass_leave. step_control. apply resting.
  - cbn [step_finish]. unwind_turn. apply pass_drop. apply pass_drop. apply pass_drop.
    unwind_turn. apply resting.
Qed.
