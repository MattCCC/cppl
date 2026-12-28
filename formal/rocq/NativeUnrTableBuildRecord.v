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


Local Abbreviation max_vars := NativeUnrTablePathMove.full_message.
Definition wrap_indices := Eval vm_compute in match finite_record with
  | SSeq _ tail => tail | _ => SSkip end.
Definition wrap_registration := Eval vm_compute in match wrap_indices with
  | SSeq _ tail => tail | _ => SSkip end.
Definition wrapped_terms := Eval vm_compute in match wrap_registration with
  | SSeq _ tail => tail | _ => SSkip end.
Definition variable_names env d b j :=
  ("wrap",LObj (RInt (KU 32)) (at_cell j))::range_names env d b.
Definition start_variable env d b :=
  run_statement subtract_kind None (range_names env d b) wrap_indices (fun _ => done CNext).
Definition in_variable env d b j :=
  run_statement subtract_kind None (variable_names env d b j) wrap_registration (fun _ => done CNext).
Definition after_variable env d b j :=
  run_statement subtract_kind None (variable_names env d b j) wrapped_terms (fun _ => done CNext).
Definition can_register env d b ret (full : bool) :=
  let step := start_variable env d b in
  let leave := fun u => Leave (ret u) in
  if full then NativeUnrTablePathMove.report_full (fun r =>
     NativeUnrSource.finish kernel_layout subtract_kind r (fun x => then_ (done x) step leave))
  else step leave.
Lemma variables_not_table :
  NativeUnrMarks.table_here kernel_marks division_scope
    (EMember (EId "system_" []) "variables") = false.
Proof. vm_compute; reflexivity. Qed.

Lemma variable_test : forall E M n a term ty f key d b ret K xs c,
  let env := prepared_env a term ty n f key in
  fetch M (variables_at a) = Some (variables xs) ->
  (Z.of_nat (List.length xs) <= difference_max)%Z ->
  passage E [] (Running (finite_ready env d b ret) K (State M c))
    (Running (can_register env d b ret (2^32 - 1 <? Z.of_nat (List.length xs))%Z) K (State M (S c))).
Proof.
  intros * Get Short.
  destruct (NativeUnrTablePathMove.variable_system _ _ _ Get) as (cl & fields & Read).
  assert (Safe : NativeCxxInteger.in_kind (KU (Z.max 64 32)) (Z.of_nat (List.length xs)) = true)
    by (change (Z.of_nat (List.length xs) <= 2^63-1)%Z in Short;
        apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt; change (Z.of_nat (List.length xs) < 2 ^ 64)%Z]; lia).
  expose_source. eapply two_inputs with (v:=RVal (VInt (KU 64) (Z.of_nat (List.length xs))))
      (w:=RVal (VInt (KU 32) (2^32-1))).
  - intros h J. expose_source. apply NativeUnrTableIndexGuard.pass_remember.
    expose_source. eapply pass_peek; [exact Read|reflexivity|expose_source].
    rewrite variables_not_table. expose_source.
    eapply pass_inside_load; [exact Get|reflexivity|discriminate|expose_source].
    apply NativeUnrTableIndexGuard.pass_unchanged; [reflexivity|apply resting].
  - intros h J. expose_source. apply NativeUnrTableIndexGuard.pass_remember.
    expose_source. apply NativeUnrTableIndexGuard.pass_unchanged; [reflexivity|apply resting].
  - expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Safe),
      (NativeCxxInteger.convert_in_kind (KU (Z.max 64 32)) (2^32 - 1) ltac:(vm_compute; reflexivity)).
    destruct (2^32 - 1 <? Z.of_nat (List.length xs))%Z; apply resting.
Qed.

Lemma register_index : forall E M n a term ty f key d b ret K xs j,
  let env := prepared_env a term ty n f key in
  fetch M (variables_at a) = Some (variables xs) -> fits_index (List.length xs) ->
  passage E [] (Running (can_register env d b ret false) K (State M j))
    (Running (in_variable env d b j (fun u => Leave (Leave (ret u)))) (Automatic j::K)
      (born (V_index (List.length xs)) (State M j))).
Proof.
  intros * Get Fit.
  destruct (NativeUnrTablePathMove.variable_system _ _ _ Get) as (cl & fields & Read).
  expose_source. eapply pass_peek; [exact Read|reflexivity|expose_source].
  rewrite variables_not_table. expose_source.
  eapply pass_inside_load; [exact Get|reflexivity|discriminate|expose_source].
  assert (Safe : NativeCxxInteger.in_kind (KU 32) (Z.of_nat (List.length xs)) = true)
    by (apply andb_true_iff; split; [apply Z.leb_le; lia|apply Z.ltb_lt; exact Fit]).
  rewrite (NativeCxxInteger.convert_in_kind _ _ Safe). apply pass_begin. apply resting.
Qed.

Definition wrap_fields w s v lo hi :=
  [(F_role,VEnum E_VariableRole 1);(F_type,type_value w s);(F_term,enc_of_term v);
   (F_lowest,V_wide lo);(F_highest,V_wide hi)].

Lemma register_hint : forall E M n a term ty f key d b j ret K xs c w s v l h,
  let env := prepared_env a term ty n f key in let t := enc_of_term v in
  fetch M (variables_at a) = Some (variables xs) ->
  fetch M ty = Some (type_value w s) -> fetch M (at_cell f) = Some (norm_value v) ->
  fetch M (at_cell b) = Some (range_value l h) -> NativeKernelTrees.term_fits v ->
  fits_wide l -> fits_wide h ->
  passage E (copy_request t c)
    (Running (in_variable env d b j ret) K (State M c))
    (match refusal E t c with
     | Some e => Unwound e K (State M (after t c))
     | None => Running (variable_push a (wrap_fields w s v l h) (fun _ => after_variable env d b j ret))
          K (State M (after t c))
     end).
Proof.
  intros * Get Ty Norm Pair Fits L H.
  destruct (NativeUnrTablePathMove.variable_system _ _ _ Get) as (cl & fields & Read).
  pose proof Norm as CellAt. unfold fetch in CellAt. cbn [root at_cell] in CellAt.
  destruct (lookup f M) as [[tag z]|] eqn:Place; [|discriminate CellAt]. injection CellAt as ->.
  assert (Input : fetch M (extend tag (at_cell f) PSome) = Some t).
  { exact (NativeCxxLogic.fetch_extend M (at_cell f) PSome _ _ _ Place Norm eq_refl). }
  expose_source. eapply pass_peek; [exact Read|reflexivity|expose_source].
  rewrite variables_not_table. expose_source.
  do 2 (eapply pass_load; [exact Norm|reflexivity|reflexivity|expose_source]).
  eapply pass_part; [exact Place|reflexivity|expose_source].
  eapply pass_load; [exact Ty|reflexivity|reflexivity|expose_source].
  eapply pass_load; [exact Input|reflexivity|reflexivity|].
  unfold t,copy_request,after,refusal. unfold copy at 1. rewrite (NativeKernelTrees.tree_copies _ Fits).
  destruct (owns_storage (enc_of_term v)).
  1: apply pass_acquire; cbn [next]; destruct (serve E c 0 _); [apply resting|].
  all: expose_source; eapply pass_load;
    [exact (NativeCxxLogic.fetch_member _ _ s_first _ (V_wide l) Pair eq_refl)|reflexivity|reflexivity|expose_source].
  all: eapply pass_load;
    [exact (NativeCxxLogic.fetch_member _ _ s_second _ (V_wide h) Pair eq_refl)|reflexivity|reflexivity|expose_source].
  all: rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) L)),
     (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) H)); apply resting.
Qed.
