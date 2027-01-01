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
From CppL Require Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix.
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
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).

Definition norm_value t :=
  VExp (RClass C_Term) (RClass C_CoreError) true (enc_of_term t).
Definition norm_memory M (f : nat) t := (f,Cell 0 (norm_value t)) :: M.
Definition key_cell t f := after (enc_of_term t) (S f).
Definition prepared_memory M f w s t :=
  (key_cell t f,Cell 0 (enc_typed w s t)) :: norm_memory M f t.
Definition prepared_env a term ty n f key :=
  let env := frame_env a term ty n in
  ("key", LObj (RClass C_TypedTerm) (at_cell key))::
  ("normalized", LObj (normalized_type env) (at_cell f))::env.
Definition prepared_tail := Eval vm_compute in match checked_tail with
  | SSeq _ (SSeq _ body) => body | _ => SSkip end.
Definition prepared_exit n c := Leave (Leave (framed_exit n c)).
Definition prepared_command a term ty n f key :=
  run_statement subtract_kind None (prepared_env a term ty n f key) prepared_tail
    (fun _ => done CNext) (prepared_exit n).
Definition prepared_stack f key K := Automatic key :: Automatic f :: K.
Definition prepare_out E M a term ty n f w s t K :=
  let key := key_cell t f in
  match refusal E (enc_of_term t) (S f) with
  | Some err => Unwound err (Automatic f :: K) (State (norm_memory M f t) key)
  | None => Running (prepared_command a term ty n f key) (prepared_stack f key K)
      (State (prepared_memory M f w s t) (S key))
  end.

Lemma key_prepared : forall E M a term ty n f w s t K,
  fetch M ty = Some (type_value w s) -> root ty < f -> NativeKernelTrees.term_fits t ->
  passage E (copy_request (enc_of_term t) (S f))
    (Running (normalized_after a term ty n (RVal (norm_value t))) K (State M f))
    (prepare_out E M a term ty n f w s t K).
Proof.
  intros * Get Earlier Fit. expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  do 2 (eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
  eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  eapply pass_load;
    [cbn [born memory next]; rewrite NativeCxxLogic.fetch_there by lia; exact Get|reflexivity|reflexivity|expose_source].
  eapply pass_load with (v:=enc_of_term t);
    [unfold fetch; cbn [born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|].
  cbv beta. unfold copy at 1. rewrite (NativeKernelTrees.tree_copies _ Fit).
  unfold copy_request,prepare_out,prepared_memory,key_cell,after,refusal.
  destruct (owns_storage (enc_of_term t)).
  - apply pass_acquire. cbn [born memory next].
    destruct (serve E (S f) 0 (copy_needs (enc_of_term t))); [apply resting|].
    expose_source. apply pass_begin. apply resting.
  - expose_source. apply pass_begin. apply resting.
Qed.

Lemma recorded_release_value : forall mode (D : Type) (asking : nat -> nat -> list need -> list D)
  (writing : bool -> place -> value -> list D) E a M n N r f k K result,
  a < n -> NativeKernelLinear.level_at M a r ->
  assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N ->
  @following mode D asking writing E (writing false (NativeKernelLinearRanges.fuel_place a) (raised_fuel r))
    (ends (fun v => framed_exit n (CReturn v)) (division_stack n k K)
      (State (frame_heap a M n) f) result)
    (ends k K (State N f) result).
Proof.
  intros * Low Read Put. destruct result.
  - cbn [ends]. unfold division_stack. expose_source. step_control. step_control. unfold close_scope.
    rewrite <- (List.app_nil_r (writing false (NativeKernelLinearRanges.fuel_place a) (raised_fuel r))).
    refine (seen_passage_join asking writing E _ _ _ [] _
      (@recorded_release_fuel mode D asking writing E a M n N r f _ _ Low Read Put) _).
    step_control. unfold frame_at. cbn [born memory next]. apply (seen_pass_leave asking writing).
    expose_source. step_control. apply (seen_resting asking writing).
  - exact (@recorded_release_raised mode D asking writing E a M n N r f k K _ Low Read Put).
Qed.

Lemma release_value : forall E a M n N r f k K result,
  a < n -> NativeKernelLinear.level_at M a r ->
  assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N ->
  passage E [] (ends (fun v => framed_exit n (CReturn v)) (division_stack n k K)
      (State (frame_heap a M n) f) result)
    (ends k K (State N f) result).
Proof.
  exact (@recorded_release_value ClientOnly request (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])).
Qed.

Lemma recorded_release_prepared : forall mode (D : Type) (asking : nat -> nat -> list need -> list D)
  (writing : bool -> place -> value -> list D) E a M n N r f c w s t k K result,
  a < n -> NativeKernelLinear.level_at M a r ->
  assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N ->
  @following mode D asking writing E (writing false (NativeKernelLinearRanges.fuel_place a) (raised_fuel r))
    (ends (fun v => prepared_exit n (CReturn v))
      (prepared_stack f (key_cell t f) (division_stack n k K))
      (State (prepared_memory (frame_heap a M n) f w s t) c) result)
    (ends k K (State N c) result).
Proof.
  intros * Low Read Put.
  pose proof (@recorded_release_value mode D asking writing E a M n N r c k K result Low Read Put) as Release.
  unfold prepared_exit, prepared_stack, prepared_memory, norm_memory. destruct result; cbn [ends].
  - do 2 apply (seen_pass_leave asking writing). exact Release.
  - do 2 apply (seen_pass_drop asking writing). exact Release.
Qed.

Lemma release_prepared : forall E a M n N r f c w s t k K result,
  a < n -> NativeKernelLinear.level_at M a r ->
  assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N ->
  passage E [] (ends (fun v => prepared_exit n (CReturn v))
      (prepared_stack f (key_cell t f) (division_stack n k K))
      (State (prepared_memory (frame_heap a M n) f w s t) c) result)
    (ends k K (State N c) result).
Proof.
  exact (@recorded_release_prepared ClientOnly request (fun a j ns => [(a,j,ns)]) (fun _ _ _ => [])).
Qed.
