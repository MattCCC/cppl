(* The first comparison of equal is scoped to the if statement.
   The reverse comparison sees the first append and the original operands. *)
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
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleTurn.
From CppL Require Import NativeUnrTableScaleText NativeUnrTableSubtractCopy NativeUnrTableSubtractInvocation.
From CppL Require NativeUnrTableRegistrationRange.
From CppL Require Import NativeUnrTableFinishText.
From CppL Require Import NativeUnrTableBuildText NativeUnrTableBuildOwner NativeUnrTableFinishInvocation
  NativeUnrTableRegistrationOwnership NativeUnrTableSubtractRelease.
From CppL Require NativeKernelOrderedTableRemovePure NativeUnrTableRegistrationReads.
From CppL Require Import NativeUnrTableRegistrationInput NativeUnrTableRegistrationBound NativeUnrTableBuildConstrain
  NativeUnrTableBuildPrefixExit NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathConvertScope.
Import BodySteps.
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
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Definition comparison a p q := Invoke 456 [RLoc (at_cell a);RLoc p;RLoc q;RVal (VInt (KI 32) 0)].
Definition equality a p q := Invoke 457 [RLoc (at_cell a);RLoc p;RLoc q].
Definition equal_body := Eval vm_compute in
  match kernel_function 457 with
  | Some f => match fn_body f with Some (SBlock body) => body | _ => SSkip end
  | None => SSkip end.
Definition equal_exit c := then_ (done c) (done CNext) (fun u => NativeUnrSource.returned division_kind u Return).
Definition first_reply a p q r :=
  let env := [("rhs",LRef (RClass C_Expression) q);("lhs",LRef (RClass C_Expression) p);
              ("this",LRef RAny (at_cell a))] in
  match equal_body with
  | SSeq (SIf _ (SDecl _ x init) cond yes no) rest =>
    let t := declared_type kernel_names kernel_global kernel_tables division_scope (NativeUnrSource.declared env)
      RAny init in
    NativeUnrLibrary.into kernel_layout RAny r (fun v =>
      then_ (NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
          (fun loc => NativeUnrSource.test kernel_names kernel_global kernel_layout kernel_tables
             kernel_marks division_scope ((x,LObj t loc)::env) cond (fun links test =>
              if test then run_statement division_kind None links yes (fun _ => done CNext)
                      else run_statement division_kind None links no (fun _ => done CNext))))
        (run_statement division_kind None env rest (fun _ => done CNext)) equal_exit)
  | _ => Return (RVal VUnit)
  end.
Definition second_reply r := NativeUnrSource.finish kernel_layout division_kind r equal_exit.

Lemma equality_enter_trace : forall E M n a p q lhs rhs x y ret K g H cs,
  lookup a M = Some (Cell g (around H cs)) ->
  fetch M p = Some (enc_expression lhs x) -> fetch M q = Some (enc_expression rhs y) ->
  direct_recording E [] (Running (equality a p q ret) K (State M n))
    (Running (comparison a p q (first_reply a p q)) (Caller ret::K) (State M n)).
Proof.
  intros * Get Left Right. unfold equality. nested_call. expose_source.
  eapply (seen_pass_peek ask_event write_event); [exact Left|reflexivity|expose_source].
  eapply (seen_pass_peek ask_event write_event); [exact Right|reflexivity|expose_source].
  eapply (seen_pass_peek ask_event write_event); [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|reflexivity|apply (seen_resting ask_event write_event)].
Qed.

Lemma equality_enter : forall E M n a p q lhs rhs x y ret K g H cs,
  lookup a M = Some (Cell g (around H cs)) ->
  fetch M p = Some (enc_expression lhs x) -> fetch M q = Some (enc_expression rhs y) ->
  passage E [] (Running (equality a p q ret) K (State M n))
    (Running (comparison a p q (first_reply a p q)) (Caller ret::K) (State M n)).
Proof.
  intros * Get Left Right.
  exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ (equality_enter_trace E M n a p q lhs rhs x y ret K g H cs Get Left Right))).
Qed.

Lemma reverse_open : forall E M n a p q ret K g H cs,
  lookup a M = Some (Cell g (around H cs)) ->
  direct_recording E [] (Running (first_reply a p q (accepted VUnit)) (Caller ret::K) (State M n))
    (Running (comparison a q p second_reply) (Caller ret::K) (State M (S n))).
Proof.
  intros * Get. expose_source. apply (seen_pass_begin ask_event write_event). expose_source.
  eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply (seen_pass_leave ask_event write_event). expose_source.
  eapply (seen_pass_peek ask_event write_event); [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get)|reflexivity|apply (seen_resting ask_event write_event)].
Qed.

Lemma equality_reverse : forall E M n a p q ret K g H cs,
  lookup a M = Some (Cell g (around H cs)) ->
  passage E [] (Running (first_reply a p q (accepted VUnit)) (Caller ret::K) (State M n))
    (Running (comparison a q p second_reply) (Caller ret::K) (State M (S n))).
Proof.
  intros * Get. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _
    (reverse_open E M n a p q ret K g H cs Get))).
Qed.

Lemma equality_declined : forall E M n a p q ret K err,
  passage E [] (Running (first_reply a p q (rejected err)) (Caller ret::K) (State M n))
    (Running (ret (rejected err)) K (State M (S n))).
Proof.
  intros. expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  assert (Mark : NativeUnrMarks.given_here kernel_marks division_scope "first" = false)
    by (vm_compute; reflexivity).
  rewrite Mark. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply pass_leave. expose_source. step_control. apply resting.
Qed.

Lemma equality_throw : forall E M n (k : rv -> command) ret K e,
  passage E [] (ends k (Caller ret::K) (State M n) (Thrown e))
    (ends ret K (State M n) (Thrown e)).
Proof.
  intros. refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros;reflexivity].
Qed.

Lemma equality_exit_trace : forall E M n ret K yes v,
  let r := RVal (VExp RUnit (RClass C_CoreError) yes v) in
  direct_recording E [] (Running (second_reply r) (Caller ret::K) (State M n))
    (Running (ret r) K (State M n)).
Proof. intros. destruct yes; expose_source; step_control; apply (seen_resting ask_event write_event). Qed.

Lemma equality_exit : forall E M n ret K yes v,
  let r := RVal (VExp RUnit (RClass C_CoreError) yes v) in
  passage E [] (Running (second_reply r) (Caller ret::K) (State M n))
    (Running (ret r) K (State M n)).
Proof.
  intros. exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ (equality_exit_trace E M n ret K yes v))).
Qed.
