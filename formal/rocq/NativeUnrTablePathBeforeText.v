(* The margin of Builder::before lives across both nested calls. *)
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
From CppL Require NativeCxxFrames NativeUnrTablePathConvertScope.
From CppL Require Import NativeUnrTableSubtractReference.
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

Definition before_tail := Eval vm_compute in
  match kernel_function 456 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ rest)) => rest | _ => SSkip end
  | None => SSkip end.
Definition before_after a p q n r :=
  let env := linear_env (at_cell a) p q n in
  let init := IEq (ECall (EFunction 462) [EId "lhs" []; EId "rhs" []]) in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope (NativeUnrSource.declared env) RAny init in
  NativeUnrLibrary.into kernel_layout RAny r (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun slot => run_statement division_kind None (("difference",LObj ty slot)::env) before_tail (fun _ => done CNext))
      (fun c => then_ (done c) (done CNext)
         (fun u => NativeUnrSource.returned division_kind u (fun x => Leave (Return x))))).

Lemma before_open : forall E M n a p q lhs rhs x y arg kind m ret K,
  let N := factor_memory n m M in let F := result_stack n ret K in
  fetch M p = Some (enc_expression lhs x) -> fetch M q = Some (enc_expression rhs y) ->
  NativeCxxLogic.gives M arg (VInt kind m) -> fits_wide m ->
  direct_recording E [] (Running (Invoke 456 [RLoc (at_cell a);RLoc p;RLoc q;arg] ret) K (State M n))
    (Running (Invoke 462 [RLoc p; RLoc q] (before_after a p q n)) F (State N (S n))).
Proof.
  intros * Left Right Arg Wide.
  refine (seen_passage_join ask_event write_event E [] _ (Running (Begin (V_wide m) _) _ (State M n)) _ _ _ _).
  - destruct arg as [v|loc|loc]; cbn [NativeCxxLogic.gives] in Arg; [subst v | | contradiction].
    all: nested_call; expose_source; eapply (seen_pass_peek ask_event write_event); [exact Left|reflexivity|]; expose_source.
    all: eapply (seen_pass_peek ask_event write_event); [exact Right|reflexivity|]; expose_source.
    2: eapply (seen_pass_load ask_event write_event); [exact Arg|reflexivity|reflexivity|expose_source].
    all: rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind m) Wide));
      apply (seen_resting ask_event write_event).
  - apply (seen_pass_begin ask_event write_event). expose_source. apply (seen_resting ask_event write_event).
Qed.

Lemma before_start : forall E M n a p q lhs rhs x y arg kind m ret K,
  let N := factor_memory n m M in let F := result_stack n ret K in
  fetch M p = Some (enc_expression lhs x) -> fetch M q = Some (enc_expression rhs y) ->
  NativeCxxLogic.gives M arg (VInt kind m) -> fits_wide m ->
  passage E [] (Running (Invoke 456 [RLoc (at_cell a);RLoc p;RLoc q;arg] ret) K (State M n))
    (Running (Invoke 462 [RLoc p; RLoc q] (before_after a p q n)) F (State N (S n))).
Proof.
  intros * Left Right Arg Wide.
  exact (recording_cost _ _ _ _ (recorded_client _ _ _ _
    (before_open E M n a p q lhs rhs x y arg kind m ret K Left Right Arg Wide))).
Qed.

Definition before_end r :=
  NativeUnrSource.finish kernel_layout division_kind r
    (fun c => Leave (then_ (done c) (done CNext)
      (fun u => NativeUnrSource.returned division_kind u (fun x => Leave (Return x))))).
Definition before_last a d m :=
  Invoke 459 (argument_code a (difference_at d) (RVal (V_wide m))) before_end.

Lemma before_entries : forall E M n a p q m d rs z ret K g H cs,
  let N := factor_memory n m M in let L := held_sub d rs z N in
  a < n -> n < d -> fits_wide m -> lookup a M = Some (Cell g (around H cs)) ->
  direct_recording E [] (Running (before_after a p q n (successful rs z)) (result_stack n ret K) (State N d))
    (Running (before_last a d m) (linear_stack d n ret K) (State L (S (S d)))).
Proof.
  intros * Early Past Fit Get.
  assert (Stored : lookup a L = Some (Cell g (around H cs)))
    by (unfold L,held_sub,N,factor_memory; rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia;exact Get).
  expose_source. apply (seen_pass_begin ask_event write_event). expose_source.
  eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  apply (seen_pass_order ask_event write_event). intro digit. cbv beta.
  refine (seen_passage_join ask_event write_event E [] _ _ [] _
    (NativeUnrTablePathConvertScope.arguments_observed ask_event write_event E _ _
       _ [RLoc (difference_at d);RVal (V_wide m)] digit _ _ _ _) _).
  - constructor.
    + intro k. expose_source.
      do 2 (eapply (seen_pass_load ask_event write_event); [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
      eapply (seen_pass_part ask_event write_event); [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|apply (seen_resting ask_event write_event)].
    + constructor; [|constructor]. intro k. expose_source.
      eapply (seen_pass_load ask_event write_event).
      { cbn [born memory next tick]. rewrite NativeCxxLogic.fetch_there by (change (n <> d);lia).
        exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
      { reflexivity. } { reflexivity. }
      expose_source.
      rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind m) Fit)).
      apply (seen_resting ask_event write_event).
  - expose_source. eapply (seen_pass_peek ask_event write_event); [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Stored)|reflexivity|apply (seen_resting ask_event write_event)].
Qed.

Lemma before_reads : forall E M n a p q m d rs z ret K g H cs,
  let N := factor_memory n m M in let L := held_sub d rs z N in
  a < n -> n < d -> fits_wide m -> lookup a M = Some (Cell g (around H cs)) ->
  recording E [] (Running (before_after a p q n (successful rs z)) (result_stack n ret K) (State N d))
    (Running (before_last a d m) (linear_stack d n ret K) (State L (S (S d)))).
Proof. intros * Early Past Fit Get.
  exact (recorded_client _ _ _ _ (before_entries E M n a p q m d rs z ret K g H cs Early Past Fit Get)). Qed.

Lemma before_use : forall E M n a p q m d rs z ret K g H cs,
  let N := factor_memory n m M in let L := held_sub d rs z N in
  a < n -> n < d -> fits_wide m -> lookup a M = Some (Cell g (around H cs)) ->
  passage E [] (Running (before_after a p q n (successful rs z)) (result_stack n ret K) (State N d))
    (Running (before_last a d m) (linear_stack d n ret K) (State L (S (S d)))).
Proof.
  intros * Early Past Fit Get.
  exact (recording_cost _ _ _ _ (before_reads E M n a p q m d rs z ret K g H cs Early Past Fit Get)).
Qed.

Lemma before_error : forall E M n a p q m d msg ret K,
  msg <> "" ->
  passage E (diagnostic_cost (S d) msg) (Running (before_after a p q n (diagnostic_value msg))
      (result_stack n ret K) (State (factor_memory n m M) d))
    (ends ret K (State M (S (S d))) (constraint_failure E (S d) msg)).
Proof.
  intros * Nonempty. destruct msg as [|ch rest]; [contradiction|].
  expose_source. apply pass_begin. expose_source.
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  error_member "difference".
  eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  eapply pass_load with (v:=NativeKernelSubtractDiagnostic.malformed (String ch rest)).
  { unfold fetch; cbn [tick born memory next root extend at_cell].
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  { reflexivity. } { reflexivity. }
  expose_source. apply pass_acquire. cbn [born memory next].
  unfold constraint_failure.
  change (copy_needs (NativeKernelSubtractDiagnostic.malformed (String ch rest)))
    with [Text (String.length (String ch rest))].
  destruct (serve E (S d) 0 [Text (String.length (String ch rest))]).
  - apply pass_drop. apply linear_throw.
  - expose_source. apply pass_leave. expose_source. apply pass_leave.
    expose_source. step_control. apply resting.
Qed.

Lemma before_depart : forall E M n d m rs z ret K c result a g H cs rows k N,
  let L T := held_sub d rs z (factor_memory n m T) in
  a < n -> n < d -> constraint_recorded a (L M) g H cs rows k N result ->
  exists Q, constraint_recorded a M g H cs rows k Q result /\
    (match result with Normal _ => direct_recording E [] | Thrown _ => passage E [] end) (ends before_end (linear_stack d n ret K) (State N c) result)
      (ends ret K (State Q c) result).
Proof.
  intros * Early Past Effect. destruct result as [out|e].
  - destruct Effect as [(-> & Wide & Size & ->)|[-> ->]].
    + eexists. split; [left; exact (conj eq_refl (conj Wide (conj Size eq_refl)))|].
      unfold L,held_sub,factor_memory. rewrite !NativeCxxFrames.update_cons by lia.
      cbn [ends]. expose_source. apply (seen_pass_leave ask_event write_event). expose_source. apply (seen_pass_leave ask_event write_event).
      expose_source. step_control. apply (seen_resting ask_event write_event).
    + exists M. split; [right;now split|]. cbn [ends]. expose_source.
      apply (seen_pass_leave ask_event write_event). expose_source. apply (seen_pass_leave ask_event write_event). expose_source. step_control. apply (seen_resting ask_event write_event).
  - change (N = L M) in Effect. subst N.
    exists M. split; [reflexivity|]. apply linear_rethrow.
Qed.

Lemma before_leave : forall E M n d m rs z ret K c result a g H cs rows k N,
  let L T := held_sub d rs z (factor_memory n m T) in
  a < n -> n < d -> constraint_recorded a (L M) g H cs rows k N result ->
  exists Q, constraint_recorded a M g H cs rows k Q result /\
    passage E [] (ends before_end (linear_stack d n ret K) (State N c) result)
      (ends ret K (State Q c) result).
Proof.
  intros * Early Past Effect.
  destruct (before_depart E M n d m rs z ret K c result a g H cs rows k N Early Past Effect) as (Q & Shape & Leave).
  exists Q. split;[exact Shape|]. destruct result;[|exact Leave].
  exact (recording_cost _ _ _ _ (recorded_client _ _ _ _ Leave)).
Qed.
