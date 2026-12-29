(* A wrap's index is the current number of variables. Test it at full
   size before the cast. The failure path does not start a copy. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathPrepared NativeUnrTablePathGuard NativeUnrTablePathContinuation.
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathConvertReturn.
From CppL Require Typing.
From CppL Require Import NativeUnrTablePathConvertText.
From CppL Require Import NativeUnrTablePathConvertValue NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTablePathConverted NativeUnrTablePathRangeInsert NativeUnrTablePathRanges
  NativeUnrTableStaticTypes.
From CppL Require Semantics.
From CppL Require Import NativeUnrTablePathConvertTarget NativeUnrTablePathConvertLift.
From CppL Require Import NativeUnrTablePathConvertMachine NativeUnrTablePathWrapTerm
  NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableSubtractCopy
  NativeUnrTableSubtractText NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTablePathWrapText NativeUnrTablePathConvertEqual.
From CppL Require NativeKernelLinearTranslation NativeKernelLogic.
From CppL Require Import NativeUnrTablePathWrapCopy.
From CppL Require NativeUnrTableFactory.
From CppL Require Import NativeUnrTablePathWrapPush.
From CppL Require Import NativeUnrTablePathWrapStore.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).


Local Abbreviation anchored n K := (In (S n) (NativeUnrBufferStack.automatics K)).
Local Abbreviation settled := (Normal (RVal VUnit)).

Definition wrap_start a n p f d put lo hi cont :=
  run_statement division_kind None (wrap_env a n p f d put lo hi)
    (wrap_suffix put (wrap_push put)) (fun _ => done CNext) cont.
Definition wrap_local a n p f d put lo hi cont j :=
  push_source a n p f d put lo hi j (fun u => Leave (cont u)).
Definition too_large ix := (2^32 - 1 <? Z.of_nat ix)%Z.
Definition wrapped_store M (j : nat) ix := (j,Cell 0 (V_index ix)) :: M.

Local Ltac inspect_read :=
  refine (crossing _ _ (Action Access) _ _ _ _ _ _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|].
Local Ltac checked_read :=
  refine (crossing _ _ (Action Access) _ _ _ _ _ _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]
    |intros; cbn [step NativeUnrMachine.perform];
     rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl); reflexivity
    |apply resting].

Lemma index_case : forall E a n p f d put lo hi cont K M c xs,
  let ix := List.length xs in let j := S c in
  fetch M (variables_at a) = Some (variables xs) -> (Z.of_nat ix <= 2^32)%Z ->
  exists fail, (fail (malformed_reply full_message) = cont (CReturn
        (RVal (VExp RUnit (RClass C_CoreError) false (NativeKernelSubtractDiagnostic.malformed full_message))))) /\
    passage E [] (Running (wrap_start a n p f d put lo hi cont) K (State M c))
      (if too_large ix then Running (report_full fail) K (State M j)
       else Running (wrap_local a n p f d put lo hi cont j) (Automatic j :: K)
              (State (wrapped_store M j ix) (S j))).
Proof.
  intros * Get Short. destruct (variable_system _ _ _ Get) as (cl & fields & Read).
  unfold wrap_start, run_statement.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  assert (Mark : NativeUnrMarks.table_here marks division_scope
    (EMember (EId "system_" []) "variables") = false) by (rewrite Marks; vm_compute; reflexivity).
  assert (Safe : NativeCxxInteger.in_kind (KU (Z.max 64 32)) (Z.of_nat ix) = true)
    by (apply andb_true_iff; split; [apply Z.leb_le|apply Z.ltb_lt; change (Z.of_nat ix < 2 ^ 64)%Z]; lia).
  destruct put; eexists; split.
  2,4: expose_source; apply pass_order; intro digit; cbv beta;
    lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
      let head := eval hnf in us in
      let list := lazymatch head with ?x :: ?t1 =>
        let tail := eval hnf in t1 in lazymatch tail with ?y :: _ => constr:([x;y]) end end in
      change us with list;
      refine (passage_join E [] _ _ [] _
        (arguments_in_order E _ state list [RVal (VInt (KU 64) (Z.of_nat ix));
          RVal (VInt (KU 32) (2^32-1))] digit _ A fn k) _)
    end.
  2,4: constructor; [|constructor;[|constructor]]; intro k; expose_source; inspect_read; expose_source.
  3,5: checked_read.
  2,3: eapply pass_peek; [exact Read|reflexivity|]; expose_source; rewrite Mark; expose_source;
       eapply pass_inside_load; [exact Get|reflexivity|intros;discriminate|]; expose_source; checked_read.
  2,3: expose_source; rewrite (NativeCxxInteger.convert_in_kind (KU (Z.max 64 32)) (2^32 - 1)
    ltac:(vm_compute; reflexivity)),(NativeCxxInteger.convert_in_kind _ _ Safe);
    unfold too_large; destruct (Z.ltb_spec (2^32-1) (Z.of_nat ix)); [subst marks; apply resting|].
  2,3: expose_source; eapply pass_peek; [exact Read|reflexivity|]; expose_source; rewrite Mark; expose_source;
    eapply pass_inside_load; [exact Get|reflexivity|intros; discriminate|]; expose_source;
    fold ix; rewrite (NativeCxxInteger.convert_in_kind (KU 32) (Z.of_nat ix)
      ltac:(apply andb_true_iff; split; [apply Z.leb_le;lia|apply Z.ltb_lt;lia]));
    subst marks; apply pass_begin; apply resting.
  all: reflexivity.
Qed.

Definition indexed_wrap i entry first plan sigma own K M a n p f d put lo hi cont c w s x expr
    ds limits G r St var rs z (done : closing) :=
  let j := S c in let ix := List.length (Linear.svars St) in
  if too_large ix then
    exists history held fail,
      fail (malformed_reply full_message) = cont (CReturn (RVal (VExp RUnit (RClass C_CoreError)
        false (NativeKernelSubtractDiagnostic.malformed full_message)))) /\
      gate_end i entry first own done plan history sigma held fail K M
        (diagnostic_clock (actual i) j full_message) (diagnostic_result (actual i) j full_message)
  else
    wrap_trace i entry first plan sigma own (Automatic j :: K) (wrapped_store M j ix)
      a n p f d put lo hi j (fun u => Leave (cont u)) (S j) w s x expr ds limits G r St var rs z done.

Theorem run_index : forall i entry first plan head sigma own h K M a n p f d put lo hi cont c
    w s x expr ds limits G r St var rs z l u done stamp,
  let cmd := wrap_start a n p f d put lo hi cont in
  let node := at_host i sigma own h cmd K in let site := (sigma,Running cmd K (State M c)) in
  let index := List.length (Linear.svars St) in
  following first head node -> through_call i entry (table_reply i plan) head site ->
  client_at i node site -> resumes i entry stamp done -> anchored stamp K ->
  a < d -> root p <> a -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell (S d)) = Some (enc_expression [(var,1%Z)] 0) -> fits_index var ->
  lookup d M = Some (Cell 0 (operand_box true (enc_expression rs z))) ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) ->
  expr_same rs z expr -> rows_fit rs -> fits_wide z -> Linear.bounded index expr ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.machine_width w -> NativeKernelTrees.term_fits x ->
  wrap_read put M lo hi l u -> fits_wide l -> fits_wide u ->
  indexed_wrap i entry first plan sigma own K M a n p f d put lo hi cont c w s x expr
    ds limits G r St var rs z done.
Proof.
  intros * Prior Run At Finish Slot Low Apart Builder Read Fit CellAt Prim
    Same Rows Constant Bound OK Width Term Hint LowFit HighFit.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & Parts & Keep).
  set (xs := NativeKernelLinearValues.enc_vars (Linear.svars St) hints).
  assert (Vars : fetch M (variables_at a) = Some (variables xs)).
  { unfold fetch. change (root (variables_at a)) with a. rewrite Look. reflexivity. }
  assert (Size : List.length xs = index) by exact (NativeKernelLinearValues.enc_vars_length _ _ (proj1 Parts)).
  assert (Small : (Z.of_nat (List.length xs) <= 2^32)%Z)
    by (rewrite Size; exact (proj1 (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Builder))).
  destruct (index_case (actual i) a n p f d put lo hi cont K M c xs Vars Small) as (fail & Bad & Prep).
  rewrite Size in Prep. unfold indexed_wrap. fold index.
  destruct (too_large index) eqn:Full.
  - pose proof (passage_join _ _ _ _ _ _ Prep
      (report_passage (actual i) full_message M (S c) K fail)) as Pass.
    destruct (client_progress i entry head plan sigma own h cmd K M c fail K
      (State M (diagnostic_clock (actual i) (S c) full_message))
      (diagnostic_result (actual i) (S c) full_message) _ Run At Pass)
      as (es & path & saved & Cost & Paid & Walk & Through & Ready).
    exists (head ++ es), saved, fail. split; [exact Bad|].
    split; [exact (extend_part _ _ _ _ _ _ Prior (physical_client _ _ _ Walk) (eq_trans Paid (eq_sym Cost)))|].
    split; [exact Through|]. split; [exact Ready|].
    apply (Finish _ _ _ Through). destruct (diagnostic_result (actual i) (S c) full_message); exact Slot.
  - set (j := S c). set (L := wrapped_store M j index).
    set (next := wrap_local a n p f d put lo hi cont j).
    destruct (client_progress i entry head plan sigma own h cmd K M c (fun _ => next) (Automatic j :: K)
      (State L (S j)) settled [] Run At Prep)
      as (es & path & saved & Cost & Paid & Walk & Through & Ready).
    pose proof (extend_part _ _ _ _ _ _ Prior (physical_client _ _ _ Walk) (eq_trans Paid (eq_sym Cost))) as First.
    pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
    pose proof (Below d _ CellAt) as Old.
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Prim Below) as Before.
    assert (Later : a < j) by (unfold j; lia).
    refine (push_wrap i entry first plan (head ++ es) sigma own saved (Automatic j::K) L a n p f d put lo hi
      j (fun u => Leave (cont u)) (S j) w s x expr ds limits G r St var rs z l u done stamp
      First Through Ready Finish (or_intror Slot) Low Later Apart (builder_above _ _ _ _ _ _ _ _ _ Builder Later)
      _ Fit _ _ _ _ Same Rows Constant Bound OK Width Term _ LowFit HighFit).
    + unfold L,wrapped_store,j. rewrite NativeCxxLogic.fetch_there by (change (S d <> S c);lia). exact Read.
    + exact (NativeCxxLogic.fetch_here _ _ _ [] _).
    + unfold too_large in Full. apply Z.ltb_ge in Full. unfold fits_index. lia.
    + unfold L,wrapped_store. cbn [lookup]. rewrite (proj2 (Nat.eqb_neq d j) ltac:(unfold j;lia)). exact CellAt.
    + unfold L,wrapped_store. rewrite NativeCxxLogic.fetch_there by (unfold j;lia). exact Prim.
    + unfold wrap_read in *. destruct put; [|exact Hint]. destruct Hint as [A B].
      pose proof (NativeCxxLogic.fetch_root _ _ _ _ A Below) as X.
      pose proof (NativeCxxLogic.fetch_root _ _ _ _ B Below) as Y.
      unfold L,wrapped_store. rewrite !NativeCxxLogic.fetch_there by (unfold j;lia). now split.
Qed.
