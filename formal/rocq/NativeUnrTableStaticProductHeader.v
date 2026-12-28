From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments.
From CppL Require Import NativeUnrTableStaticTypes NativeUnrTableStaticSites.
From CppL Require Linear Semantics.
From CppL Require Import NativeUnrTableStaticEntry NativeUnrTableStaticBounds.
From CppL Require NativeKernelLinearWrap.
From CppL Require NativeKernelLinearStatic NativeKernelLinearConstraints.
From CppL Require LinearCanonical.
From CppL Require Import NativeUnrTablePathRanges NativeUnrTableStaticMath.
Local Abbreviation actual i := (allocator (environment i)).
From CppL Require Import NativeUnrTableBuildWrapRange NativeUnrTableStaticRow.
Local Abbreviation iter q idx := (RVal (VIter q idx)).
Local Abbreviation turns := (NativeUnrSource.turns_over 123 125).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableStaticInvocation.
From CppL Require Import NativeUnrTableStaticProductRanges NativeUnrTableCache NativeUnrTablePathFind
  NativeUnrTableBuildWrapTools NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow
  NativeUnrTableValueLookup NativeUnrTableRegistrationInput NativeUnrTableCompared.
From CppL Require NativeKernelOrderedTableCopy NativeKernelLinearMembers NativeKernelLinearLevels.
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.
Local Opaque static_math static_found static_body narrowed_start bounds_command.

Lemma selected_constant : forall M a ds limits G r St g ix name ys x,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (NativeUnrSource.row_at (stamped g (values_field a)) ix) = Some (VPair name (enc_expression ys x)) ->
  fits_wide x.
Proof.
  intros * Builder Read.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g0 & pc & pl & lv & hints & vt & xt & dt & rt & Look &
        (_ & _ & _ & _ & _ & _ & (_ & Fit & _) & _) & _).
  unfold fetch in Read. change (root (NativeUnrSource.row_at (stamped g (values_field a)) ix)) with a in Read.
  rewrite Look in Read.
  change ((if Nat.eqb g g0 then
      match option_map (fun row => VPair (fst row) (snd row)) (nth_error (map value_row xt) ix) with
      | Some row => Some row | None => None end else None) = Some (VPair name (enc_expression ys x))) in Read.
  destruct (Nat.eqb g g0); [|discriminate]. rewrite nth_error_map in Read.
  destruct (nth_error xt ix) as [[[[w s] t] [terms z]]|] eqn:Here; [|discriminate].
  pose proof (NativeKernelObjects.every_nth _ _ _ _ _ Fit Here) as Ready.
  cbn [option_map value_row fst snd] in Read.
  unfold enc_expression in Read. injection Read. intros. subst. exact (proj2 (proj2 (proj2 Ready))).
Qed.

Lemma copied_operand : forall E M a ds limits G r St g B m op j t d res n v,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  decision E M a g B m op j t d res n (Normal (CReturn v)) ->
  exists rs x full cq fresh ix node,
    res = Normal (ix,true) /\ nth_error (cells t) ix = Some node /\
    (exists te, copied_to E (cache_store M d a g ix B m op j) (mapped node) te rs x (ready_header full cq)) /\
    v = successful rs x /\ natural_table T_terms full cq 0 fresh (map fst rs) /\
    rows fresh = enc_terms rs /\ rows_fit rs /\ fits_wide x.
Proof.
  intros * Builder Result. destruct res as [[ix [|]]|e].
  2-3: cbn [decision] in Result; destruct Result as (_ & H); discriminate.
  destruct Result as (node & name & te & rs & x & final & At & Read & Get & Held & Copy & _ & End).
  pose proof (selected_constant _ _ _ _ _ _ _ g ix name rs x Builder Get) as Wide.
  pose proof Copy as Route. destruct Copy as (fs & ns & Path & Defined & Paid & Copied).
  change (next (client (cache_store M d a g ix B m op j))) with (S (S d)) in Copied.
  unfold cache_result in End. destruct (copy_refusal E (S (S d)) rs x); [discriminate|].
  destruct Copied as (full & cq & fresh & Last & Clock & Same & Table & Rows).
  exists rs,x,full,cq,fresh,ix,node. split; [reflexivity|]. split; [exact At|].
  split; [exists te; now rewrite <- Last|]. split; [now injection End|].
  split; [exact Table|]. split; [exact Rows|]. split; [|exact Wide].
  exact (proj1 (proj2 (proj2 (proj2 (proj2 Held))))).
Qed.

(* On a cache return the operand owns the copied header from the actual
   expression constructor.  The unchanged cache still owns the original. *)
Lemma operand_header : forall i M N n a ds limits G r St f w s v
    g B m op j t d res c result,
  let L := prepared_memory (memory (frame_at a N n true)) f w s v in
  a < n -> S (S n) <= f ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N ->
  decision (actual i) L a g B m op j t d res c (Normal (CReturn result)) ->
  exists rs x full cq fresh,
    result = successful rs x /\ natural_table T_terms full cq 0 fresh (map fst rs) /\
    rows fresh = enc_terms rs /\ rows_fit rs /\ fits_wide x.
Proof.
  intros * Below Later Builder Take Success.
  assert (Current : NativeKernelLinear.builder_at L a ds limits G r St).
  { unfold L,prepared_memory,norm_memory.
    apply builder_above; [|unfold key_cell,after; destruct (owns_storage (enc_of_term v)); lia].
    apply builder_above; [|lia].
    exact (builder_scope M a ds limits G (S r) St n N Builder ltac:(lia) Take). }
  destruct (copied_operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Current Success)
    as (rs & x & full & cq & fresh & ix & node & _ & _ & _ & Result).
  exists rs,x,full,cq,fresh. exact Result.
Qed.
