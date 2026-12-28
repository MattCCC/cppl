(* Transfer the local root owner on a successful return. Otherwise
   destroy the table before the pending exception or diagnostic
   crosses the caller boundary. *)
From Stdlib Require Import List Arith Bool Lia ZArith Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSyntax NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState
  NativeKernelInterface NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableStored NativeUnrTableSearch NativeUnrTableLogic NativeUnrTableTree NativeUnrTableCompared
  NativeUnrTableLibrary NativeUnrSpecialSource NativeUnrSpecialCode.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeUnrTableSites NativeUnrTableEnds
  NativeUnrTableHeights NativeUnrTableSource NativeUnrSpecialValues
  NativeKernelOrderedTableRotate NativeKernelOrderedTableCopy NativeKernelOrderedTableRemovePure.
Import ListNotations.
Local Open Scope nat_scope.

Local Abbreviation actual_table := NativeUnrTableSites.natural_table.
Local Abbreviation run := NativeUnrTableSource.kernel_table.
Local Abbreviation old := NativeUnrTableEnds.with_storage.
Local Abbreviation drop := NativeCxxHeapLogic.drop.
Local Abbreviation owner_location out :=
  (Slot (NativeCxxValue.member (at_cell out) s_root)).

From CppL Require Import NativeUnrTableRegistrationOwnership.
Import ListNotations.
Local Open Scope list_scope.

Definition shed_header q h := old (drop q (memory (blocks h))) h.

Definition transferred E h q t rs k :=
  let v := delivered_at k (owner_of t) in let saved := shed_header q h in
  let cells_used := NativeKernelOrderedTableCopy.preorder t in
  (exists events, truns E kernel_special (returning_expression k q h) events []
      (TRunning (TReturn (HVal v)) [] saved)) /\
  NoDup cells_used /\
  NativeUnrSpecialValues.lies eq (memory (blocks saved))
    (VExp (RClass C_Expression) (RClass C_CoreError) true (enc_expression rs k)) v cells_used /\
  holds_terms (memory (blocks saved)) t rs /\
  forall continuation,
    let reclaimed := old (NativeKernelOrderedTable.dropped t (memory (blocks saved))) saved in
    exists tail, truns E kernel_special (cleaning v saved continuation) tail []
        (lands TReturn [] reclaimed continuation).

Lemma transfer_result : forall E h q t keys rs k,
  actual_table T_terms h q 0 t keys -> holds_terms (memory (blocks h)) t rs ->
  transferred E h q t rs k.
Proof.
  intros * (_ & _ & (Header & _ & Unique & _) & _) Held.
  destruct (proj1 (NoDup_cons_iff _ _) Unique) as [Outside Distinct].
  assert (Kept : holds_terms (memory (blocks (shed_header q h))) t rs).
  { eapply holds_frame; [|exact Held]. intros a At.
    apply NativeCxxHeapLogic.lookup_drop_other. intros ->. now apply Outside. }
  split.
  - pose proof (move_header_at E h q t k Header) as Move.
    rewrite (NativeCxxHeapLogic.update_put _ _ _ _ _ Header),NativeCxxHeapLogic.drop_put_same in Move.
    exact Move.
  - split.
    + eapply Permutation_NoDup; [exact (Permutation_sym (NativeKernelOrderedTableCopy.preorder_cells _))|exact Distinct].
    + split; [exact (expression_delivery _ _ _ k Kept)|]. split; [exact Kept|].
      intros result. exact (finish_expression E _ _ _ k result Kept Distinct).
Qed.

Definition clearing q h (result : ending hrv) :=
  let release k := TLoad (Slot (at_cell q)) (fun v => TDelete v (TDrop q k)) in
  match result with
  | Normal r => TRunning (release (TReturn r)) [] h
  | Thrown e => TRunning (release TResume) [TPending e] h
  end.

Definition released E h q t result :=
  let final := old (drop q (NativeKernelOrderedTable.dropped t (memory (blocks h)))) h in
  exists events, truns E kernel_special (clearing q h result) events [] (lands TReturn [] final result).

Lemma release_result : forall E h q t keys rs result,
  actual_table T_terms h q 0 t keys -> holds_terms (memory (blocks h)) t rs ->
  released E h q t result.
Proof.
  intros * (_ & _ & (Header & Nodes & Unique & _) & _) (_ & _ & _ & Rows & _).
  destruct (proj1 (NoDup_cons_iff _ _) Unique) as [Outside Distinct].
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Header) as Read.
  assert (Proper : NativeCxxLogic.proper (table_object t) = true) by (destruct t; reflexivity).
  set (N := NativeKernelOrderedTable.dropped t (memory (blocks h))).
  set (final := old (drop q N) h).
  assert (Drop : NativeUnrTableMachine.dropped q (old N h) = Some final).
  { assert (Last : lookup q N = Some (Cell 0 (table_object t))).
    { unfold N. rewrite lookup_dropped_other by exact Outside. exact Header. }
    unfold NativeUnrTableMachine.dropped,final. cbn [NativeUnrTableEnds.with_storage blocks memory].
    rewrite (NativeCxxHeapLogic.remove_cell_drop _ _ _ Last). reflexivity. }
  pose proof (NativeUnrTableEnds.table_end E t h Nodes Distinct (terms_inert E _ _ Rows)) as Delete.
  set (Q := fun ns y => ns = @nil note /\ y = lands TReturn [] final result).
  assert (Go : reach E run (clearing q h result) Q).
  { unfold Q. destruct result as [v|e].
    all: cbn [clearing]; eapply reach_load; [exact Read|exact Proper|].
    - eapply (reach_twp _ _ _ _ _ _ (fun _ => TDrop q (TReturn v)) _ _ Delete).
      intros ns full r (-> & -> & ->). eapply reach_drop; [exact Drop|apply reach_here; split; reflexivity].
    - eapply (reach_twp _ _ _ _ _ _ (fun _ => TDrop q TResume) _ _ Delete).
      intros ns full r (-> & -> & ->). eapply reach_drop; [exact Drop|].
      apply reach_resume. apply reach_here. split; reflexivity. }
  destruct Go as (events & ns & y & Steps & Defined & -> & ->).
  exists events. apply table_run; [exact Steps|exact Defined|destruct result; exact I].
Qed.
