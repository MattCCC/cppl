(* The original left expression stays live when subtraction
   modifies its copy. For distinct operands, its node interval is
   part of the computed reservation at every traversal step. *)
From Stdlib Require Import String List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside NativeKernelSubscriptSubtract
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemoveSuccessor
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelLinear NativeKernelSubscriptAllocation
  NativeKernelSubscriptOperands NativeKernelOrderedTableEnd NativeKernelSubtractEntry NativeKernelSubtractSchedule NativeKernelSubtractTraversal NativeKernelSubtractLoop
  NativeKernelInterface NativeKernelSubtractExits NativeKernelSubtractDiagnostic NativeKernelSubtractReporting NativeKernelSubtractAgreement
  NativeKernelOrderedTableCopy NativeKernelSubtractCopy.
From CppL Require Import NativeKernelSubtractResources NativeKernelSubtractOutcome.
From CppL Require Import NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelArgumentPlacement NativeKernelExpressionImage
  NativeKernelNestedDonor NativeKernelNestedCheck NativeKernelBorrowedWindow NativeKernelExpressionIntervals.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Lemma window_contained : forall bs pos count, contained bs (window bs pos count).
Proof.
  intros bs pos count. exists (firstn pos bs), (skipn count (skipn pos bs)).
  unfold window. now rewrite !firstn_skipn.
Qed.

Lemma earlier_window : forall bs left count right n,
  left + count <= right ->
  contained (remainder_blocks bs right n) (window bs left count).
Proof.
  intros * Before. unfold remainder_blocks.
  pose proof (slice_nested _ bs 0 right left count Before) as View. cbn [skipn Nat.add] in View.
  unfold window. rewrite <- View.
  destruct (window_contained (firstn right bs) left count) as (xs & ys & Eq).
  exists xs,(ys ++ skipn n (skipn right bs)).
  unfold window in Eq. rewrite (app_assoc xs _ ys) in Eq.
  rewrite !app_assoc. now rewrite <- Eq.
Qed.

Lemma later_window : forall bs left count right n,
  right + n <= left ->
  contained (remainder_blocks bs right n) (window bs left count).
Proof.
  intros * After. unfold remainder_blocks.
  destruct (window_contained (skipn n (skipn right bs)) (left - (right+n)) count)
    as (xs & ys & Eq).
  exists (firstn right bs ++ xs),ys. rewrite <- app_assoc.
  f_equal. unfold window in Eq |- *.
  replace left with (left - (right+n) + (n + right)) by lia.
  rewrite <- (skipn_skipn (left - (right+n)) (n + right) bs).
  rewrite <- (skipn_skipn n right bs). exact Eq.
Qed.

Theorem reserved_left : forall under V p q R x l D y r im,
  read_nested under V p = Some ((R,x),l) -> read_nested under V q = Some ((D,y),r) ->
  same_expression p q = false ->
  contained (surrounding im r D) (nested_nodes im l R).
Proof.
  intros * L H Ne. destruct (row_intervals _ _ _ _ _ _ _ _ _ _ L H Ne).
  - now apply earlier_window.
  - now apply later_window.
Qed.

Lemma subrange_safe : forall E addr parent child, contained parent child ->
  Forall (fun block => separate (node_at E addr) block = true) parent ->
  Forall (fun block => separate (node_at E addr) block = true) child.
Proof.
  intros E addr parent child (prefix & tail & ->) All.
  rewrite !Forall_app in All. tauto.
Qed.

Theorem interior_grant : forall E under V p q R x l D y r im steps a c b d h u s w i step j,
  read_nested under V p = Some ((R,x),l) -> read_nested under V q = Some ((D,y),r) ->
  same_expression p q = false ->
  managed E (automatic E (surrounding im r D)) a c b d h u 0 s w steps ->
  nth_error steps i = Some step -> serves_node (allocator step) j = None ->
  exists f g t z src dst,
    term_pair E f a c b d g h t u src dst /\ nth_error (cells u) i = Some z /\
    let address := automatic E (surrounding im r D) (active_nodes f t u) in
    allocator step = terms_policy E address f t u /\
    fits_node E (RInt (KU 32)) (RInt (KI 128)) f (cells t ++ cells u)
      (node_at E (address j)) /\
    (aligned (node_request E) | address j)%Z /\
    Forall (fun old => separate (node_at E (address j)) old = true) (nested_nodes im l R).
Proof.
  intros * L H Ne Plan Found Grant.
  destruct (charged_steps _ _ _ _ _ _ _ _ _ _ _ Plan _ _ Found)
    as (f & g & t & z & src & dst & Pair & Cursor & Policy & All).
  destruct (proj2 (All j) Grant) as (Fits & Aligned & Kept).
  exists f,g,t,z,src,dst. split; [exact Pair|]. split; [exact Cursor|]. split; [exact Policy|].
  split; [exact Fits|]. split; [exact Aligned|].
  eapply subrange_safe; [exact (reserved_left _ _ _ _ _ _ _ _ _ _ im L H Ne)|exact Kept].
Qed.
