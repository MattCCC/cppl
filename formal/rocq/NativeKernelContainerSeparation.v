From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms NativeKernelOrderedTableKeys NativeKernelOrderedTableOutside
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

(* A source cell cannot represent both a table object or node
   and a buffer header or its backing array. Recover this directly
   from the two heap representations at the time of the operation. *)
Lemma table_cell_shape : forall dom lt M a t,
  table_holds dom lt M a t ->
  forall z, In z (a :: cells t) ->
  exists g tag fs, lookup z M = Some (Cell g (VObj tag fs)) /\ length fs <> 4.
Proof.
  intros dom lt M a t T z [<-|InTree].
  - destruct (table_object _ _ _ _ _ T) as [g H].
    do 3 eexists. split; [exact H|discriminate].
  - apply In_nth_error in InTree as [i At].
    destruct (node_row _ _ _ _ _ (table_nodes _ _ _ _ _ T) At) as
      (g & row & _ & _ & k & v & l & r & p & h & L & _).
    unfold node in L. do 3 eexists. split; [exact L|discriminate].
Qed.

Lemma separate_kinds : forall dom lt M a t ty width b data xs cap,
  table_holds dom lt M a t -> holds ty width M b data xs cap ->
  forall z, In z (a :: cells t) -> z <> b /\ data <> Some z.
Proof.
  intros dom lt M a t ty width b data xs cap T B z InTable.
  destruct (table_cell_shape _ _ _ _ _ T z InTable) as (g & tag & fs & L & Size).
  split.
  - intros ->. destruct (holds_object _ _ _ _ _ _ _ B) as [j X].
    rewrite X in L. unfold frame in L. injection L. intros. subst. contradiction.
  - intros ->. destruct (holds_storage _ _ _ _ _ _ _ B) as [_ [j X]].
    rewrite X in L. discriminate.
Qed.

Lemma separate_models : forall E tk tv f dom lt a c o g t s u ty b d xs cap,
  table_rep E tk tv f dom lt a c o g t s u ->
  buffer_rep E ty b d s u xs cap -> c <> d.
Proof.
  intros E tk tv f dom lt a c o g t s u ty b d xs cap T [_ [_ [j X]]] ->.
  rewrite (checker_table _ _ _ _ _ _ _ _ _ _ _ _ _ T) in X. discriminate.
Qed.

Lemma table_after_edit : forall E tk tv f dom lt a c o g t M n V m ty b d xs cap N p W l,
  table_rep E tk tv f dom lt a c o g t (State M n) (State V m) ->
  buffer_rep E ty b d (State M n) (State V m) xs cap ->
  confined M n b N -> (forall z, z <> d -> lookup z W = lookup z V) -> below p N ->
  table_rep E tk tv f dom lt a c o g t (State N p) (State W l).
Proof.
  intros E tk tv f dom lt a c o g t M n V m ty b d xs cap N p W l T B
    (old & new & Old & _ & _ & Keep) Same Bound.
  pose proof (separate_models _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T B) as Ne.
  destruct B as [_ [[data H] _]]. cbn [memory] in H.
  pose proof (points_unique _ _ _ _ (owner _ _ _ _ _ _ _ H) Old) as Eq. subst old.
  destruct T as [Tree _ Placed Check]. cbn [memory] in Tree, Check.
  constructor; [|exact Bound|exact Placed|].
  - eapply table_frame; [exact Tree|]. intros z InTable.
    destruct (separate_kinds _ _ _ _ _ _ _ _ _ _ _ Tree H z InTable) as [D A].
    destruct (table_cell_shape _ _ _ _ _ Tree z InTable) as (j & tag & fs & Read & _).
    cbn [memory]. rewrite Read. exact (Keep z _ Read D A).
  - cbn [memory]. now rewrite Same.
Qed.

Lemma buffers_after_erase : forall E M n V m bs dom lt a t tk tv f c o g s u,
  table_rep E tk tv f dom lt a c o g t (State M n) (State V m) ->
  together E (State M n) (State V m) bs ->
  touches (a :: cells t) M (memory s) -> touches [c] V (memory u) ->
  together E s u bs.
Proof.
  intros E M n V m bs dom lt a t tk tv f c o g s u T [Rep Sep] Source Map.
  pose proof (source_table _ _ _ _ _ _ _ _ _ _ _ _ _ T) as Tree. cbn [memory] in Tree.
  assert (Kept : forall i j, bs i = Some j ->
      lookup i (memory s) = lookup i M).
  { intros i j I. apply Source. intros InTable.
    destruct (Rep i j I) as [_ [[data H] _]].
    exact (proj1 (separate_kinds _ _ _ _ _ _ _ _ _ _ _ Tree H i InTable) eq_refl). }
  split.
  - intros i j I. pose proof (Rep i j I) as B.
    pose proof (separate_models _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ T B) as Ne.
    destruct B as [Fit [[data H] [k L]]]. split; [exact Fit|]. split.
    + exists data. eapply holds_moved; [exact H|exact (Kept _ _ I)|].
      intros z D. apply Source. intros InTable.
      exact (proj2 (separate_kinds _ _ _ _ _ _ _ _ _ _ _ Tree H z InTable) D).
    + exists k. rewrite Map; [exact L|]. intros [D|[]]. contradiction.
  - intros i j k l I J Ne. destruct (Sep i j k l I J Ne) as [D A]. split; [exact D|].
    unfold separate, points in *. rewrite (Kept i j I), (Kept k l J). exact A.
Qed.
