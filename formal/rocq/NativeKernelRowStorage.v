(* A map row owns its node before the allocations of its key and
   mapped value. Split in storage order, preserving both lists. A
   vector or expression inside one row can own many allocations. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule NativeKernelSubtractCopy
  NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelImageNodes NativeKernelImagePacking NativeKernelImageSubtract
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelImageSlices
  NativeKernelOwnerStorage NativeKernelOrderedTableStorage.
Import ListNotations.
Local Open Scope list_scope.

Definition row_children (entry : value * value) := stored (fst entry) ++ stored (snd entry).

Fixpoint row_nodes (rows : list (value * value)) (bs : list block) :=
  match rows,bs with
  | entry::tail,b::rest =>
      b :: row_nodes tail (skipn (length (row_children entry)) rest)
  | _,_ => []
  end.

Fixpoint inside_rows (rows : list (value * value)) (bs : list block) :=
  match rows,bs with
  | entry::tail,_::rest =>
      let n := length (row_children entry) in
      firstn n rest ++ inside_rows tail (skipn n rest)
  | _,_ => []
  end.

Lemma stored_row : forall o k t x y tail,
  stored (VMap o k t ((x,y)::tail)) =
  Row k t :: row_children (x,y) ++ stored (VMap o k t tail).
Proof.
  intros. unfold row_children. rewrite <- app_assoc. reflexivity.
Qed.

Lemma row_prefix : forall E ds xs ys,
  Forall2 (houses E) ds xs ->
  firstn (length ds) (xs ++ ys) = xs /\ skipn (length ds) (xs ++ ys) = ys.
Proof.
  intros * Housing. induction Housing as [|d b ds xs House Tail [Take Drop]].
  - split; reflexivity.
  - cbn [length firstn skipn app]. now rewrite Take,Drop.
Qed.

Theorem row_partition : forall E o k t entries bs,
  Forall2 (houses E) (stored (VMap o k t entries)) bs ->
  Forall2 (houses E) (List.repeat (Row k t) (length entries)) (row_nodes entries bs) /\
  Forall2 (houses E) (flat_map row_children entries) (inside_rows entries bs) /\
  Permutation (row_nodes entries bs ++ inside_rows entries bs) bs.
Proof.
  intros E o k t entries. induction entries as [|[x y] tail IH]; intros bs All.
  - inversion All. repeat split; constructor.
  - rewrite stored_row in All. inversion All as [|? b ? rest Here More]; subst.
    destruct (housed_split _ _ _ _ More) as (first & next & -> & Child & Following).
    destruct (row_prefix _ _ _ next Child) as [Take Drop].
    destruct (IH _ Following) as [Nodes [Contents Order]].
    cbn [row_nodes inside_rows length List.repeat flat_map]. rewrite Take,Drop.
    split; [now constructor|]. split; [now apply Forall2_app|].
    cbn [app]. apply perm_skip.
    eapply Permutation_trans; [|exact (Permutation_app_head first Order)].
    rewrite app_assoc, (app_assoc first).
    apply Permutation_app_tail, Permutation_app_comm.
Qed.

Lemma rows_accounted : forall E o k t entries bs,
  Forall2 (houses E) (stored (VMap o k t entries)) bs ->
  length (row_nodes entries bs) = length entries /\
  length (inside_rows entries bs) = length (flat_map row_children entries).
Proof.
  intros * All. destruct (row_partition _ _ _ _ _ _ All) as [Rows [Inner _]].
  pose proof (Forall2_length Rows) as Count. rewrite repeat_length in Count.
  split; [now symmetry|symmetry; exact (Forall2_length Inner)].
Qed.

Definition fits_row E k t b := (node_members E k t <=? extent b)%Z.

Theorem row_layout : forall E o k t entries bs,
  Forall2 (houses E) (stored (VMap o k t entries)) bs -> disjoint bs ->
  forallb (fits_row E k t) (row_nodes entries bs) = true ->
  forall tree, NoDup (cells tree) -> rows tree = entries ->
  let f := owner_block (cells tree) (row_nodes entries bs) in
  map f (cells tree) = row_nodes entries bs /\ resident E k t f (cells tree) /\
  disjoint (map f (cells tree) ++ inside_rows entries bs) /\
  Permutation (map f (cells tree) ++ inside_rows entries bs) bs.
Proof.
  intros * All [sorted [P Good]] Ready tree Unique Rows f.
  assert (Same : map f (cells tree) = row_nodes entries bs).
  { apply recover_blocks; [exact Unique|]. rewrite cells_length, Rows.
    exact (proj1 (rows_accounted _ _ _ _ _ _ All)). }
  destruct (row_partition _ _ _ _ _ _ All) as [_ [_ Order]].
  assert (Disjoint : disjoint (row_nodes entries bs ++ inside_rows entries bs)).
  { exists sorted. split; [eapply Permutation_trans; eassumption|exact Good]. }
  split; [exact Same|]. unfold resident. rewrite Same. split; [|auto]. split.
  - apply (middle_blocks [] _ (inside_rows entries bs)). exact Disjoint.
  - rewrite Forall_forall. intros b Member. apply Z.leb_le.
    rewrite forallb_forall in Ready. now apply Ready.
Qed.
