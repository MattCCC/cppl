(* Identify a search hit in both the rooted tree and the original
   caller image. Its global index includes the storage of the members
   before the map, and all prior rows including key and payload blocks. *)
From Stdlib Require Import List ZArith Lia Permutation Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms Syntax Linear NativeCxxSemantics NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelValues NativeKernelLogic NativeKernelLinearState NativeKernelLinearValues
  NativeKernelComparison NativeKernelDescriptions NativeKernelOrderedTableTyped
  NativeKernelOrderedTablePosition NativeKernelOrderedTableEqual NativeKernelOrderedTableFind
  NativeKernelOrderedTableRank NativeKernelLinear NativeKernelOrderedTableMember NativeKernelOrderedTableBuilder
  NativeKernelArgumentImage NativeKernelBorrowedWindow NativeKernelImageStorage
  NativeKernelImageNodes NativeKernelInteriorLayout NativeKernelExpressionImage
  NativeKernelRowStorage NativeKernelMapStorage NativeKernelBuilderStorage
  NativeKernelRowNodeRank.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Lemma window_hit : forall bs offset count i b,
  nth_error (window bs offset count) i = Some b -> nth_error bs (offset+i) = Some b.
Proof.
  intros bs offset count i b. unfold window. rewrite <- row_lookup_shift.
  generalize (skipn offset bs) as rest. revert i.
  induction count as [|count IH]; intros [|i] [|x rest] Hit; try discriminate; try exact Hit.
  exact (IH i rest Hit).
Qed.

Lemma mapped_position : forall A B (f : A -> B) entries i b,
  nth_error (map f entries) i = Some b ->
  exists a, nth_error entries i = Some a /\ f a = b.
Proof.
  intros * Hit. rewrite nth_error_map in Hit.
  destruct (nth_error entries i) as [a|]; [|discriminate].
  exists a. injection Hit as ->. auto.
Qed.

Definition tree_block im pos entries t nodes i :=
  exists id b,
    nth_error (cells t) i = Some id /\
    owner_block (cells t) nodes id = b /\
    nth_error (allocations im) (snd (pos : nat * nat) + row_index i entries) = Some b.

Theorem builder_node_at : forall E low under args V im p tv entries pos M a t i entry,
  read_image E low under (owners_of V args) im = true ->
  member_storage E under V im p tv entries ->
  borrowed_offsets under V p = Some pos ->
  rooted_tree M a t -> rows t = entries -> nth_error entries i = Some entry ->
  let nodes := row_nodes entries (blocks_at under V p im) in
  forallb (fits_row E (RClass C_TypedTerm) tv) nodes = true ->
  tree_block im pos entries t nodes i /\
  exists b, nth_error (allocations im) (snd pos + row_index i entries) = Some b /\
    houses E (Row (RClass C_TypedTerm) tv) b /\
    (node_members E (RClass C_TypedTerm) tv <= extent b)%Z.
Proof.
  intros * Read Storage At Tree Rows Hit nodes Fits.
  destruct Storage as (where_ & Get & Position & _ & _ & _ & _ & _ & Assign).
  rewrite At in Position. injection Position as <-.
  destruct (Assign Fits M a t Tree Rows) as [Same [Resident _]].
  unfold typed_map in Get.
  destruct (read_storage_at _ _ _ _ _ _ _ _ _ Read Get At) as [Window [_ All]].
  destruct (row_index_present _ _ _ _ _ _ _ _ All Hit) as (b & Found & Housing).
  assert (Global : nth_error (allocations im) (snd pos + row_index i entries) = Some b).
  { rewrite Window in Found. exact (window_hit _ _ _ _ _ Found). }
  pose proof (row_index_exact _ (blocks_at under V p im) _ _ Hit) as Index.
  rewrite Found in Index. fold nodes in Index. split.
  - change (map (owner_block (cells t) nodes) (cells t) = nodes) in Same.
    rewrite <- Same in Index. destruct (mapped_position _ _ _ _ _ _ Index) as (id & Id & Eq).
    exists id,b. auto.
  - exists b. split; [exact Global|]. split; [exact Housing|].
    apply Z.leb_le. rewrite forallb_forall in Fits. apply Fits. eapply nth_error_In; eassumption.
Qed.
