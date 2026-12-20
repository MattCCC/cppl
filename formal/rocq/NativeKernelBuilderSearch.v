(* On a search hit the source iterator identifies the same row
   as the checker and a concrete allocation in the caller image.
   A miss yields the end iterator without reading a node. *)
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
  NativeKernelRowNodeRank NativeKernelBuilderNode.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition iterator_block im pos entries t nodes i r :=
  match nth_error entries i with
  | None => r = RVal (iterator_at None)
  | Some _ => exists id b,
      nth_error (cells t) i = Some id /\ r = RVal (iterator_at (Some id)) /\
      owner_block (cells t) nodes id = b /\
      nth_error (allocations im) (snd (pos : nat * nat) + row_index i entries) = Some b
  end.

Lemma iterator_position : forall E low under args V im p tv entries pos M a t i,
  read_image E low under (owners_of V args) im = true ->
  member_storage E under V im p tv entries ->
  borrowed_offsets under V p = Some pos ->
  rooted_tree M a t -> rows t = entries ->
  let nodes := row_nodes entries (blocks_at under V p im) in
  forallb (fits_row E (RClass C_TypedTerm) tv) nodes = true ->
  iterator_block im pos entries t nodes i (RVal (iterator_at (nth_error (cells t) i))).
Proof.
  intros * Read Store At Tree Rows nodes Fits. unfold iterator_block.
  destruct (nth_error entries i) as [entry|] eqn:Found.
  - destruct (proj1 (builder_node_at E low under args V im p tv entries pos M a t i entry
      Read Store At Tree Rows Found Fits)) as (id & b & Index & Eq & Global).
    exists id,b. split; [exact Index|]. rewrite Index. auto.
  - apply nth_error_None in Found. assert (End : nth_error (cells t) i = None).
    { apply nth_error_None. now rewrite cells_length, Rows. }
    now rewrite End.
Qed.

Definition stored_lookup E under V im m p tv entries keys :=
  exists pos, borrowed_offsets under V p = Some pos /\
    forall k, key_fits k ->
    let i := builder_index k keys in
    pure (find_member E p (enc_key k)) V m (refers_to V p tv entries i) only_allocation /\
    forall M n a q t, rooted_tree M a t -> rows t = entries -> below n M -> fetch M q = Some (enc_key k) ->
      let nodes := row_nodes entries (blocks_at under V p im) in
      forallb (fits_row E (RClass C_TypedTerm) tv) nodes = true ->
      wp (table_run E (RClass C_TypedTerm) tv (tree_order (k :: keys)) tb_find [RLoc (at_cell a); RLoc q])
        (fun s r => memory s = M /\ i <= length entries /\ iterator_block im pos entries t nodes i r)
        (fun _ _ => False) (State M n).

Theorem checked_lookup : forall E low under args V im m p tv entries keys,
  read_image E low under (owners_of V args) im = true ->
  member_storage E under V im p tv entries ->
  matches_lookup V m p tv entries keys ->
  stored_lookup E under V im m p tv entries keys.
Proof.
  intros * Read Store Search. pose proof Store as (pos & _ & At & _).
  exists pos. split; [exact At|]. intros k Fit i.
  destruct (Search E k Fit) as [Checker Source]. split; [exact Checker|].
  intros M n a q t Tree Rows B Query nodes Fits.
  eapply wp_mono; [exact (Source M n a q t Tree Rows B Query)| |].
  - intros s r [Same [Index ->]]. split; [exact Same|]. split; [exact Index|].
    exact (iterator_position E low under args V im p tv entries pos M a t i Read Store At Tree Rows Fits).
  - intros s e Bad. exact Bad.
Qed.

Theorem builder_storage_search : forall E low under args V im m c ds L G budget S,
  builder_at V c ds L G budget S -> below m V ->
  read_image E low under (owners_of V args) im = true ->
  exists vt xt dt, var_table vt S /\ value_table xt S /\ division_table dt S /\
    stored_lookup E under V im m (member (at_cell c) F_variables_) (RInt (KU 32))
      (map var_row vt) (map key_of vt) /\
    stored_lookup E under V im m (member (at_cell c) F_values_) (RClass C_Expression)
      (map value_row xt) (map key_of xt) /\
    stored_lookup E under V im m (member (at_cell c) F_divisions_) (RInt KBool)
      (map division_row dt) dt.
Proof.
  intros * Live B Read.
  destruct (builder_storage_at E low under args V im m c ds L G budget S Live B Read)
    as (vt & xt & dt & VT & XT & DT & (A & B' & C) & SA & SB & SC).
  exists vt,xt,dt. split; [exact VT|]. split; [exact XT|]. split; [exact DT|].
  split; [|split]; (eapply checked_lookup; eassumption).
Qed.
