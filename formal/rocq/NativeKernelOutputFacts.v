From Stdlib Require Import List ZArith Bool Lia Permutation Sorting.Sorted.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelNodeFields
  NativeKernelTreeRead NativeKernelOutputAddresses NativeWideSubtract NativeX86Wide
  NativeX86Linear NativeWideMemory NativeWideInputs NativeX86Copy NativeX86Result
  NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch
  NativeKernelWalkRowFrame NativeKernelTableWords NativeKernelTablePlan NativeKernelTableLinked.
From CppL Require Import NativeKernelOutputHeap NativeKernelOutputPool.
From CppL Require Import NativeKernelOutputInventory NativeKernelOutputLinks NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTableHistory NativeKernelTableRead NativeKernelTableExtract.
From CppL Require Import LinearCanonical NativeCxxLogic.
From CppL Require Import NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelSysvFrames NativeKernelWalkFrame NativeKernelTableRegion NativeKernelTableLayout NativeKernelContainerOffsets NativeKernelTableCaptured NativeKernelOutputRead NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelOutputScope NativeKernelOutputLifetimes.
From CppL Require Import NativeX86Containers.
From CppL Require Import NativeKernelOutputResult NativeKernelOutputZeros NativeKernelLinear NativeKernelGrantOwnership NativeKernelScopedRecovery.
Import ListNotations.
Local Open Scope Z_scope.

Definition output_contract E bs log actions s out dst D t :=
  let R := subtract_rows D [] in
  let m := pack out in
  exists initial final own,
    let ps := node_bases own in
    let addr := output_address ps in
    lifetime_result log actions initial final own /\
    map snd own = map (node_at E) ps /\
    length own = length (filter (fun row => negb (snd row =? 0)) D) /\
    node_record E /\ physical E bs ps /\ live_layout s ps /\
    (forall b, In b bs -> Forall (fun p => excludes p b) ps) /\
    output_tree ps m (m dst) R t /\
    table_holds index_domain index_less (output_heap ps m (m dst)) 0 t /\
    linked_tree m addr 0 t /\
    Forall (captured_node linear_node_fields m) (describe_tree addr 0 t) /\
    map (read_pair_at m) (tree_order addr t) = enc_terms R.

Lemma counted_output : forall own m root D t, increasing D ->
  output_tree (node_bases own) m root (subtract_rows D []) t ->
  length own = length (filter (fun row => negb (snd row =? 0)) D).
Proof.
  intros * Sorted (_ & _ & P & _ & _ & Rows).
  pose proof (Permutation_length P) as Size. unfold tree_order,node_bases in Size.
  rewrite !length_map,(output_count _ _ Rows) in Size.
  rewrite <- negative_size, (negated_terms_exact _ Sorted). symmetry. exact Size.
Qed.

Lemma delivered_table : forall ps m root R t, address_book ps -> rows_fit R -> increasing R ->
  output_tree ps m root R t ->
  table_holds index_domain index_less (output_heap ps m root) 0 t /\
  linked_tree m (output_address ps) 0 t /\
  Forall (captured_node linear_node_fields m) (describe_tree (output_address ps) 0 t) /\
  map (read_pair_at m) (tree_order (output_address ps) t) = enc_terms R.
Proof.
  intros * Book Fit Order Tree. pose proof (inspect_output_complete _ _ _ _ _ Book Fit Order Tree) as Read.
  unfold inspect_output in Read. destruct (Nat.eqb _ _) in Read;[|discriminate Read].
  destruct (proj1 (read_table_exact _ _ _ _ Fit Order) Read) as [H Rows].
  destruct Tree as (_ & _ & _ & Placed & _).
  split;[exact H|]. split;[exact (placed_links _ _ _ _ Placed)|].
  split;[exact (layout_readback _ _ _ _ Placed)|].
  rewrite <- Rows. apply (placed_rows_exact _ _ _ _ Placed). rewrite Rows. exact (terms_in_range _ Fit).
Qed.

Theorem verified_output : forall E bs log actions out dst D t s,
  In null_block bs -> In (occupied_stack s) bs -> increasing D ->
  rows_fit (subtract_rows D []) ->
  read_result E bs log actions out dst (negated_terms D) = Some t ->
  output_contract E bs log actions s out dst D t.
Proof.
  intros * Null Stack Sorted Fit Read.
  assert (Order : increasing (subtract_rows D [])) by (apply increasing_subtract_rows;constructor).
  rewrite (negated_terms_exact _ Sorted) in Read.
  destruct (proj1 (read_result_exact _ _ _ _ _ _ _ _ _ Null Stack Fit Order) Read)
    as (initial & final & own & Scope & Sizes & Abi & Dis & Alloc & Tree).
  pose proof (proj2 (output_space_exact _ _ _) (conj Abi (conj Dis Alloc))) as Space.
  destruct (output_addresses _ _ _ _ Space Null Stack) as (Book & Live & Outside).
  exists initial,final,own. split;[exact (output_lifetimes _ _ _ _ _ Scope)|].
  split;[exact Sizes|]. split;[exact (counted_output _ _ _ _ _ Sorted Tree)|].
  split;[exact Abi|]. split;[exact Alloc|]. split;[exact Live|]. split;[exact Outside|].
  split;[exact Tree|]. exact (delivered_table _ _ _ _ _ Book Fit Order Tree).
Qed.
