From Stdlib Require Import List ZArith Bool Lia Permutation Sorting.Sorted.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelNodeFields
  NativeKernelTreeRead NativeKernelOutputAddresses NativeWideSubtract NativeX86Wide
  NativeX86Linear NativeWideMemory NativeWideInputs NativeX86Copy NativeX86Result
  NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch
  NativeKernelWalkRowFrame NativeKernelTableWords NativeKernelTablePlan NativeKernelTableLinked.
From CppL Require Import NativeKernelOrderedTableStorage NativeKernelSubscriptReplay NativeKernelSubscriptAllocation
  NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelImageStorage
  NativeKernelSysvFrames NativeKernelWalkFrame NativeKernelTableRegion NativeKernelTableLayout
  NativeKernelContainerOffsets NativeX86Containers.
Import ListNotations.
Local Open Scope Z_scope.

(* Each new node is checked against every previous node and every live
   caller block. The order in the allocation log need not be key order. *)
Fixpoint admits_nodes E bs ps :=
  match ps with
  | [] => true
  | p :: rest => room_for E bs p && admits_nodes E (node_at E p :: bs) rest
  end.

Theorem admits_nodes_exact : forall E ps bs,
  admits_nodes E bs ps = true <-> placement E bs ps.
Proof.
  induction ps as [|p ps IH];intros bs;cbn [admits_nodes placement];[tauto|].
  rewrite andb_true_iff,IH. reflexivity.
Qed.

Definition output_space E bs ps :=
  (bytes (node_request E) =? 64) && (aligned (node_request E) =? 16) &&
  scan_blocks bs && admits_nodes E bs ps.

Theorem output_space_exact : forall E bs ps,
  output_space E bs ps = true <-> node_record E /\ disjoint bs /\ physical E bs ps.
Proof.
  intros. unfold output_space. rewrite !andb_true_iff,!Z.eqb_eq,scan_exact,admits_nodes_exact,
    node_abi_match. unfold table_abi. split.
  - intros [[A D] P]. exact (conj A (conj D (proj1 (layout_placement _ _ _ D) P))).
  - intros [A [D P]]. exact (conj (conj A D) (proj2 (layout_placement _ _ _ D) P)).
Qed.

Definition address_book ps := Forall node_extent ps /\ NoDup ps.

Lemma book_nonzero : forall ps, address_book ps -> ~ In 0 ps.
Proof.
  intros ps [Ext _] I. destruct (proj1 (Forall_forall _ _) Ext 0 I) as [Pos _]. lia.
Qed.

Theorem output_addresses : forall E bs ps s,
  output_space E bs ps = true -> In null_block bs -> In (occupied_stack s) bs ->
  address_book ps /\ live_layout s ps /\
  forall b, In b bs -> Forall (fun p => excludes p b) ps.
Proof.
  intros * Space Null Frame. apply output_space_exact in Space as [Record [Dis Alloc]].
  apply node_abi_match in Record. apply (proj2 (layout_placement _ _ _ Dis)) in Alloc.
  pose proof (layout_live _ _ _ _ Record Null Frame Alloc) as Live.
  split;[exact (conj (proj1 Live) (layout_distinct _ (proj2 (proj2 Live))))|].
  exact (conj Live (placed_outside _ _ _ Record Alloc)).
Qed.
