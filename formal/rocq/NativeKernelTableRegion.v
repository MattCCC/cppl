From Stdlib Require Import List ZArith Bool Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelOrderedTableStorage
  NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeWideSubtract
  NativeKernelSysvFrames NativeKernelWalkLinks NativeKernelWalkFrame NativeKernelWalkRowFrame.
Import ListNotations.
Local Open Scope Z_scope.

(* Clang 22, System V AMD64, OrderedTable<uint32_t, __int128>::Node.
   Exclude the null representation explicitly.  The generic allocation
   relation permits the first live block to start at zero. *)
Definition table_abi E := bytes (node_request E) = 64 /\ aligned (node_request E) = 16.
Definition null_block := NativeCxxRepresentation.Block 0 1.
Definition occupied_stack s := NativeCxxRepresentation.Block (s-64) 208.
Definition excludes p b := p+64 <= base b \/ base b+extent b <= p.

Theorem table_available : forall E bs p, table_abi E -> room_for E bs p = true ->
  0 <= p /\ p+64 <= radix /\ (16 | p) /\ Forall (excludes p) bs.
Proof.
  intros * [Size Alignment] Valid.
  unfold room_for, available in Valid. rewrite !andb_true_iff in Valid.
  destruct Valid as [[[[Capacity Base] End] Align] Apart].
  rewrite Z.leb_le in Base. rewrite Size, Z.leb_le in End.
  rewrite Alignment, Z.eqb_eq, Z.mod_divide in Align by lia.
  split;[exact Base|]. split;[unfold radix; unfold size_max, size_bits in End; lia|].
  split;[exact Align|]. apply Forall_forall. intros b I.
  rewrite forallb_forall in Apart. specialize (Apart b I).
  unfold separate, candidate in Apart. cbn [base extent] in Apart.
  rewrite Size, orb_true_iff, !Z.leb_le in Apart. exact Apart.
Qed.

Theorem allocated_node : forall E bs p, table_abi E -> In null_block bs ->
  room_for E bs p = true -> node_extent p.
Proof.
  intros * A N R. destruct (table_available E bs p A R) as (L & H & D & All).
  apply Forall_forall with (x:=null_block) in All;[|exact N].
  unfold excludes, null_block in All. cbn [base extent] in All. split; [lia|exact (conj H D)].
Qed.

Theorem allocated_frame : forall E bs s p, table_abi E -> In (occupied_stack s) bs ->
  room_for E bs p = true -> outside_frames s p 64.
Proof.
  intros * A N R. destruct (table_available E bs p A R) as (_ & _ & _ & All).
  apply Forall_forall with (x:=occupied_stack s) in All;[|exact N].
  unfold excludes, occupied_stack in All. cbn [base extent] in All. unfold outside_frames. lia.
Qed.

Theorem placed_outside : forall E ps bs, table_abi E -> placement E bs ps ->
  forall b, In b bs -> Forall (fun p => excludes p b) ps.
Proof.
  intros E ps. induction ps as [|p ps IH]; intros bs A P b I;[constructor|].
  destruct P as [R Rest]. constructor.
  - destruct (table_available E bs p A R) as (_ & _ & _ & All).
    exact (proj1 (Forall_forall _ _) All b I).
  - exact (IH _ A Rest b (or_intror I)).
Qed.

Theorem placed_apart : forall E ps bs p, table_abi E ->
  placement E bs (p::ps) -> Forall (node_separate p) ps.
Proof.
  intros * A [_ P]. pose proof (placed_outside _ _ _ A P (node_at E p) (or_introl eq_refl)) as F.
  apply Forall_forall. intros q I. pose proof (proj1 (Forall_forall _ _) F q I) as G.
  unfold excludes, node_at, candidate in G. cbn [base extent] in G.
  rewrite (proj1 A) in G. unfold node_separate. tauto.
Qed.
