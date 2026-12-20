From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Containers NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelTableWords NativeKernelTableInstall NativeKernelTableRegion NativeKernelWalkLinks NativeKernelWalkFirst NativeKernelSubscriptReplay.
Import ListNotations.
Local Open Scope Z_scope.

(* Both the field types and the field order are checked during capture.
   Use the captured offsets, including the two offsets inside the key-value pair. *)
Definition header_fields (m : bank) h (layout : list Z) :=
  match layout with
  | [sz;al;data;size;capacity] =>
    if (sz =? 32) && (al =? 8) then
      Some (m (offset h data), m (offset h size), m (offset h capacity))
    else None
  | _ => None
  end.

Definition checker_fields layout :=
  layout = binder_fields \/ layout = assumption_fields \/ layout = proposition_fields.

Theorem header_layout_exact : forall layout m h p size cap, checker_fields layout ->
  (header_fields m h layout = Some (p, Z.of_nat size, Z.of_nat cap) <->
   header_image m h p size cap).
Proof.
  intros * Which.
  assert (Captured : layout = [32;8;8;16;24]) by (destruct Which as [->|[->| ->]];reflexivity).
  rewrite Captured.
  change (Some (m (offset h 8),m (offset h 16),m (offset h 24)) =
    Some (p,Z.of_nat size,Z.of_nat cap) <-> header_image m h p size cap).
  unfold header_image.
  split.
  - intros E. injection E as P S C. exact (conj P (conj S C)).
  - intros [P [S C]].
    now rewrite P,S,C.
Qed.

Definition node_record E :=
  firstn 2 linear_node_fields = [bytes (node_request E);aligned (node_request E)].

Theorem node_abi_match : forall E, node_record E <-> table_abi E.
Proof.
  intro E. change ([64;16] = [bytes (node_request E);aligned (node_request E)] <-> table_abi E).
  split;[intro H;injection H as A B;split;symmetry;assumption|].
  intros [A B]. now rewrite A,B.
Qed.

Definition captured_node (layout : list Z) (m : bank) d :=
  let p := NativeKernelTableWords.slot d in
  match layout with
  | [sz;al;row_offset;key;coeff;l;r;parent;height] =>
    sz = 64 /\ al = 16 /\
    low_half (m (offset p (row_offset+key))) = index_bits d /\
    wide (m (offset p (row_offset+coeff))) (m (offset p (row_offset+coeff+8))) = multiplier d /\
    m (offset p l) = left_link d /\ m (offset p r) = right_link d /\
    m (offset p parent) = up_link d /\ low_half (m (offset p height)) = rank_bits d
  | _ => False
  end.

Theorem node_layout_exact : forall m d, node_extent (NativeKernelTableWords.slot d) ->
  (captured_node linear_node_fields m d <-> node_matches m d).
Proof.
  intros * E.
  cbn [captured_node linear_node_fields Z.add].
  rewrite (slot_offset (NativeKernelTableWords.slot d) 0 E ltac:(lia)), Z.add_0_r,
    (slot_offset (NativeKernelTableWords.slot d) 56 E ltac:(lia)).
  split;[intros [_ [_ Rest]];exact Rest|].
  intro H. exact (conj eq_refl (conj eq_refl H)).
Qed.

Theorem installed_captured : forall m d, legal_node d ->
  captured_node linear_node_fields (install m d) d.
Proof.
  intros * L. exact (proj2 (node_layout_exact _ _ (proj1 L)) (install_exact _ _ L)).
Qed.
