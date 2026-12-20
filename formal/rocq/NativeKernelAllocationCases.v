From Stdlib Require Import String List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelAllocationReconcile NativeKernelAllocationCoverage
  NativeKernelAllocationRetirement NativeKernelAllocationImage NativeKernelAllocationFrame NativeKernelAllocationSnapshot.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.

Definition text_block := Block 64 24.
Definition foreign_block := Block 32 32.
Definition allocated := [GrantBlock 0 text_block; GrantBlock 1 foreign_block].
Definition reissued := allocated ++ [DropBlock 0 64; GrantBlock 2 text_block].
Definition text_image events (id : nat) :=
  recorded_image plain_platform true (fun _ => KChar) [VStr "0123456789abcdef"%string]
    events [id] [].

Example recorded_text :
  text_image allocated 0 = Some (Image [] [text_block],[(1,foreign_block)]).
Proof. reflexivity. Qed.

Example owner_permutation :
  complete_ledger allocated [0;1] = Some [(0,text_block); (1,foreign_block)].
Proof. reflexivity. Qed.

Example missing_foreign : complete_ledger allocated [0] = None.
Proof. reflexivity. Qed.

Example incorrect_base : audit_events (allocated ++ [DropBlock 0 65]) = None.
Proof. reflexivity. Qed.

Example collision_at_end : audit_events (allocated ++ [GrantBlock 2 (Block 87 2)]) = None.
Proof. reflexivity. Qed.

Example short_text_block : text_image [GrantBlock 0 (Block 64 16)] 0 = None.
Proof. reflexivity. Qed.

Example same_address_new_lifetime :
  text_image reissued 0 = None /\ text_image reissued 2 = text_image allocated 0.
Proof. split; reflexivity. Qed.

Example stale_free_after_reissue : audit_events (reissued ++ [DropBlock 0 64]) = None.
Proof. reflexivity. Qed.

Example release_reissued : audit_events (reissued ++ [DropBlock 2 64]) =
  Some (Arena 3 [(1,foreign_block)]).
Proof. reflexivity. Qed.

Example equal_empty_blocks :
  let zeros := [GrantBlock 0 (Block 16 0); GrantBlock 1 (Block 16 0)] in
  complete_ledger zeros [0;1] = Some [(0,Block 16 0); (1,Block 16 0)] /\
  complete_ledger zeros [0;0] = None.
Proof. split; reflexivity. Qed.
