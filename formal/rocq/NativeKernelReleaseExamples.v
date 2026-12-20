From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelAllocationRetirement NativeKernelAllocationReconcile NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationSnapshot.
From CppL Require Import NativeKernelUniqueBase.
From CppL Require Import NativeKernelAddressEvent.
From CppL Require Import NativeKernelAddressLog NativeKernelDistinctBase.
From CppL Require Import NativeKernelNumberRecovery NativeKernelNumberStream.
From CppL Require Import NativeKernelGrantOrdinal.
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse.
From CppL Require Import NativeKernelAddressReason NativeKernelAddressDiagnosis NativeKernelReleaseOrigin NativeKernelTaggedTrace NativeKernelTagCompleteness NativeKernelLifetimeAudit.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


(* Both zero-length blocks fit at zero. Only the source index says
   which ticket is being given up. *)
Definition zero_block := Block 0 0.
Definition zero_history i := [Obtain zero_block;Obtain zero_block;ReturnFrom i 0%Z].
Definition zero_trace id := [GrantBlock 0 zero_block;GrantBlock 1 zero_block;DropBlock id 0].

Example zero_free_first :
  audit_lifetimes (zero_history 0) = Some (zero_trace 0,Arena 2 [(1,zero_block)]).
Proof. vm_compute. reflexivity. Qed.

Example zero_free_second :
  audit_lifetimes (zero_history 1) = Some (zero_trace 1,Arena 2 [(0,zero_block)]).
Proof. vm_compute. reflexivity. Qed.

Theorem identical_addresses_different_lifetimes :
  strip_origins (zero_history 0) = strip_origins (zero_history 1) /\
  exists xs ys h t, audit_lifetimes (zero_history 0) = Some (xs,h) /\
    audit_lifetimes (zero_history 1) = Some (ys,t) /\ active h <> active t.
Proof.
  split;[reflexivity|]. exists (zero_trace 0),(zero_trace 1),(Arena 2 [(1,zero_block)]),
    (Arena 2 [(0,zero_block)]). split;[exact zero_free_first|].
  split;[exact zero_free_second|discriminate].
Qed.

Example zero_needs_origin :
  read_addresses (strip_origins (zero_history 1)) = None /\
  diagnose_addresses initial_arena (strip_origins (zero_history 1)) = Some (2,SharedBase).
Proof. vm_compute. now split. Qed.

Definition byte_block := Block 8 1.
Definition byte_history i :=
  [Obtain byte_block;ReturnFrom 0 8;Obtain byte_block;ReturnFrom i 8%Z].

Example byte_reuse :
  audit_lifetimes (byte_history 2) =
  Some ([GrantBlock 0 byte_block;DropBlock 0 8;GrantBlock 1 byte_block;DropBlock 1 8],Arena 2 []).
Proof. vm_compute. reflexivity. Qed.

Example byte_stale :
  strip_origins (byte_history 0) = strip_origins (byte_history 2) /\
  audit_lifetimes (byte_history 0) = None /\
  read_addresses (strip_origins (byte_history 0)) =
    Some ([GrantBlock 0 byte_block;DropBlock 0 8;GrantBlock 1 byte_block;DropBlock 1 8],Arena 2 []).
Proof. vm_compute. repeat split. Qed.

Example byte_wrong_address :
  audit_lifetimes [Obtain byte_block;ReturnFrom 0 9] = None.
Proof. vm_compute. reflexivity. Qed.

Example byte_wrong_event :
  audit_lifetimes (byte_history 1) = None /\
  audit_lifetimes (byte_history 3) = None.
Proof. vm_compute. now split. Qed.
