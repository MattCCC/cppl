From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeKernelOrderedTable NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeWideMemory NativeKernelWalkLinks NativeKernelWalkDispatch NativeKernelWalkFrame
  NativeKernelWalkRowFrame NativeKernelWalkDecode NativeKernelWalkReplies.
From CppL Require Import NativeKernelWalkStep NativeKernelWalkCheck.
From CppL Require Import NativeKernelWalkServiceGuard.
From CppL Require Import NativeKernelWalkCycle NativeKernelWalkLoop NativeKernelWalkLoopStart NativeKernelWalkCyclePost NativeKernelWalkOffers.
Import ListNotations.
Local Open Scope Z_scope.

(* A single-node table at 512, with coefficient one.  The normal insert
   response selects a disjoint destination at 768.  The memory here
   models a call boundary, not the allocator inside the callee. *)
Definition leaf_table := Branch Leaf 1%nat (VInt (KU 32) 7) (VInt (KI 128) 1) 1 Leaf.
Definition leaf_addr (_ : nat) := 512.
Definition new_regs : bank := fun _ => 0.
Definition leaf_regs := put (put new_regs 2 512) 4 1024.
Definition leaf_store lo hi :=
  put (put (put (put (put new_regs 512 7) 528 1) 568 1) 784 lo) 792 hi.

Definition trim_words (m : bank) : bank := fun a => m a mod radix.
Lemma trimmed : forall m, data_words (trim_words m).
Proof. intros m a. apply Z.mod_pos_bound. unfold radix. lia. Qed.

Definition observed r m := Observe (Cpu r (trim_words m) false false) (trimmed m).
Definition test_service dest (edit_regs edit_mem : bank -> bank) (erase : bool) : offers :=
  fun req =>
    let r := request_regs req in let m := request_mem req in
    match callee req with
    | InsertSymbol => Some (observed (edit_regs (put r 0 dest)) (edit_mem m))
    | RemoveSymbol => if erase then Some (observed r m) else None
    end.

Inductive service_status :=
| VisitDone (visits : list Z) (lo hi : Z)
| InsertWaiting (at_node : Z)
| RemoveWaiting (at_node : Z)
| BadCoefficient (pc : Z)
| RanOut.

Definition test_loop input offer fuel :=
  match table_loop (checked_services leaf_addr leaf_table offer) 13 fuel input leaf_regs with
  | Some (vs,AtConstant m _) => VisitDone vs (m 784) (m 792)
  | Some (_,AwaitTable req) =>
    match callee req with
    | InsertSymbol => InsertWaiting (requested_node req)
    | RemoveSymbol => RemoveWaiting (requested_node req)
    end
  | Some (_,RowErrorEdge pc _) => BadCoefficient pc
  | None => RanOut
  end.

Definition service_ok := test_service 768 id id true.

Example leaf_continue :
  test_loop (leaf_store 0 1) service_ok 1 = VisitDone [512] (radix-1) 0.
Proof. vm_compute. reflexivity. Qed.

Example leaf_erase :
  test_loop (leaf_store 1 0) service_ok 1 = VisitDone [512] 0 0.
Proof. vm_compute. reflexivity. Qed.

Example leaf_blocked_erase :
  test_loop (leaf_store 1 0) (test_service 768 id id false) 1 = RemoveWaiting 512.
Proof. vm_compute. reflexivity. Qed.

Example leaf_overflow :
  test_loop (leaf_store 0 (2^63)) service_ok 1 = BadCoefficient 442.
Proof. vm_compute. reflexivity. Qed.

Example leaf_alias :
  test_loop (leaf_store 9 0) (test_service 512 id id true) 1 = InsertWaiting 512.
Proof. vm_compute. reflexivity. Qed.

Example leaf_corrupt_link :
  test_loop (leaf_store 9 0) (test_service 768 id (fun m => put m 544 512) true) 1 = InsertWaiting 512.
Proof. vm_compute. reflexivity. Qed.

Example leaf_clobber_cursor :
  test_loop (leaf_store 9 0) (test_service 768 (fun r => put r 15 0) id true) 1 = InsertWaiting 512.
Proof. vm_compute. reflexivity. Qed.

Example leaf_out_of_fuel : test_loop (leaf_store 9 0) service_ok 0 = RanOut.
Proof. vm_compute. reflexivity. Qed.
