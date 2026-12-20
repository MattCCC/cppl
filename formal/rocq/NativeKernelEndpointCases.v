(* Incomplete endpoint tests, and limits of endpoint inference. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys.
From CppL Require Import NativeKernelRootRewrite NativeKernelLinkedCells.
From CppL Require Import NativeKernelFreshExtension NativeKernelCellRestore.
From CppL Require Import NativeKernelHistoryBoundary.
From CppL Require Import NativeKernelHistoryInitial.
From CppL Require Import NativeKernelStoreBoundary NativeKernelCallerExpiry NativeKernelBorrowWindow.
From CppL Require Import NativeKernelEndpointBorrow.
Import ListNotations.
Local Open Scope nat_scope.

Definition stacked_two := State [(4,Cell 1 VUnit);(2,Cell 0 VUnit)] 5.
Definition missing_under_top := State [(4,Cell 1 VUnit)] 5.

Example advancement_does_not_imply_history :
  live stacked_two /\ advances_store stacked_two missing_under_top /\
    ~ history stacked_two missing_under_top.
Proof.
  assert (Live : live stacked_two) by (unfold live,stacked_two;cbn [next memory stacked];repeat split;try exact I;lia).
  split;[exact Live|]. split.
  - split;[reflexivity|]. split;[split;[change (4 < 5);lia|exact I]|].
    intros a c Below Hit. unfold missing_under_top in Hit. cbn [memory lookup] in Hit.
    unfold stacked_two. cbn [memory lookup]. destruct (a =? 4) eqn:Test;[|discriminate].
    injection Hit as <-. exists (Cell 1 VUnit). now split.
  - intro Past. pose proof (history_boundary _ _ Live Past) as Impossible. discriminate.
Qed.

Example backwards_generation :
  store_boundary stacked_two (State [(2,Cell 0 VUnit)] 5) = true /\
  store_boundary stacked_two (State [(4,Cell 0 VUnit);(2,Cell 0 VUnit)] 5) = false.
Proof. now split. Qed.

Example illegal_insertion :
  store_boundary stacked_two (State [(3,Cell 0 VUnit);(2,Cell 0 VUnit)] 6) = false /\
  store_boundary stacked_two (State [(5,Cell 0 VUnit);(2,Cell 0 VUnit)] 6) = true.
Proof. now split. Qed.

Example duplicate_root_snapshot :
  store_boundary stacked_two (State [(5,Cell 0 VUnit);(5,Cell 1 VUnit)] 6) = false /\
  store_boundary (State [(2,Cell 0 VUnit);(2,Cell 0 VUnit)] 3) (State [] 3) = false.
Proof. now split. Qed.

Example skip_clock_and_restore :
  let final := State [(7,Cell 2 VUnit);(2,Cell 1 VMoved)] 9 in
  store_boundary stacked_two final = true /\
  origin_limit final = 2 /\ length (boundary_script plain_platform stacked_two final) = 8 /\
  check_history stacked_two (boundary_script plain_platform stacked_two final) final = true.
Proof. vm_compute. repeat split. Qed.

Example origin_interval_witness :
  check_boundary (State [] 2) stacked_two = true /\
  check_boundary (State [] 3) stacked_two = false /\
  origin_limit stacked_two = 2 /\ origin_limit (State [] 5) = 5.
Proof. vm_compute. repeat split. Qed.

Example same_snapshot_different_path :
  let p := Place 2 (Some 0) [] in
  let change := [set_root 2 false VMoved;set_root 2 false VUnit] in
  check_history stacked_two [] stacked_two = true /\
  check_history stacked_two change stacked_two = true /\
  fetch (memory stacked_two) p = Some VUnit /\
  exists u, replay_caller stacked_two (firstn 1 change) = Some u /\
    fetch (memory u) p = Some VMoved.
Proof.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exists (State [(4,Cell 1 VUnit);(2,Cell 0 VMoved)] 5). now split.
Qed.

Example expiration_time_ambiguous :
  let p := Place 2 (Some 0) [] in
  let final := State [(4,Cell 1 VUnit);(2,Cell 1 VUnit)] 5 in
  let advance := set_root 2 true VUnit in
  let ordinary := set_root 4 false VUnit in
  check_history stacked_two [advance;ordinary] final = true /\
  check_history stacked_two [ordinary;advance] final = true /\
  first_loss p [advance;ordinary] = Some 0 /\ first_loss p [ordinary;advance] = Some 1.
Proof. vm_compute. repeat split. Qed.

Example same_clock_different_events :
  let final := State (memory stacked_two) 6 in
  check_history stacked_two [EnterScope VMoved;LeaveScope 5] final = true /\
  check_history stacked_two [RequestSpace plain_platform [] None] final = true.
Proof. now split. Qed.
