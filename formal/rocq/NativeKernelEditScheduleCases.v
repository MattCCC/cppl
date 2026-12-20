(* Executable witnesses for legal exchanges and blocked orders. *)
From Stdlib Require Import List Bool Arith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxRepresentation NativeCxxLogic NativeCxxFrames NativeKernelObjects NativeKernelEncoding
  NativeKernelRepresentation KernelEntry NativeObligations NativeKernelSoundness NativeKernelOwnerStorage
  NativeKernelCallerLifetime NativeKernelCallerHistory NativeKernelArgumentOwners
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeCxxOperands NativeKernelObservedInputs.
From CppL Require Import NativeKernelOwnerCuts.
From CppL Require Import NativeKernelOwnerCandidates.
From CppL Require Import NativeKernelOwnerAmbiguity.
From CppL Require Import NativeKernelPublicLocations NativeKernelBorrowFrame.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement.
From CppL Require Import NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart NativeKernelAssignProjection.
From CppL Require Import NativeKernelSlotFrame.
From CppL Require Import NativeKernelStableInputs.
From CppL Require Import NativeKernelProjectionExchange NativeKernelSelectorExchange NativeKernelWritableProjection NativeKernelPathExchange.
From CppL Require Import NativeKernelCallerExchange NativeKernelCallerPermutation NativeKernelCallerSwaps NativeKernelSwapCoverage.
From CppL Require Import NativeKernelEditSelection NativeKernelEditFront NativeKernelEditPlan NativeKernelEditPlanCoverage.
From CppL Require Import NativeKernelResidualSwap.
From CppL Require Import NativeKernelEditMinimum NativeKernelEditProjection NativeKernelEditBarriers NativeKernelEditStability NativeKernelCallerFault NativeKernelCallerDiagnosis NativeKernelCallerReplayCases.
Import ListNotations.
Local Open Scope nat_scope.


Definition change_first := ChangeObject false first_member (VBool false).
Definition change_other_root := ChangeObject true (at_cell 5) VUnit.
Definition write_triple := [change_first;set_second false;change_other_root].

Example reverse_three_edits :
  order_edits [2;1;0] write_triple = Some (rev write_triple) /\
  compile_edits [2;1;0] = [1;0;1] /\ reorderable_edits write_triple = true.
Proof. vm_compute. repeat split. Qed.

Example reverse_cost_tight : forall script,
  edit_swaps script write_triple = Some (rev write_triple) -> 3 <= length script.
Proof.
  intros * Run. exact (proj2 (edit_plan_minimum write_triple (rev write_triple) [2;1;0] eq_refl) _ Run).
Qed.

Example reverse_in_context :
  replay_caller pair_caller (EnterScope (VBool true)::rev write_triple ++ [LeaveScope 5]) =
    Some (State [(4,Cell 0 (VPair (VBool false) (VBool true)))] 6).
Proof. reflexivity. Qed.

Example incomplete_plan :
  order_edits [1;0] write_triple = None /\
  order_edits [1;0;0;0] write_triple = None /\
  order_edits [0;2;0] write_triple = None.
Proof. vm_compute. repeat split. Qed.

Example write_alias_rejected :
  order_edits [1;0] [change_first;ChangeObject false first_member VUnit] = None /\
  order_edits [1;0] [change_first;ChangeObject false (at_cell 4) replay_pair] = None.
Proof. now split. Qed.

Example version_order_matters :
  order_edits [1;0] [change_first;set_second true] = None /\
  replay_caller pair_caller [set_second true;change_first] = None /\
  replay_caller pair_caller [change_first;set_second true] =
    Some (State [(4,Cell 1 (VPair (VBool false) (VBool true)))] 5).
Proof. vm_compute. repeat split. Qed.

Example mixed_repeated_edits :
  order_edits [0;1;0] [change_first;change_first;set_second false] =
    Some [change_first;set_second false;change_first] /\
  order_edits [1;0;0] [change_first;change_first;set_second false] = None.
Proof. now split. Qed.

Example fixed_tick_between_writes : forall E,
  order_edits [2;0;0] [change_first;RequestSpace E [] None;set_second false] = None /\
  swap_edit 0 [change_first;RequestSpace E [] None] = None.
Proof. intros. split; reflexivity. Qed.

Definition row_member name := Place 7 None [PRow 0;PField name].
Definition row_write name b := ChangeObject false (row_member name) (VBool b).

Example nested_row_exchange :
  order_edits [1;0] [row_write s_first true;row_write s_second false] =
    Some [row_write s_second false;row_write s_first true] /\
  replay_caller (State [(7,Cell 0 (VMap None RAny RAny [(VUnit,VUnit)]))] 8)
    [row_write s_second false;row_write s_first true] =
    Some (State [(7,Cell 0 (VMap None RAny RAny [(VBool true,VBool false)]))] 8).
Proof. now split. Qed.

Example absent_second_write :
  let bad := ChangeObject false (Place 4 None [PField s_pair]) VUnit in
  order_edits [1;0] [change_first;bad] = Some [bad;change_first] /\
  replay_caller pair_caller [change_first;bad] = None /\
  replay_caller pair_caller [bad;change_first] = None /\
  diagnose_caller pair_caller [bad;change_first] = Some (0,pair_caller,InvalidSubobject).
Proof. vm_compute. repeat split. Qed.
