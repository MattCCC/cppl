(* Executable boundaries for lifetime, generation, alias and issue checks. *)
From Stdlib Require Import List Bool Arith Lia.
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
From CppL Require Import NativeKernelCallerFault NativeKernelCallerDiagnosis.
Import ListNotations.
Local Open Scope nat_scope.


Definition replay_pair := VPair VUnit (VBool false).
Definition pair_caller := State [(4,Cell 0 replay_pair)] 5.
Definition first_member := Place 4 (Some 0) [PField s_first].
Definition second_member := Place 4 (Some 0) [PField s_second].
Definition set_second b := ChangeObject b second_member (VBool true).
Definition changed_pair g := State [(4,Cell g (VPair VUnit (VBool true)))] 5.

Example shared_owner_two_cuts :
  owner_candidates (memory pair_caller) [replay_pair;VUnit] (RLoc first_member) VUnit =
    [(0,0);(1,1)] /\
  sole_candidate (memory pair_caller) [replay_pair;VUnit] (RLoc first_member) VUnit = None.
Proof. vm_compute. now split. Qed.

Example sibling_frame_keeps_only_subobject :
  stable_location (memory pair_caller) [replay_pair] (RLoc first_member) VUnit
    [set_second false] = false /\
  stable_location (memory pair_caller) [replay_pair;VUnit] (RLoc first_member) VUnit
    [set_second false] = true /\
  replay_caller pair_caller [set_second false] = Some (changed_pair 0) /\
  owner_candidates (memory (changed_pair 0)) [replay_pair;VUnit] (RLoc first_member) VUnit =
    [(1,1)].
Proof. vm_compute. repeat split. Qed.

Example structural_sibling_expires :
  replay_caller pair_caller [set_second true] = Some (changed_pair 1) /\
  first_loss first_member [set_second true] = Some 0 /\
  fetch (memory (changed_pair 1)) first_member = None /\
  fetch (memory (changed_pair 1)) (refreshed first_member true) = Some VUnit.
Proof. vm_compute. repeat split. Qed.

Example first_bad_version :
  diagnose_caller pair_caller
    [set_second true;ChangeObject false first_member VUnit;LeaveScope 9] =
    Some (1,changed_pair 1,WrongGeneration 1).
Proof. reflexivity. Qed.

Example wrong_local_after_nested_return :
  diagnose_caller pair_caller [EnterScope VUnit;LeaveScope 5;LeaveScope 5] =
    Some (2,State [(4,Cell 0 replay_pair)] 6,WrongLocal 4).
Proof. reflexivity. Qed.

Example returned_twice :
  diagnose_caller pair_caller [LeaveScope 4;LeaveScope 4] = Some (1,State [] 5,EmptyScope).
Proof. reflexivity. Qed.

Example new_local_not_old_reference :
  diagnose_caller pair_caller
    [LeaveScope 4;EnterScope replay_pair; ChangeObject false first_member VUnit] =
    Some (2,State [(5,Cell 0 replay_pair)] 6,AbsentRoot).
Proof. reflexivity. Qed.

Example current_but_missing_subobject :
  let before := State [(4,Cell 0 VUnit)] 5 in
  current first_member (Cell 0 VUnit) = true /\
    diagnose_caller before [ChangeObject false first_member VUnit] =
      Some (0,before,InvalidSubobject).
Proof. now split. Qed.

Example forged_refusal : forall E,
  diagnose_caller pair_caller [RequestSpace E [] (Some AllocationFailure)] =
    Some (0,pair_caller,WrongReply None) /\
  check_history pair_caller [RequestSpace E [] None] (State (memory pair_caller) 6) = true.
Proof. intros. split; reflexivity. Qed.

Example current_cell_lost_path :
  let old := State [(4,Cell 0 (VUniq (Some VUnit)))] 5 in
  let after := State [(4,Cell 0 (VUniq None))] 5 in
  let q := Place 4 (Some 0) [POwn] in
  let ops := [ChangeObject false (at_cell 4) (VUniq None)] in
  replay_caller old ops = Some after /\ first_loss q ops = None /\
  fetch (memory old) q = Some VUnit /\ fetch (memory after) q = None /\
  place_frame q ops = false.
Proof. vm_compute. repeat split. Qed.
