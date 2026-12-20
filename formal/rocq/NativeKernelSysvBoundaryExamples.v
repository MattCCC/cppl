From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxPlatform NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelObjects NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideEmpty
  NativeWideMemory NativeWideFields NativeWideInputs NativeX86Copy NativeX86Empty
  NativeX86Registers NativeX86Result NativeX86Image NativeX86Epilogue NativeX86Stack NativeWideCaller NativeWideImage NativeWideFinish
  NativeX86Entry NativeX86Clone NativeWideFrame NativeWideInvocation NativeWideExact.
From CppL Require Import NativeKernelSysvFrames NativeKernelSysvSave NativeKernelSysvCall NativeKernelSysvBack.
From CppL Require Import NativeKernelSysvInputs.
From CppL Require Import NativeKernelSysvDispatch NativeKernelSysvTransfer.
From CppL Require Import NativeKernelSysvArrival.
From CppL Require Import NativeKernelSysvTargets NativeKernelSysvExit NativeKernelSysvInvocation NativeKernelSysvOperands NativeKernelSysvExact.
From CppL Require Import NativeKernelSysvBytes NativeKernelSysvEffects NativeKernelSysvObservation.
From CppL Require Import NativeKernelSysvFrameProof NativeKernelSysvIsolation.
From CppL Require Import NativeKernelSysvReadout.
From CppL Require Import NativeKernelSysvLayout NativeKernelSysvEncoding NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelSysvCompleteInputs NativeKernelSysvWrap.
From CppL Require Import NativeKernelSysvDifference NativeKernelSysvPayload.
From CppL Require Import NativeKernelSysvDirect.
From CppL Require Import NativeKernelSysvReplayEntry NativeKernelSysvFront NativeKernelSysvFollow.
From CppL Require Import NativeKernelSysvSimulator.
From CppL Require Import NativeKernelSysvDispatchKinds NativeKernelSysvInvocationReplay.
From CppL Require Import NativeKernelSysvRecorded NativeKernelSysvEndpoints NativeKernelSysvReachable NativeKernelSysvRelocation.
From CppL Require Import NativeKernelSysvCanonical NativeKernelSysvInverse NativeKernelSysvOctets NativeKernelSysvShape.
From CppL Require Import NativeKernelSysvVacancy NativeKernelSysvFeasible NativeKernelSysvSourceBytes.
From CppL Require Import NativeKernelSysvClassification NativeKernelSysvReplayExact.
From CppL Require Import NativeKernelSysvByteReplay.
From CppL Require Import NativeKernelSysvByteIsolation NativeKernelSysvResultMemory.
From CppL Require Import NativeKernelSysvRepeatBytes NativeKernelSysvCuts NativeKernelSysvByteFields.
From CppL Require Import NativeKernelSysvRepeatSite.
From CppL Require Import NativeKernelSysvReturnSite.
From CppL Require Import NativeKernelSysvReplaySites NativeKernelSysvSiteSetup.
Import ListNotations.
Local Open Scope Z_scope.

(* Exercise the address checks at exact interval boundaries. *)
Example stack_first_slot : independent_layout 64 208 240 272 = true.
Proof. vm_compute. reflexivity. Qed.

Example stack_at_limit : stack_extent (radix-144) = false.
Proof. vm_compute. reflexivity. Qed.

Example stack_last_aligned : independent_layout (radix-160) 16 48 80 = true.
Proof. vm_compute. reflexivity. Qed.

Example return_slot_conflict : valid_setup 256 384 512 768 0 1 1 = false.
Proof. vm_compute. reflexivity. Qed.

Example saved_clone_conflict : valid_setup 256 176 512 768 0 1 1 = false.
Proof. vm_compute. reflexivity. Qed.

Example aliased_disagreement : valid_setup 256 512 512 768 0 (-1) 1 = false.
Proof. vm_compute. reflexivity. Qed.

Example output_partial_overlap : valid_setup 256 512 768 464 0 1 0 = false.
Proof. vm_compute. reflexivity. Qed.

Example truncated_payload : snapshot_valid (ErrorField (digits 15 1)) = false.
Proof. vm_compute. reflexivity. Qed.

Example invalid_payload_byte : snapshot_valid (ErrorField (256::digits 15 1)) = false.
Proof. vm_compute. reflexivity. Qed.

Example invalid_success_tag :
  snapshot_valid (StoredFields (digits 8 0,digits 16 0,[0])) = false.
Proof. vm_compute. reflexivity. Qed.

Example overflow_zero_impossible : snapshot_valid (ErrorField (digits 16 0)) = false.
Proof. vm_compute. reflexivity. Qed.

Example maximum_difference_payload :
  encode_snapshot (2^128-1) = ErrorField (digits 16 (-1)).
Proof. vm_compute. reflexivity. Qed.

Example minimum_difference_payload :
  encode_snapshot (1-2^128) = ErrorField (digits 16 1).
Proof. vm_compute. reflexivity. Qed.
