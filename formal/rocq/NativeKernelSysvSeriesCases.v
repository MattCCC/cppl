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
From CppL Require Import NativeKernelSysvSeriesExact.
From CppL Require Import NativeKernelSysvSeriesImage NativeKernelSysvSeriesAppend.
From CppL Require Import NativeKernelSysvSeriesCheck NativeKernelSysvSeriesAlias.
Import ListNotations.
Local Open Scope Z_scope.

Definition start_site := Site 64 272 zero_bank zero_bank.
Definition later_site := Site 400 608 zero_bank zero_bank.

(* The same arguments at 208 and 240 stay clear of both stacks.
   Change the result address and stack between observations. *)
Example relocating_sites_valid :
  Forall (usable_site 208 240) [start_site;later_site].
Proof.
  constructor.
  - exact (setup_usable 64 208 240 272 0 0 0 zero_bank zero_bank eq_refl
      zero_bank_words (zero_bank_words 40)).
  - constructor;[|constructor].
    exact (setup_usable 400 208 240 608 0 0 0 zero_bank zero_bank eq_refl
      zero_bank_words (zero_bank_words 40)).
Qed.

Example relocated_maximum_series :
  reproducible 208 240 [start_site;later_site]
    [encode_snapshot (2^127-1);encode_snapshot (2^127-1)].
Proof.
  assert (Sep : separated 208 240) by (unfold separated;lia).
  apply (proj1 (check_series_exact 208 240 [start_site;later_site] _ (or_introl Sep)
    relocating_sites_valid)). vm_compute. reflexivity.
Qed.

Example relocated_high_cut :
  reproducible 208 240 [start_site;later_site] [ErrorField (digits 16 (2^127))].
Proof.
  assert (Sep : separated 208 240) by (unfold separated;lia).
  apply (proj1 (check_series_exact 208 240 [start_site;later_site] _ (or_introl Sep)
    relocating_sites_valid)). vm_compute. reflexivity.
Qed.

Example premature_success_stop :
  check_series 208 240 [start_site;later_site] [encode_snapshot (-(2^127))] = false.
Proof. vm_compute. reflexivity. Qed.

Example return_after_error :
  check_series 208 240 [start_site;later_site]
    [encode_snapshot (-(2^127)-1);encode_snapshot 0] = false.
Proof. vm_compute. reflexivity. Qed.

Example inconsistent_operands :
  check_series 208 240 [start_site;later_site] [encode_snapshot 0;encode_snapshot 1] = false.
Proof. vm_compute. reflexivity. Qed.

Example alias_observation_denied :
  check_series 208 208 [start_site] [encode_snapshot 1] = false.
Proof. vm_compute. reflexivity. Qed.
