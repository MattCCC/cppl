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
From CppL Require Import NativeKernelSysvDifference.
Import ListNotations.
Local Open Scope Z_scope.

(* Pick the end of the signed interval that leaves room for d. *)
Definition left_endpoint d := if d <? 0 then -(2^127) else 2^127-1.
Definition right_witness d := left_endpoint d - d.
Definition difference_fits d := -(2^128) < d < 2^128.

Theorem endpoints_fit : forall d, difference_fits d ->
  fits_i128 (left_endpoint d) /\ fits_i128 (right_witness d).
Proof.
  unfold difference_fits, right_witness, left_endpoint, fits_i128.
  intros d D. destruct (Z.ltb_spec d 0); lia.
Qed.

Theorem endpoints_exact : forall d, left_endpoint d - right_witness d = d.
Proof. unfold right_witness. intros. lia. Qed.

Theorem possible_difference : forall d, difference_fits d <->
  exists x y, fits_i128 x /\ fits_i128 y /\ x-y=d.
Proof.
  intros. split.
  - intros D. exists (left_endpoint d),(right_witness d).
    destruct (endpoints_fit _ D). split; [assumption|]. split;[assumption|apply endpoints_exact].
  - intros (x & y & X & Y & <-). exact (difference_range _ _ X Y).
Qed.

Definition independent_layout s p q dst :=
  check_placement s p q dst && output_clear dst p && output_clear dst q && separate_inputs p q.

Theorem independent_setup : forall s p q dst pc x y,
  independent_layout s p q dst = true -> word pc -> fits_i128 x -> fits_i128 y ->
  valid_setup s p q dst pc x y = true.
Proof.
  unfold independent_layout,valid_setup,compatible_values,word.
  intros * L [P Q] X Y. apply andb_true_iff in L as [A B].
  rewrite A,B,(proj2 (Z.leb_le _ _) P),(proj2 (Z.ltb_lt _ _) Q),
    (proj2 (fits_i128_exact _) X),(proj2 (fits_i128_exact _) Y). reflexivity.
Qed.

Theorem endpoints_valid : forall s p q dst pc d,
  independent_layout s p q dst = true -> word pc -> difference_fits d ->
  valid_setup s p q dst pc (left_endpoint d) (right_witness d) = true.
Proof.
  intros * Place PC D. destruct (endpoints_fit _ D). now apply independent_setup.
Qed.
