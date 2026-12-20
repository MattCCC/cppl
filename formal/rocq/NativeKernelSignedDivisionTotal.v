From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes.
From CppL Require Import NativeKernelTypes NativeKernelMagnitudeTotal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.


(* Keep the original value specifications and strengthen the outcome
   using the allocation-free evaluation of each magnitude. *)
#[local] Remove Hints magnitude_spec : kernel_specs.
#[local] Hint Resolve magnitude_no_failure : kernel_specs.

Lemma divide_total : forall refuse a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z -> fits_wide (Z.quot x y) ->
  pure (kernel refuse (here "divide" 0) [a; b]) M n (yields (V_wide (Z.quot x y))) nothing.
Proof.
  intros refuse a b x y M n B A1 A2 X Y N R. rewrite signed_quotient in * by exact N. numerals. enter. repeat bind. unfold pure. run.
  eapply divide_magnitudes_spec; [ | | | | reflexivity | reflexivity | ]; [power_numeral; lia | power_numeral; lia | lia | lia | intros n' Hn].
  pose proof (quotient_bounds (Z.abs x) (Z.abs y) ltac:(lia) ltac:(lia)) as Q. run.
    all: destruct (xorb (x <? 0) (y <? 0))%Z; try discriminate; set (q := (Z.abs x / Z.abs y)%Z) in *; clearbody q; leave_number.
Qed.
Lemma remainder_total : forall refuse a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  pure (kernel refuse (here "remainder" 0) [a; b]) M n (yields (V_wide (Z.rem x y))) nothing.
Proof.
  intros refuse a b x y M n B A1 A2 X Y N. rewrite signed_remainder by exact N. numerals. enter. repeat bind. unfold pure. run.
  eapply divide_magnitudes_spec; [ | | | | reflexivity | reflexivity | ]; [power_numeral; lia | power_numeral; lia | lia | lia | intros n' Hn].
  pose proof (Z.mod_pos_bound (Z.abs x) (Z.abs y) ltac:(lia)) as Q. run.
  all: set (r := (Z.abs x mod Z.abs y)%Z) in *; clearbody r; leave_choice.
Qed.
