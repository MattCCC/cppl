From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes.
From CppL Require Import NativeKernelTypes NativeKernelInterface NativeKernelFactSteps.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.

(* The two calls to magnitude may run in either order. The
   references for quotient and rest stay at their syntactic positions. *)
Abbreviation op_at name := ltac:(function_number "kernel/src/types.cpp" name 0) (only parsing).
Definition divide_body : helper (op_at "divide") 2 := ltac:(capture_helper).
Definition remainder_body : helper (op_at "remainder") 2 := ltac:(capture_helper).

Lemma captured_division : forall E a b,
  grouped_body divide_body (@among rv) E [a;b] = kernel_body E (kernel E) (op_at "divide") [a;b] /\
  grouped_body remainder_body (@among rv) E [a;b] = kernel_body E (kernel E) (op_at "remainder") [a;b].
Proof. intros. split; apply as_captured; reflexivity. Qed.

Ltac selected_magnitudes :=
  repeat (repeat (first [choose_helper | selected_row_step | step]); try (split_if; try excluded)).

Theorem selected_divide : forall pick refuse a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z -> fits_wide (Z.quot x y) ->
  pure (helper_call divide_body pick refuse [a; b]) M n (yields (V_wide (Z.quot x y))) only_allocation.
Proof.
  intros pick refuse a b x y M n B A1 A2 X Y N R. rewrite signed_quotient in * by exact N. numerals. enter_helper. repeat bind. unfold pure. selected_magnitudes.
  eapply divide_magnitudes_spec; [ | | | | reflexivity | reflexivity | ]; [power_numeral; lia | power_numeral; lia | lia | lia | intros n' Hn].
  pose proof (quotient_bounds (Z.abs x) (Z.abs y) ltac:(lia) ltac:(lia)) as Q. selected_magnitudes.
  all: cbn [spent]; selected_magnitudes.
  all: destruct (xorb (x <? 0) (y <? 0))%Z; try discriminate; set (q := (Z.abs x / Z.abs y)%Z) in *; clearbody q; leave; unfold yields; f_equal; f_equal; arithmetic.
Qed.
Theorem selected_remainder : forall pick refuse a b x y M n,
  below n M -> gives M a (V_wide x) -> gives M b (V_wide y) -> fits_wide x -> fits_wide y -> y <> 0%Z ->
  pure (helper_call remainder_body pick refuse [a; b]) M n (yields (V_wide (Z.rem x y))) only_allocation.
Proof.
  intros pick refuse a b x y M n B A1 A2 X Y N. rewrite signed_remainder by exact N. numerals. enter_helper. repeat bind. unfold pure. selected_magnitudes.
  eapply divide_magnitudes_spec; [ | | | | reflexivity | reflexivity | ]; [power_numeral; lia | power_numeral; lia | lia | lia | intros n' Hn].
  pose proof (Z.mod_pos_bound (Z.abs x) (Z.abs y) ltac:(lia)) as Q. selected_magnitudes.
  all: cbn [spent]; selected_magnitudes.
  all: set (r := (Z.abs x mod Z.abs y)%Z) in *; clearbody r; leave; unfold yields; f_equal; f_equal; cbn [andb orb negb]; decided; first [reflexivity | arithmetic].
Qed.
