From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.


Definition magnitude_id : positive := ltac:(function_number "kernel/src/types.cpp" "magnitude" 0).
Definition long_division_id : positive := ltac:(function_number "kernel/src/types.cpp" "divide_magnitudes" 0).

(* Passing and observing a signed 128-bit scalar cannot allocate. *)
Lemma magnitude_no_failure : forall refuse a z M n,
  below n M -> gives M a (V_wide z) -> fits_wide z ->
  pure (kernel refuse magnitude_id [a]) M n (yields (VInt (KU 128) (Z.abs z))) nothing.
Proof.
  intros refuse a z M n B A W. numerals. enter. repeat bind. shapes.
  run. all: leave_number.
Qed.

Definition abs_wide z := RVal (VInt (KU 128) (Z.abs z)).

Theorem magnitude_normal : forall E a z M n, below n M ->
  gives M a (V_wide z) -> fits_wide z ->
  exists j, n <= j /\ ends (kernel E magnitude_id [a]) (State M n)
    (Returned (State M j) (abs_wide z)).
Proof.
  intros * B Get Fit.
  destruct (magnitude_no_failure E a z M n B Get Fit) as [o [End Post]].
  destruct o as [[N j] r|t e| |]; try contradiction.
  - destruct Post as [Eq [Le Value]]. unfold yields in Value. cbn in Eq. subst.
    exists j;auto.
  - destruct Post as [_ [_ Bad]]. contradiction.
Qed.

Lemma numerator_magnitude : forall x, fits_wide x -> (0 <= Z.abs x < 2 ^ 128)%Z.
Proof. unfold fits_wide. intros x H. lia. Qed.

Lemma denominator_magnitude : forall y, fits_wide y -> y <> 0%Z -> (0 < Z.abs y <= 2 ^ 127)%Z.
Proof. unfold fits_wide. intros y H NZ. lia. Qed.
