From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelSizes NativeKernelMagnitudeTotal.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.


(* The parameter and the local unsigned representation each take one cell. *)
Lemma magnitude_clock : forall refuse a z M n,
  below n M -> gives M a (V_wide z) -> fits_wide z ->
  wp (kernel refuse magnitude_id [a])
    (fun s r => s = State M (S (S n)) /\ yields (VInt (KU 128) (Z.abs z)) r)
    (fun _ _ => False) (State M n).
Proof.
  intros refuse a z M n B A W. numerals. enter. repeat bind. shapes.
  run. all: first [reflexivity | f_equal; f_equal; arithmetic].
Qed.

Theorem magnitude_ticks : forall E a z M n,
  below n M -> gives M a (V_wide z) -> fits_wide z ->
  ends (kernel E magnitude_id [a]) (State M n)
    (Returned (State M (n+2)) (abs_wide z)).
Proof.
  intros * B Get Fit. destruct (magnitude_clock E a z M n B Get Fit) as [o [End Post]].
  destruct o as [s r| | |];try contradiction. destruct Post as [-> Value].
  unfold yields in Value. subst r. replace (n+2) with (S (S n)) by lia. exact End.
Qed.
