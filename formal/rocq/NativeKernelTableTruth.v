(* A selected order can fail a storage request. On return it preserves
   the exact optional row, including absence, and every row it supplies
   is true in every interpretation. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder NativeKernelFacts NativeKernelTableSelections NativeKernelConversionOrder
  NativeKernelIntTableOrder NativeKernelTableDispatch NativeCxxOperandPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.


Definition truthful (o : option prop) (r : rv) : Prop :=
  fitting_row o r /\
  forall P, o = Some P -> forall Abs (I : interp Abs) rho, Semantics.holds Abs I rho P.

Theorem float_order_sound : forall pick E a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (chosen_table pick E a b) M n (truthful (float_row k ts)) only_allocation.
Proof.
  intros pick E a b k ts M n B A Sh K S W.
  eapply pure_weaken; [exact (chosen_float_row pick E a b k ts M n B A Sh K S W)| |auto].
  intros r Row. split; [exact Row|]. intros P R Abs I rho. exact (float_row_sound Abs I k ts P rho R).
Qed.

Theorem int_order_sound : forall pick E a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (integer_table (table_group pick) E a b) M n (truthful (int_row k ts)) only_allocation.
Proof.
  intros pick E a b k ts M n B A Sh K S W.
  eapply pure_weaken; [exact (chosen_int_row pick E a b k ts M n B A Sh K S W)| |auto].
  intros r Row. split; [exact Row|]. intros P R Abs I rho. exact (int_row_sound Abs I k ts P rho R).
Qed.

Example missing_row : forall P, ~ truthful None (RVal (enc_optional_prop (Some P))).
Proof. intros P [[Eq _] _]. discriminate. Qed.

Example absent_is_not_a_row : forall P, ~ truthful (Some P) (RVal (enc_optional_prop None)).
Proof. intros P [[Eq _] _]. discriminate. Qed.

Example initializer_order : forall d s,
  let fail := Operand Action (raise AllocationFailure) [] in
  let invalid := Operand Action undefined [] in
  let pick := pick_position 1 left_to_right in
  let k := fun _ : list rv => NativeCxxMachine.ret (RVal (VInt (KI 32) 0)) in
  table_group pick plain_platform true [fail; invalid] k d s = Some (Raised s AllocationFailure) /\
  table_group pick plain_platform false [fail; invalid] k d s = Some Undefined.
Proof.
  intros. split; [|reflexivity].
  cbn [table_group]. unfold among. cbn [free]. cbv beta. unfold tried. destruct (turn plain_platform (next s)); reflexivity.
Qed.
