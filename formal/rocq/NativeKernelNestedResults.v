(* Use the checker interface on every table request, including types
   with no decoding. Only the implementation of the call changes. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeKernelTableDispatch
  NativeKernelFacts NativeKernelTableSelections NativeKernelConversionOrder
  NativeKernelDispatchOrder NativeKernelIntTableOrder NativeKernelUndecodedRows CheckedSubstitution NativeKernelTableDomain
  NativeKernelNestedTables NativeKernelNestedDispatch NativeKernelNestedDomain NativeKernelNestedIntegers
  NativeKernelTableTruth NativeKernelUnder NativeKernelChecker NativeKernelEvidence.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Theorem nested_float_sound : forall pick E a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (nested_dispatch pick E a b) M n (truthful (float_row k ts)) only_allocation.
Proof.
  intros pick E a b k ts M n B A Sh K S W.
  eapply pure_weaken; [exact (nested_dispatch_result pick E a b k ts M n B A Sh K S W)| |auto].
  intros r Row. split; [exact Row|]. intros P R Abs I rho. exact (float_row_sound Abs I k ts P rho R).
Qed.

Theorem nested_int_sound : forall pick E a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (nested_int pick E a b) M n (truthful (int_row k ts)) only_allocation.
Proof.
  intros pick E a b k ts M n B A Sh K S W.
  eapply pure_weaken; [exact (nested_integer_rows pick E a b k ts M n B A Sh K S W)| |auto].
  intros r Row. split; [exact Row|]. intros P R Abs I rho. exact (int_row_sound Abs I k ts P rho R).
Qed.

Definition nested_float_call E pick (args : list rv) :=
  match args with
  | [a; b] => nested_dispatch pick E a b
  | _ => undefined
  end.

Definition nested_int_call E pick (args : list rv) :=
  match args with
  | [a; b] => nested_int pick E a b
  | _ => undefined
  end.

Lemma nested_float_result : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (nested_float_call refuse pick [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some P => prop_fits P /\ float_row k ts = Some P | None => True end) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W.
  eapply pure_weaken; [exact (nested_dispatch_result pick refuse a b k ts M n B A Sh K S W)| |auto].
  intros r [R F]. exists (float_row k ts). split; [exact R|].
  destruct (float_row k ts); [split; [exact F | reflexivity] | exact Logic.I].
Qed.

Lemma nested_float_missing : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_type ts) ->
  fits_index k -> fits_size (List.length ts) -> every fits_type ts -> collect (map type_of_native ts) = None ->
  pure (nested_float_call refuse pick [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_native o) /\
       match o with Some Q => fits_prop Q /\ prop_of_native Q = None | None => True end) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W C.
  eapply pure_weaken; [exact (nested_float_undecoded pick refuse a b k ts M n B A Sh K S W C)| |auto].
  intros r ->. exists None. split; [reflexivity | exact Logic.I].
Qed.

Lemma nested_int_result : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (nested_int_call refuse pick [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some P => prop_fits P /\ int_row k ts = Some P | None => True end) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W.
  eapply pure_weaken; [exact (nested_integer_rows pick refuse a b k ts M n B A Sh K S W)| |auto].
  intros r [R F]. exists (int_row k ts). split; [exact R|].
  destruct (int_row k ts); [split; [exact F | reflexivity] | exact Logic.I].
Qed.

Lemma nested_int_missing : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_type ts) ->
  fits_index k -> fits_size (List.length ts) -> every fits_type ts -> collect (map type_of_native ts) = None ->
  pure (nested_int_call refuse pick [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_native o) /\
       match o with Some Q => fits_prop Q /\ prop_of_native Q = None | None => True end) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W C.
  eapply pure_weaken; [exact (nested_int_undecoded pick refuse a b k ts M n B A Sh K S W C)| |auto].
  intros r ->. exists None. split; [reflexivity | exact Logic.I].
Qed.
