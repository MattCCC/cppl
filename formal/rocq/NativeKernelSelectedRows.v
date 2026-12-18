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
  NativeKernelTableTruth NativeKernelUnder NativeKernelChecker NativeKernelEvidence.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Theorem dispatch_order_sound : forall pick E a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (dispatcher_selection pick E a b) M n (truthful (float_row k ts)) only_allocation.
Proof.
  intros pick E a b k ts M n B A Sh K S W.
  eapply pure_weaken; [exact (selected_float_row pick E a b k ts M n B A Sh K S W)| |auto].
  intros r Row. split; [exact Row|]. intros P R Abs I rho. exact (float_row_sound Abs I k ts P rho R).
Qed.

Definition selected_float E pick (args : list rv) :=
  match args with
  | [a; b] => dispatcher_selection pick E a b
  | _ => undefined
  end.

Definition selected_int E pick (args : list rv) :=
  match args with
  | [a; b] => integer_table (table_group pick) E a b
  | _ => undefined
  end.

Lemma float_result : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (selected_float refuse pick [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some P => prop_fits P /\ float_row k ts = Some P | None => True end) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W.
  eapply pure_weaken; [exact (selected_float_row pick refuse a b k ts M n B A Sh K S W)| |auto].
  intros r [R F]. exists (float_row k ts). split; [exact R|].
  destruct (float_row k ts); [split; [exact F | reflexivity] | exact Logic.I].
Qed.

Lemma float_missing : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_type ts) ->
  fits_index k -> fits_size (List.length ts) -> every fits_type ts -> collect (map type_of_native ts) = None ->
  pure (selected_float refuse pick [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_native o) /\
       match o with Some Q => fits_prop Q /\ prop_of_native Q = None | None => True end) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W C.
  eapply pure_weaken; [exact (float_order_undecoded pick refuse a b k ts M n B A Sh K S W C)| |auto].
  intros r ->. exists None. split; [reflexivity | exact Logic.I].
Qed.

Lemma int_result : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_ty ts) ->
  fits_index k -> fits_size (List.length ts) -> every ty_fits ts ->
  pure (selected_int refuse pick [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_prop o) /\
       match o with Some P => prop_fits P /\ int_row k ts = Some P | None => True end) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W.
  eapply pure_weaken; [exact (chosen_int_row pick refuse a b k ts M n B A Sh K S W)| |auto].
  intros r [R F]. exists (int_row k ts). split; [exact R|].
  destruct (int_row k ts); [split; [exact F | reflexivity] | exact Logic.I].
Qed.

Lemma int_missing : forall pick refuse a b k ts M n,
  below n M -> gives M a (V_index k) -> shows M b (map enc_type ts) ->
  fits_index k -> fits_size (List.length ts) -> every fits_type ts -> collect (map type_of_native ts) = None ->
  pure (selected_int refuse pick [a; b]) M n
    (fun r => exists o, r = RVal (enc_optional_native o) /\
       match o with Some Q => fits_prop Q /\ prop_of_native Q = None | None => True end) only_allocation.
Proof.
  intros pick refuse a b k ts M n B A Sh K S W C.
  eapply pure_weaken; [exact (int_order_undecoded pick refuse a b k ts M n B A Sh K S W C)| |auto].
  intros r ->. exists None. split; [reflexivity | exact Logic.I].
Qed.
