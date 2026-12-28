(* The monotonicity helper with every premise list its callers supply. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Abbreviation floats name nth := ltac:(function_number "kernel/src/float_facts.cpp" name nth) (only parsing).

Lemma float_mono0_parameter : forall (from_list : bool) refuse a c d F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "mono" 0) [a; RVal ((if from_list then VInit else VVec (RClass C_Proposition)) []); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [] x y))) only_allocation.
Proof. intros from_list refuse a c d F x y M n B A1 A3 A4 X Y. destruct from_list; mono_proof. Optimize Proof. Qed.
Lemma float_mono0_spec : forall refuse a c d F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "mono" 0) [a; RVal (VInit []); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [] x y))) only_allocation.
Proof. exact (float_mono0_parameter true). Qed.
Optimize Heap.
Lemma float_mono1_parameter : forall (from_list : bool) refuse a c d F P x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "mono" 0) [a; RVal ((if from_list then VInit else VVec (RClass C_Proposition)) [enc_of_prop P]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P] x y))) only_allocation.
Proof. intros from_list refuse a c d F P x y M n B A1 A3 A4 H X Y. destruct from_list; mono_proof. Optimize Proof. Qed.
Lemma float_mono1_spec : forall refuse a c d F P x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "mono" 0) [a; RVal (VInit [enc_of_prop P]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P] x y))) only_allocation.
Proof. exact (float_mono1_parameter true). Qed.
Optimize Heap.
Lemma float_mono2_parameter : forall (from_list : bool) refuse a c d F P Q x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> prop_fits Q -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "mono" 0) [a; RVal ((if from_list then VInit else VVec (RClass C_Proposition)) [enc_of_prop P; enc_of_prop Q]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P; Q] x y))) only_allocation.
Proof. intros from_list refuse a c d F P Q x y M n B A1 A3 A4 H1 H2 X Y. destruct from_list; mono_proof. Optimize Proof. Qed.
Lemma float_mono2_spec : forall refuse a c d F P Q x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> prop_fits Q -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "mono" 0) [a; RVal (VInit [enc_of_prop P; enc_of_prop Q]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P; Q] x y))) only_allocation.
Proof. exact (float_mono2_parameter true). Qed.
Optimize Heap.
#[export] Hint Resolve float_mono0_spec float_mono1_spec float_mono2_spec : kernel_specs.
