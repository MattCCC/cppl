From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeExecution NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees
  NativeKernelLogic NativeKernelTypes NativeKernelInterface NativeKernelArithmetic NativeKernelDescriptions NativeKernelListOrder
  NativeKernelHelperSelection NativeKernelNumericResults NativeKernelRepresentCases.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

#[local] Hint Resolve inlined_term_literal inlined_term_primitive inlined_is_arithmetic inlined_arity : inlined_functions.
#[local] Hint Resolve describe_type_spec : kernel_specs.
From CppL Require Import NativeKernelExactFitOrder NativeKernelSymbolicFitOrder.

Theorem selected_representability : forall pick refuse a b o w s x y M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat (op_number o))) -> gives M b (V_int w s) ->
  int_ty_ok w s = true -> fits_width w -> term_fits x -> term_fits y -> In o [AddFits; SubFits; MulFits] ->
  pure (helper_call represent_body pick refuse [a; b; RVal (VVec (RClass C_Term) [enc_of_term x; enc_of_term y])]) M n
    (yields (enc_of_term (Normalize.fits w s o x y))) only_allocation.
Proof.
  intros pick refuse a b o w s x y M n.
  destruct (lit_value w s x) as [vx|] eqn:Lx; destruct (lit_value w s y) as [vy|] eqn:Ly.
  1: eapply selected_exact_fit; eassumption.
  all: apply selected_symbolic_fit; auto.
Qed.

Theorem represent_orders_agree : forall pick E F a b o w s x y M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat (op_number o))) -> gives M b (V_int w s) ->
  int_ty_ok w s = true -> fits_width w -> term_fits x -> term_fits y -> In o [AddFits; SubFits; MulFits] ->
  let args := [a; b; RVal (VVec (RClass C_Term) [enc_of_term x; enc_of_term y])] in
  agrees_on_return M n (kernel E (arith_id "representability") args)
    (helper_call represent_body pick F args).
Proof.
  intros pick E F a b o w s x y M n B A1 A2 S W X Y O args.
  eapply unique_answers; [eapply (representability_spec describe_type_spec E a b o w s x y); assumption
    | eapply (selected_representability pick F a b o w s x y); assumption |].
  unfold yields. congruence.
Qed.
