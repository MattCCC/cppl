From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxOrder NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelPolynomials.
From CppL Require Import NativeCxxDepth NativeCxxProgramDepth NativeKernelSizes.
From CppL Require NativeComparatorLaws NativeTermIdentity NativeTermOrder.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeCxxOperandPair
  NativeKernelRowOrder NativeKernelHelperSelection NativeKernelWalkOrder NativeKernelArithmetic NativeKernelDescriptions NativeKernelNumericResults.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
#[local] Unset Lia Cache.
Local Open Scope nat_scope.

#[local] Hint Resolve inlined_term_literal inlined_term_primitive inlined_is_arithmetic inlined_arity : inlined_functions.

From CppL Require Import NativeKernelListOrder.
#[local] Hint Resolve describe_type_spec : kernel_specs.

Definition represent_case pick refuse a b o w s x y M n : Prop :=
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat (op_number o))) -> gives M b (V_int w s) ->
  int_ty_ok w s = true -> fits_width w -> term_fits x -> term_fits y -> In o [AddFits; SubFits; MulFits] ->
  pure (helper_call represent_body pick refuse [a; b; RVal (VVec (RClass C_Term) [enc_of_term x; enc_of_term y])]) M n
    (yields (enc_of_term (Normalize.fits w s o x y))) only_allocation.

Ltac represent_steps :=
  numerals; enter_helper; repeat bind; arithmetic_steps;
  match goal with
  | O : In _ [AddFits; SubFits; MulFits] |- _ =>
      cbn [In] in O; destruct O as [<- | [<- | [<- | []]]]; cbn [op_number] in *
  end.

Ltac represent_close :=
  arithmetic_cases; arithmetic_run; leave; unfold yields; unfold Normalize.fits;
    repeat match goal with L : lit_value _ _ _ = _ |- _ => rewrite L; clear L end;
    cbn [op_eqb negb andb]; unfold tlt; rewrite ?representable_machine in * by lia;
    repeat match goal with D : ?c = true |- context [?c] => rewrite D | D : ?c = false |- context [?c] => rewrite D end;
    try (erewrite fits_exact by (first [eassumption | lia]));
    cbn [Nat.eqb negb andb b2z tin_rangeb]; repeat (rewrite enc_term_prim; cbn [map]); reflexivity.
