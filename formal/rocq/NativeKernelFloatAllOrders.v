(* All source operation tags, including malformed arities. Selection
   at calls in the normalizer is independent from selection in fold. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps.
From CppL Require Import NativeKernelFloatFold.
From CppL Require Import NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelLiteralOrder NativeKernelFloatNormal NativeKernelExchangeOrder NativeKernelFloatSchedule
  NativeKernelFloatInputOrders NativeKernelFloatUnaryOrders NativeKernelFloatBinaryOrders
  NativeKernelFloatComparisonOrders.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

#[local] Unset Lia Cache.

Theorem floating_orders : forall out ins o T ts, normalizes_with out ins o T ts.
Proof.
  intros out ins o T ts.
  destruct (Nat.eq_dec (List.length ts) (float_arity (fop_number o))) as [L|L];
    [|exact (invalid_arity_with_orders out ins o T ts L)].
  destruct o; destruct ts as [|t0 [|t1 [|t2 ts]]]; cbn in L; try discriminate L.
  all: first [ apply negate_with_orders | apply from_integer_with_orders | apply nan_with_orders | 
    apply inf_with_orders | apply finite_with_orders | apply signbit_with_orders | 
    apply truncation_with_orders | apply convert_with_orders | apply eq_with_orders | 
    apply lt_with_orders | apply le_with_orders | apply unord_with_orders | 
    apply add_with_orders | apply subtract_with_orders | apply multiply_with_orders | 
    apply divide_with_orders ].
Qed.

Definition floating_dispatch out ins E i :=
  if Pos.eqb i primitive_float then
    fun args => match args with
    | [a;b;c] => normalize_with out ins E a b c
    | _ => undefined
    end
  else kernel E i.

Theorem dispatch_contract : forall out ins o T ts,
  float_normal_contract o T ts (floating_dispatch out ins).
Proof. intros. exact (floating_orders out ins o T ts). Qed.

Theorem dispatch_other : forall out ins E i, i <> primitive_float ->
  floating_dispatch out ins E i = kernel E i.
Proof. intros * Other. unfold floating_dispatch. now rewrite (proj2 (Pos.eqb_neq _ _) Other). Qed.
