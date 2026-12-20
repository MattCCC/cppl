(* The two arithmetic helpers are selected only after both literal
   operands have been read. Division by zero and the nonliteral
   arithmetic paths stay in the captured normalizer. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelPolynomials NativeKernelSizes NativeKernelDescriptions NativeKernelArithmetic
  NativeKernelCells NativeKernelFactSteps NativeKernelReader NativeKernelWork NativeKernelReading NativeKernelRendering
  NativeKernelTreeCopies NativeKernelPrimitiveResults NativeKernelContext NativeKernelPrimitiveStart NativeKernelPolynomial
  NativeKernelPrimitiveMoves NativeKernelPrimitiveArithmetic NativeKernelComparison NativeKernelPredicates
  NativeCxxOperandSelection NativeKernelHelperSelection NativeKernelDivisionOrder NativeKernelComparisonMoves
  NativeKernelPrimitiveDivision NativeKernelNormalizerTargets NativeKernelNormalizerStep NativeKernelIntegerOrders NativeTermOrder
  NativeKernelPrimitiveEquality NativeKernelComparatorOrders NativeKernelComparatorRecursion
  NativeKernelDivisionOrders NativeKernelFitsOrders NativeKernelEqualityOrders
  NativeKernelArithmeticNormalizer NativeKernelPrimitive.
Import ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.


Definition sign_test_op o := match o with OEq | ONe => true | _ => false end.

Lemma sign_ops : forall o,
  sign_test_op o = true <-> o = OEq \/ o = ONe.
Proof. destruct o; cbn [sign_test_op]; intuition congruence. Qed.

Definition sign_orders picks fallback :=
  binary_dispatch sign_test_op (sign_dispatch picks) fallback.

Theorem sign_orders_ok : forall picks fallback, integer_dispatch_ok fallback ->
  integer_dispatch_ok (sign_orders picks fallback).
Proof.
  intros * Ordinary. apply select_binary; [exact Ordinary|].
  intros o w s x y Ok Test. apply scheduled_equality; [exact Ok|now apply sign_ops].
Qed.

Definition ordered_integers (picks : nat -> list selection) numeric j :=
  sign_orders (picks j) (mixed_integer numeric j).

Theorem ordered_integers_ok : forall picks numeric j, integer_dispatch_ok (ordered_integers picks numeric j).
Proof.
  intros. apply sign_orders_ok. destruct numeric as [[[cmp div] fit]|].
  - apply numeric_orders_ok.
  - exact normalize_primitive_refines_proof.
Qed.

Lemma separate_binary_orders : forall o, sign_test_op o = true ->
  comparison o = false /\ division_op o = false /\ fits_op o = false.
Proof. intros o H. apply sign_ops in H as [-> | ->]; repeat split. Qed.

Lemma other_primitive : forall picks fallback E i args, i <> int_normal_id ->
  sign_orders picks fallback E i args = fallback E i args.
Proof.
  intros * Other.
  unfold sign_orders, binary_dispatch.
  destruct args as [|a [|b [|c [|d [|e [|u tail]]]]]]; try reflexivity.
  all: destruct c as [v|p|[p [g|] [|st path]]]; try reflexivity.
  all: cbn [root path version]; rewrite (proj2 (Pos.eqb_neq _ _) Other); reflexivity.
Qed.
