(* All primitive normalizations, including invalid widths and operand counts. *)
From Stdlib Require Import List Arith.
From CppL Require Import Syntax Semantics Typing Normalize NativeKernelInterface
  NativeKernelPrimitiveStart NativeKernelPrimitiveMoves NativeKernelPrimitiveSelect
  NativeKernelPrimitiveArithmetic NativeKernelPrimitiveEquality NativeKernelPrimitiveDivision.
Import ListNotations.

Theorem normalize_primitive_refines_proof : normalize_primitive_refines.
Proof.
  enough (Cases : forall o w s ts, primitive_case o w s ts)
    by (intros refuse a b d o w s ts; exact (Cases o w s ts refuse a b d)).
  intros o w s ts. destruct (int_ty_ok w s) eqn:Ok; [|apply unsupported; exact Ok].
  destruct (Nat.eq_dec (List.length ts) (arity o)) as [A | A]; [|apply wrong_arity; exact A].
  destruct o; destruct ts as [|a [|b [|c [|d ts]]]]; cbn [List.length arity] in A; try discriminate.
  all: first [solve [apply primitive_not; exact Ok]
             | solve [apply primitive_convert; exact Ok]
             | solve [apply primitive_select; exact Ok]
             | solve [apply primitive_arithmetic; [exact Ok | cbn; tauto]]
             | solve [apply primitive_fits; [exact Ok | cbn; tauto]]
             | solve [apply primitive_comparisons; [exact Ok | cbn; tauto]]
             | solve [apply primitive_equality; [exact Ok | tauto]]
             | solve [apply primitive_division; [exact Ok | tauto]]].
Qed.
