(* kernel/src/float_terms.cpp run from its source: the type of a float literal
   and of a float primitive is Typing.type_of's (NativeKernelFloatTypes), and
   normalize_float_primitive is Normalize.nfprim. The annotation is passed
   by value before any reordering of the moved operands. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps NativeKernelFloatFold NativeKernelFloatTypes NativeKernelFloatNormal
  NativeKernelFloatNormalUnary NativeKernelFloatNormalConversion NativeKernelFloatNormalTruncation NativeKernelFloatNormalFromInt
  NativeKernelFloatNormalArithmetic NativeKernelFloatNormalCommutative NativeKernelFloatNormalComparison.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Lemma normalize_float_primitive_spec : forall refuse a b o T ts g p N n,
  below n N -> gives N a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives N b (enc_ty T) ->
  ty_fits T -> fits_size (List.length ts) -> every term_fits ts ->
  lookup p N = Some (Cell g (VVec (RClass C_Term) (map enc_of_term ts))) ->
  let after t := exists g', (n <= next t)%nat /\ memory t = update p (Cell g' (VVec (RClass C_Term) [])) N in
  wp (kernel refuse (float_term_function "normalize_float_primitive" 0) [a; b; RMove (at_cell p)])
    (fun t r => after t /\ expects (RClass C_Term) enc_of_term (fun u => term_fits u /\ u = nfprim o T ts) r)
    (fun t e => (if annotation_refused refuse n b T then t = State N (S (S n)) else after t) /\
                only_allocation e) (State N n).
Proof.
  intros refuse a b o T ts. revert refuse a b. change (normalizes o T ts).
  destruct (Nat.eq_dec (List.length ts) (float_arity (fop_number o))) as [L|L]; [|exact (normalize_arity o T ts L)].
  destruct o; destruct ts as [|t0 [|t1 [|t2 ts]]]; cbn in L; try discriminate L.
  all: first [ apply normalize_sub | apply normalize_div | apply normalize_eq | apply normalize_lt | apply normalize_le
             | apply normalize_unord | apply normalize_add | apply normalize_mul | apply normalize_neg | apply normalize_is_nan
             | apply normalize_is_inf | apply normalize_is_finite | apply normalize_signbit | apply normalize_trunc
             | apply normalize_convert | apply normalize_of_int ].
Qed.

Theorem normalize_float_primitive_refines_proof : normalize_float_primitive_refines.
Proof. exact normalize_float_primitive_spec. Qed.

#[export] Hint Resolve float_literal_type_spec float_primitive_type_refines_proof normalize_float_primitive_spec : kernel_specs.
