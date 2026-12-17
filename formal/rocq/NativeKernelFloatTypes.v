(* kernel/src/float_terms.cpp: the type of a float literal and of a float
   primitive is Typing.type_of's. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require FloatRound FloatEncode FloatOps FloatKernel.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelTerms NativeKernelFactSteps NativeTermOrder NativeKernelFloatValues NativeKernelFloatTermSteps
  NativeKernelFloatOperands NativeKernelFloatBinaryType.
Import ListNotations.
Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/float_terms.cpp" name nth) (only parsing).

Lemma float_literal_type_spec : float_literal_type_refines.
Proof.
  intros refuse a F b M n B A Fb Wb.
  destruct F as [|[|F]].
  3: destruct a as [va|qa|qa]; cbn [gives] in A; [subst va | | contradiction];
     enter; inline (here "fail" 0); unfold pure; term_run; failed.
  all: [> change (Z.of_nat 0) with (Z.of_nat (fmt_number Binary32)) in A
       | change (Z.of_nat 1) with (Z.of_nat (fmt_number Binary64)) in A].
  all: destruct a as [va|qa|qa]; cbn [gives] in A; [subst va | | contradiction].
  all: enter; inline (here "fail" 0); inline (type_header "Type::floating" 0); unfold pure; term_run.
  all: try failed.
  all: leave; left; match goal with |- context [fmt_number ?G] => exists (TFloat G) end;
    split; [reflexivity|]; split; [exact Logic.I|].
  all: eexists; split; [reflexivity|]; intros sig G; cbn [type_of]; unfold decided in *;
    match goal with |- context [FloatEncode.canonicalb ?f ?x] => replace (FloatEncode.canonicalb f x) with true by assumption end;
    reflexivity.
Qed.

Lemma primitive_typed_none : forall o A, primitive_typed o A [].
Proof. intros o A. primitive_proof A. Qed.
Lemma primitive_typed_one : forall o A U0, primitive_typed o A [U0].
Proof. intros o A U0. primitive_proof A. Qed.
Lemma primitive_typed_more : forall o A U0 U1 U2 Us, primitive_typed o A (U0 :: U1 :: U2 :: Us).
Proof. intros o A U0 U1 U2 Us. primitive_proof A. Qed.

Theorem float_literal_type_refines_proof : float_literal_type_refines.
Proof. exact float_literal_type_spec. Qed.
Theorem float_primitive_type_refines_proof : float_primitive_type_refines.
Proof.
  intros refuse a b c o A Us. revert refuse a b c. change (primitive_typed o A Us).
  destruct Us as [|U0 [|U1 [|U2 Us]]];
    [apply primitive_typed_none | apply primitive_typed_one | apply primitive_typed_two | apply primitive_typed_more].
Qed.
