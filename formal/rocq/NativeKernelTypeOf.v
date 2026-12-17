(* type_of of context.cpp for every argument its parameters take: locals given
   as a span, as a vector the caller names, or as a temporary vector, which is
   an object of the call. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing NativeExecution NativeTypeAdmission NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface
  NativeKernelTypes NativeKernelDescriptions NativeKernelContext NativeKernelPrimitiveTypes.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Section Typing.
Hypothesis float_literal_type_ok : float_literal_type_refines.
Hypothesis float_primitive_type_ok : float_primitive_type_refines.

#[local] Hint Resolve type_of_impl_rule : kernel_specs.
#[local] Hint Resolve float_literal_type_ok float_primitive_type_ok : core.

Theorem type_of_holds : type_of_refines.
Proof. exact (type_of_refined float_literal_type_ok float_primitive_type_ok). Qed.
End Typing.
