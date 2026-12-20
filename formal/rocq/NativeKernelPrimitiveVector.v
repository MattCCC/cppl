From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelIntFactTerms NativeKernelFloatFactTerms NativeKernelDepth NativeKernelFactorySupply NativeKernelFactoryLeaves
  NativeKernelPredicateSites NativeKernelFactoryTypeCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

From CppL Require NativeKernelLinear.

Theorem primitive_vector : NativeKernelLinear.primitive_term_refines.
Proof.
  intros E a b c o w s ts M j B A1 A2 A3 W Size Terms.
  enter. unfold pure. fact_run.
  all: try close. all: leave; unfold yields; rewrite enc_term_prim; reflexivity.
Qed.
