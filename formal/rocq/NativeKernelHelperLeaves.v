From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection NativeCxxOperandPair
  NativeKernelFloatBindings NativeKernelFloatTermsOrder NativeKernelFloatTestsOrder
  NativeKernelIntegerBindings NativeKernelQuotientOrder NativeKernelPredicateHelpers
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks NativeKernelNestedQuantifiers
  NativeKernelNestedRelations NativeKernelNestedPredicates NativeKernelNestedQuotient
  NativeKernelNestedMono0 NativeKernelNestedMono1 NativeKernelNestedMono2
  NativeKernelConversionOrder NativeKernelIntFacts NativeKernelIntTableOrder
  NativeKernelNestedTables NativeKernelNestedResults.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

(* A leaf keeps the captured dispatch. Prove that replacing every
   selected target by undefined inside it is definitionally inert.
   Thus a helper cannot be treated as a leaf after a nested call
   to another selected helper is added. *)
Definition terminal {i n} {h : helper i n} (f : linked h) : Prop :=
  children f = [] /\ assembled f = helper_call h.

Abbreviation checked_leaf h :=
  (terminal (ltac:(link_to (@nil route)) : linked h)) (only parsing).

Theorem float_leaves :
  checked_leaf float_all1_body /\ checked_leaf float_implies_body /\
  checked_leaf float_is0_body /\ checked_leaf float_is1_body /\
  checked_leaf float_f1_body /\ checked_leaf float_f2_body.
Proof. repeat split; reflexivity. Qed.

Theorem int_leaves :
  checked_leaf int_all2_body /\ checked_leaf int_implies_body /\
  checked_leaf int_is0_body /\ checked_leaf int_is1_body.
Proof. repeat split; reflexivity. Qed.
