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
  NativeKernelNestedRelations NativeKernelNestedMoves NativeKernelNestedComparisonMove.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition link_mono : linked float_mono_body :=
  ltac:(link_to [leaf float_implies_body; branch link_all3; branch link_fle; branch link_fin]).

Ltac nested_mono_call := first [compare_moved | nested_move_body | nested_move_premise
  | nested_quantify_step | nested_call | enter_nested
  | lazymatch goal with
    | |- wp (selected _ [Operand _ (NativeCxxMachine.ret _) _; _; _] _) _ _ _ => apply insert_first
    end ].

Ltac run_nested_mono :=
  inline_terms; inline_props; unfold pure; enter_nested; named_consts;
  repeat (repeat (mono_argument_using ltac:(nested_mono_call)); try (split_if; try excluded)).

Lemma nested_mono0 : forall pick refuse a c d F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (assembled link_mono pick refuse [a; RVal (VInit []); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [] x y))) only_allocation.
Proof. intros pick refuse a c d F x y M n B A1 A3 A4 X Y.
  run_nested_mono. all: close. Optimize Proof. Qed.

#[export] Hint Resolve nested_mono0 : kernel_specs.
