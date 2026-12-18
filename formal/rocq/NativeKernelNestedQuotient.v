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
  NativeKernelMonotoneHelpers NativeKernelHelperCoverage NativeKernelHelperLinks NativeKernelNestedQuantifiers.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition link_quotient_product_fits : linked quotient_product_fits_body :=
  ltac:(link_to [leaf int_implies_body; leaf int_is1_body; leaf int_all2_body]).

Lemma nested_quotient_product_fits : forall pick refuse a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (assembled link_quotient_product_fits pick refuse [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s)
       (PImp P (IntFacts.is1 (Prim MulFits w s [Prim OQuot w s [Var 1; Var 0]; Var 0]))))))) only_allocation.
Proof.
  intros pick refuse a b w s P M n B A1 A2 W H. references. numerals. inline_props.
  unfold pure. enter_nested. named_consts. run_nested. all: close.
Qed.

#[export] Hint Resolve nested_quotient_product_fits : kernel_specs.
Optimize Heap.

Definition link_toward_zero : linked toward_zero_body :=
  ltac:(link_to [leaf int_implies_body; leaf int_is1_body; branch link_int_all3]).

Lemma nested_toward_zero : forall pick refuse a b c w s S T M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop S) -> gives M c (enc_of_prop T) ->
  fits_width w -> prop_fits S -> prop_fits T ->
  pure (assembled link_toward_zero pick refuse [RLoc a; b; c]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s)
       (PImp S (PImp T (PImp (IntFacts.is1 (Prim MulFits w s [Var 1; Var 0])) (IntFacts.is1 (Prim MulFits w s [Var 2; Var 0])))))))))) only_allocation.
Proof.
  intros pick refuse a b c w s S T M n B A1 A2 A3 W H1 H2. references. numerals. inline_props.
  unfold pure. enter_nested. named_consts. run_nested. all: close.
Qed.

#[export] Hint Resolve nested_toward_zero : kernel_specs.
Optimize Heap.

Definition link_antitone : linked antitone_body :=
  ltac:(link_to [leaf int_implies_body; leaf int_is1_body; branch link_int_all3]).

Lemma nested_antitone : forall pick refuse a b c d w s S x y M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop S) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> fits_width w -> prop_fits S -> term_fits x -> term_fits y ->
  pure (assembled link_antitone pick refuse [RLoc a; b; c; d]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s)
       (PImp S (PImp (IntFacts.is1 (Prim OLt w s [Lit w s 0; Var 1])) (PImp (IntFacts.is1 (Prim OLe w s [Var 1; Var 0]))
          (IntFacts.is1 (Prim OLe w s [x; y])))))))))) only_allocation.
Proof.
  intros pick refuse a b c d w s S x y M n B A1 A2 A3 A4 W H X Y. references. numerals. inline_terms. inline_props. inline (ints "p2" 0).
  unfold pure. enter_nested. named_consts. run_nested. all: close.
Qed.

#[export] Hint Resolve nested_antitone : kernel_specs.
