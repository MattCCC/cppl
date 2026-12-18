From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelFloatFactTerms NativeKernelFloatMonotonicity
  NativeCxxPlatform NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelFloatBasicRows NativeKernelIntFactTerms NativeKernelRowOrder
  NativeCxxSingleAction NativeCxxOperandPositions NativeCxxOperandSplits NativeKernelHelperSelection.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition quotient_product_fits_body : helper (ints "quotient_product_fits" 0) 2 := ltac:(capture_helper).
Definition toward_zero_body : helper (ints "toward_zero" 0) 3 := ltac:(capture_helper).
Definition antitone_body : helper (ints "antitone" 0) 4 := ltac:(capture_helper).

Lemma selected_quotient_product_fits : forall pick refuse a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (helper_call quotient_product_fits_body pick refuse [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s)
       (PImp P (IntFacts.is1 (Prim MulFits w s [Prim OQuot w s [Var 1; Var 0]; Var 0]))))))) only_allocation.
Proof.
  intros pick refuse a b w s P M n B A1 A2 W H. references. numerals. enter_helper. inline_props. inline (ints "implies" 0). inline (ints "all2" 0).
  named_consts. unfold pure. run_helpers. all: close.
Qed.

Lemma selected_toward_zero : forall pick refuse a b c w s S T M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop S) -> gives M c (enc_of_prop T) ->
  fits_width w -> prop_fits S -> prop_fits T ->
  pure (helper_call toward_zero_body pick refuse [RLoc a; b; c]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s)
       (PImp S (PImp T (PImp (IntFacts.is1 (Prim MulFits w s [Var 1; Var 0])) (IntFacts.is1 (Prim MulFits w s [Var 2; Var 0])))))))))) only_allocation.
Proof.
  intros pick refuse a b c w s S T M n B A1 A2 A3 W H1 H2. references. numerals. enter_helper. inline_props.
  inline (ints "implies" 0). inline (ints "all2" 0). inline (ints "all3" 0).
  named_consts. unfold pure. run_helpers. all: close.
Qed.

Lemma selected_antitone : forall pick refuse a b c d w s S x y M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop S) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> fits_width w -> prop_fits S -> term_fits x -> term_fits y ->
  pure (helper_call antitone_body pick refuse [RLoc a; b; c; d]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s)
       (PImp S (PImp (IntFacts.is1 (Prim OLt w s [Lit w s 0; Var 1])) (PImp (IntFacts.is1 (Prim OLe w s [Var 1; Var 0]))
          (IntFacts.is1 (Prim OLe w s [x; y])))))))))) only_allocation.
Proof.
  intros pick refuse a b c d w s S x y M n B A1 A2 A3 A4 W H X Y. references. numerals. enter_helper. inline_terms. inline_props.
  inline (ints "p2" 0). inline (ints "is1" 0). inline (ints "implies" 0). inline (ints "all2" 0). inline (ints "all3" 0).
  named_consts. unfold pure. run_helpers. all: close.
Qed.
