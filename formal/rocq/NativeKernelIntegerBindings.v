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

Definition int_implies_body : helper (ints "implies" 0) 2 := ltac:(capture_helper).
Definition int_is1_body : helper (ints "is1" 0) 1 := ltac:(capture_helper).
Definition int_is0_body : helper (ints "is0" 0) 1 := ltac:(capture_helper).
Definition int_all2_body : helper (ints "all2" 0) 2 := ltac:(capture_helper).
Definition int_all3_body : helper (ints "all3" 0) 2 := ltac:(capture_helper).

Lemma selected_int_implies : forall pick refuse a b P Q M n,
  below n M -> gives M a (enc_of_prop P) -> gives M b (enc_of_prop Q) -> prop_fits P -> prop_fits Q ->
  pure (helper_call int_implies_body pick refuse [a; b]) M n (yields (enc_of_prop (PImp P Q))) only_allocation.
Proof. intros pick refuse a b P Q M n B A1 A2 H1 H2. enter_helper. inline_props. unfold pure. run_helpers. all: close. Qed.

Lemma selected_int_is1 : forall pick refuse a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (helper_call int_is1_body pick refuse [a]) M n (yields (enc_of_prop (IntFacts.is1 t))) only_allocation.
Proof. intros pick refuse a t M n B A T. enter_helper. inline_terms. inline_props. unfold pure. run_helpers. all: close. Qed.

Lemma selected_int_is0 : forall pick refuse a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (helper_call int_is0_body pick refuse [a]) M n (yields (enc_of_prop (IntFacts.is0 t))) only_allocation.
Proof. intros pick refuse a t M n B A T. enter_helper. inline_terms. inline_props. unfold pure. run_helpers. all: close. Qed.

Lemma selected_int_all2 : forall pick refuse a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (helper_call int_all2_body pick refuse [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) P)))) only_allocation.
Proof. intros pick refuse a b w s P M n B A1 A2 W H. references. numerals. enter_helper. inline_props. unfold pure. run_helpers. all: close. Qed.

Lemma selected_int_all3 : forall pick refuse a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (helper_call int_all3_body pick refuse [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s) P))))) only_allocation.
Proof.
  intros pick refuse a b w s P M n B A1 A2 W H. references. numerals. enter_helper. inline_props. inline (ints "all2" 0).
  unfold pure. run_helpers. all: close.
Qed.
