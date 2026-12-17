(* kernel/src/int_facts.cpp: the functions its rows are built from, run from
   their source. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Abbreviation ints name nth := ltac:(function_number "kernel/src/int_facts.cpp" name nth) (only parsing).
Lemma int_var_spec : forall refuse a k i M n,
  below n M -> gives M a (VInt k (Z.of_nat i)) -> fits_index i ->
  pure (kernel refuse (ints "var" 0) [a]) M n (yields (enc_of_term (Var i))) only_allocation.
Proof. intros refuse a k i M n B A I. numerals. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma int_p2_spec : forall refuse a b c d o w s x y M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat (op_number o))) -> gives M (RLoc b) (V_int w s) ->
  gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> fits_width w -> term_fits x -> term_fits y ->
  pure (kernel refuse (ints "p2" 0) [a; RLoc b; c; d]) M n (yields (enc_of_term (Prim o w s [x; y]))) only_allocation.
Proof. intros refuse a b c d o w s x y M n B A1 A2 A3 A4 W X Y. references. numerals. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma int_is1_spec : forall refuse a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse (ints "is1" 0) [a]) M n (yields (enc_of_prop (IntFacts.is1 t))) only_allocation.
Proof. intros refuse a t M n B A T. enter. inline_terms. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma int_is0_spec : forall refuse a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse (ints "is0" 0) [a]) M n (yields (enc_of_prop (IntFacts.is0 t))) only_allocation.
Proof. intros refuse a t M n B A T. enter. inline_terms. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma int_implies_spec : forall refuse a b P Q M n,
  below n M -> gives M a (enc_of_prop P) -> gives M b (enc_of_prop Q) -> prop_fits P -> prop_fits Q ->
  pure (kernel refuse (ints "implies" 0) [a; b]) M n (yields (enc_of_prop (PImp P Q))) only_allocation.
Proof. intros refuse a b P Q M n B A1 A2 H1 H2. enter. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma int_all2_spec : forall refuse a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (kernel refuse (ints "all2" 0) [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) P)))) only_allocation.
Proof. intros refuse a b w s P M n B A1 A2 W H. references. numerals. enter. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma int_all3_spec : forall refuse a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (kernel refuse (ints "all3" 0) [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s) P))))) only_allocation.
Proof.
  intros refuse a b w s P M n B A1 A2 W H. references. numerals. enter. inline_props. inline (ints "all2" 0).
  unfold pure. fact_run. all: close.
Qed.
#[export] Hint Resolve int_var_spec int_p2_spec int_is1_spec int_is0_spec int_implies_spec int_all2_spec int_all3_spec
  : kernel_specs.

Lemma quotient_product_fits_spec : forall refuse a b w s P M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop P) -> fits_width w -> prop_fits P ->
  pure (kernel refuse (ints "quotient_product_fits" 0) [RLoc a; b]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s)
       (PImp P (IntFacts.is1 (Prim MulFits w s [Prim OQuot w s [Var 1; Var 0]; Var 0]))))))) only_allocation.
Proof.
  intros refuse a b w s P M n B A1 A2 W H. references. numerals. enter. inline_props. inline (ints "implies" 0). inline (ints "all2" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
Lemma toward_zero_spec : forall refuse a b c w s S T M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop S) -> gives M c (enc_of_prop T) ->
  fits_width w -> prop_fits S -> prop_fits T ->
  pure (kernel refuse (ints "toward_zero" 0) [RLoc a; b; c]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s)
       (PImp S (PImp T (PImp (IntFacts.is1 (Prim MulFits w s [Var 1; Var 0])) (IntFacts.is1 (Prim MulFits w s [Var 2; Var 0])))))))))) only_allocation.
Proof.
  intros refuse a b c w s S T M n B A1 A2 A3 W H1 H2. references. numerals. enter. inline_props.
  inline (ints "implies" 0). inline (ints "all2" 0). inline (ints "all3" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
Lemma antitone_spec : forall refuse a b c d w s S x y M n,
  below n M -> gives M (RLoc a) (V_int w s) -> gives M b (enc_of_prop S) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> fits_width w -> prop_fits S -> term_fits x -> term_fits y ->
  pure (kernel refuse (ints "antitone" 0) [RLoc a; b; c; d]) M n
    (yields (enc_of_prop (PAll (TInt w s) (PAll (TInt w s) (PAll (TInt w s)
       (PImp S (PImp (IntFacts.is1 (Prim OLt w s [Lit w s 0; Var 1])) (PImp (IntFacts.is1 (Prim OLe w s [Var 1; Var 0]))
          (IntFacts.is1 (Prim OLe w s [x; y])))))))))) only_allocation.
Proof.
  intros refuse a b c d w s S x y M n B A1 A2 A3 A4 W H X Y. references. numerals. enter. inline_terms. inline_props.
  inline (ints "p2" 0). inline (ints "is1" 0). inline (ints "implies" 0). inline (ints "all2" 0). inline (ints "all3" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
#[export] Hint Resolve quotient_product_fits_spec toward_zero_spec antitone_spec : kernel_specs.
