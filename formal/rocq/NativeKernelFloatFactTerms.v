(* kernel/src/float_facts.cpp: the functions its rows are built from, run from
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

Abbreviation floats name nth := ltac:(function_number "kernel/src/float_facts.cpp" name nth) (only parsing).

Lemma float_var_spec : forall refuse a k i M n,
  below n M -> gives M a (VInt k (Z.of_nat i)) -> fits_index i ->
  pure (kernel refuse (floats "var" 0) [a]) M n (yields (enc_of_term (Var i))) only_allocation.
Proof. intros refuse a k i M n B A I. numerals. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma float_f1_spec : forall refuse a b c o F x M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  gives M c (enc_of_term x) -> term_fits x ->
  pure (kernel refuse (floats "f1" 0) [a; b; c]) M n (yields (enc_of_term (FloatFacts.f1 o F x))) only_allocation.
Proof. intros refuse a b c o F x M n B A1 A2 A3 X. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma float_f2_spec : forall refuse a b c d o F x y M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "f2" 0) [a; b; c; d]) M n (yields (enc_of_term (FloatFacts.f2 o F x y))) only_allocation.
Proof. intros refuse a b c d o F x y M n B A1 A2 A3 A4 X Y. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma float_is1_spec : forall refuse a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse (floats "is1" 0) [a]) M n (yields (enc_of_prop (FloatFacts.is1 t))) only_allocation.
Proof. intros refuse a t M n B A T. enter. inline_terms. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma float_is0_spec : forall refuse a t M n,
  below n M -> gives M a (enc_of_term t) -> term_fits t ->
  pure (kernel refuse (floats "is0" 0) [a]) M n (yields (enc_of_prop (FloatFacts.is0 t))) only_allocation.
Proof. intros refuse a t M n B A T. enter. inline_terms. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma float_implies_spec : forall refuse a b P Q M n,
  below n M -> gives M a (enc_of_prop P) -> gives M b (enc_of_prop Q) -> prop_fits P -> prop_fits Q ->
  pure (kernel refuse (floats "implies" 0) [a; b]) M n (yields (enc_of_prop (PImp P Q))) only_allocation.
Proof. intros refuse a b P Q M n B A1 A2 H1 H2. enter. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma float_all1_spec : forall refuse a b F P M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_prop P) -> prop_fits P ->
  pure (kernel refuse (floats "all1" 0) [a; b]) M n (yields (enc_of_prop (FloatFacts.all1 F P))) only_allocation.
Proof. intros refuse a b F P M n B A1 A2 H. enter. inline_terms. inline_props. unfold pure. fact_run. all: close. Qed.
Lemma float_all2_spec : forall refuse a b F P M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_prop P) -> prop_fits P ->
  pure (kernel refuse (floats "all2" 0) [a; b]) M n (yields (enc_of_prop (FloatFacts.all2 F P))) only_allocation.
Proof.
  intros refuse a b F P M n B A1 A2 H. enter. inline_terms. inline_props. inline (floats "all1" 0).
  unfold pure. fact_run. all: close.
Qed.
Lemma float_all3_spec : forall refuse a b F P M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_prop P) -> prop_fits P ->
  pure (kernel refuse (floats "all3" 0) [a; b]) M n (yields (enc_of_prop (FloatFacts.all3 F P))) only_allocation.
Proof.
  intros refuse a b F P M n B A1 A2 H. enter. inline_terms. inline_props. inline (floats "all1" 0). inline (floats "all2" 0).
  unfold pure. fact_run. all: close.
Qed.
#[export] Hint Resolve float_var_spec float_f1_spec float_f2_spec float_is1_spec float_is0_spec float_implies_spec
  float_all1_spec float_all2_spec float_all3_spec : kernel_specs.

Lemma float_fin_spec : forall refuse a b F x M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> term_fits x ->
  pure (kernel refuse (floats "fin" 0) [a; b]) M n (yields (enc_of_prop (FloatFacts.fin F x))) only_allocation.
Proof.
  intros refuse a b F x M n B A1 A2 X. enter. inline_terms. inline_props. inline (floats "f1" 0). inline (floats "is1" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
Lemma float_fle_spec : forall refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> gives M c (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "fle" 0) [a; b; c]) M n (yields (enc_of_prop (FloatFacts.fle F x y))) only_allocation.
Proof.
  intros refuse a b c F x y M n B A1 A2 A3 X Y. enter. inline_terms. inline_props. inline (floats "f2" 0). inline (floats "is1" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
Lemma float_flt_spec : forall refuse a b c F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M b (enc_of_term x) -> gives M c (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "flt" 0) [a; b; c]) M n (yields (enc_of_prop (FloatFacts.flt F x y))) only_allocation.
Proof.
  intros refuse a b c F x y M n B A1 A2 A3 X Y. enter. inline_terms. inline_props. inline (floats "f2" 0). inline (floats "is1" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
#[export] Hint Resolve float_fin_spec float_fle_spec float_flt_spec : kernel_specs.

(* The encodings of +0, -0 and 1, and the precision. *)
Ltac format_close F := leave; unfold yields; destruct F; cbn [fmt_number] in *; first [reflexivity | exfalso; lia].
Lemma float_zero_spec : forall refuse a F M n,
  below n M -> gives M a (V_fmt F) ->
  pure (kernel refuse (floats "zero" 0) [a]) M n (yields (enc_of_term (FLit F 0))) only_allocation.
Proof. intros refuse a F M n B A. enter. inline_terms. unfold pure. fact_run. all: close. Qed.
Lemma float_negative_zero_spec : forall refuse a F M n,
  below n M -> gives M a (V_fmt F) ->
  pure (kernel refuse (floats "negative_zero" 0) [a]) M n (yields (enc_of_term (FLit F (nzero_bits F)))) only_allocation.
Proof. intros refuse a F M n B A. enter. inline_terms. unfold pure. fact_run. all: format_close F. Qed.
Lemma float_one_spec : forall refuse a F M n,
  below n M -> gives M a (V_fmt F) ->
  pure (kernel refuse (floats "one" 0) [a]) M n (yields (enc_of_term (FLit F (one_bits F)))) only_allocation.
Proof. intros refuse a F M n B A. enter. inline_terms. unfold pure. fact_run. all: format_close F. Qed.
Lemma float_precision_spec : forall refuse a F M n,
  below n M -> gives M a (V_fmt F) ->
  pure (kernel refuse (floats "precision" 0) [a]) M n (yields (VInt (KU 16) (Z.of_nat (prec_nat F)))) only_allocation.
Proof. intros refuse a F M n B A. enter. unfold pure. fact_run. all: format_close F. Qed.
#[export] Hint Resolve float_zero_spec float_negative_zero_spec float_one_spec float_precision_spec : kernel_specs.

(* mono, for its zero, one and two premises: the list is braced at each call. *)
Ltac mono_proof :=
  enter; inline_terms; inline_props; inline (floats "implies" 0); inline (floats "fle" 0); inline (floats "f2" 0);
  inline (floats "is1" 0); inline (floats "all1" 0); inline (floats "all2" 0); inline (floats "all3" 0);
  named_consts; unfold pure; fact_run; close.
Lemma float_mono0_spec : forall refuse a c d F x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) -> gives M d (enc_of_term y) -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "mono" 0) [a; RVal (VInit []); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [] x y))) only_allocation.
Proof. intros refuse a c d F x y M n B A1 A3 A4 X Y. mono_proof. Qed.
Lemma float_mono1_spec : forall refuse a c d F P x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "mono" 0) [a; RVal (VInit [enc_of_prop P]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P] x y))) only_allocation.
Proof. intros refuse a c d F P x y M n B A1 A3 A4 H X Y. mono_proof. Qed.
Lemma float_mono2_spec : forall refuse a c d F P Q x y M n,
  below n M -> gives M a (V_fmt F) -> gives M c (enc_of_term x) ->
  gives M d (enc_of_term y) -> prop_fits P -> prop_fits Q -> term_fits x -> term_fits y ->
  pure (kernel refuse (floats "mono" 0) [a; RVal (VInit [enc_of_prop P; enc_of_prop Q]); c; d]) M n
    (yields (enc_of_prop (FloatFacts.mono F [P; Q] x y))) only_allocation.
Proof. intros refuse a c d F P Q x y M n B A1 A3 A4 H1 H2 X Y. mono_proof. Qed.
#[export] Hint Resolve float_mono0_spec float_mono1_spec float_mono2_spec : kernel_specs.


Lemma negation_keeps_spec : forall refuse a b o F M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  pure (kernel refuse (floats "negation_keeps" 0) [a; b]) M n
    (yields (enc_of_prop (FloatFacts.all1 F (PEq u1 (FloatFacts.f1 o F (FloatFacts.f1 FNeg F (Var 0))) (FloatFacts.f1 o F (Var 0))))))
    only_allocation.
Proof.
  intros refuse a b o F M n B A1 A2. enter. inline_terms. inline_props. inline (floats "all1" 0).
  named_consts. unfold pure. fact_run. all: close.
Qed.
Lemma nan_operand_spec : forall refuse a b c o F k i M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) -> gives M c (VInt k (Z.of_nat i)) ->
  fits_index i ->
  pure (kernel refuse (floats "nan_operand" 0) [a; b; c]) M n
    (yields (enc_of_prop (FloatFacts.all2 F (PImp (FloatFacts.is1 (FloatFacts.f1 IsNan F (Var i)))
       (FloatFacts.is1 (FloatFacts.f1 IsNan F (FloatFacts.f2 o F (Var 1) (Var 0)))))))) only_allocation.
Proof. intros refuse a b c o F k i M n B A1 A2 A3 I. numerals. enter. named_consts. unfold pure. fact_run. all: close. Qed.
Lemma finite_not_nan_spec : forall refuse a b o F M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat (fop_number o))) -> gives M b (V_fmt F) ->
  pure (kernel refuse (floats "finite_not_nan" 0) [a; b]) M n
    (yields (enc_of_prop (FloatFacts.all2 F (PImp (FloatFacts.is1 (FloatFacts.f1 IsFinite F (Var 1)))
       (PImp (FloatFacts.is1 (FloatFacts.f1 IsFinite F (Var 0)))
          (FloatFacts.is0 (FloatFacts.f1 IsNan F (FloatFacts.f2 o F (Var 1) (Var 0))))))))) only_allocation.
Proof. intros refuse a b o F M n B A1 A2. enter. named_consts. unfold pure. fact_run. all: close. Qed.
#[export] Hint Resolve negation_keeps_spec nan_operand_spec finite_not_nan_spec : kernel_specs.
