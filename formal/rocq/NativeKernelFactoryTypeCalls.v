From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelIntFactTerms NativeKernelFloatFactTerms NativeKernelDepth NativeKernelFactorySupply NativeKernelFactoryLeaves.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma proposition_equality_spec : forall E a b c T x y M n,
  below n M -> gives M a (enc_ty T) -> gives M b (enc_of_term x) ->
  gives M c (enc_of_term y) -> ty_fits T -> term_fits x -> term_fits y ->
  pure (kernel E (prop_header "Proposition::equality" 0) [a;b;c]) M n
    (yields (enc_of_prop (PEq T x y))) only_allocation.
Proof.
  intros E a b c T x y M n B A1 A2 A3 H1 H2 H3. enter. unfold pure. fact_run. all: close.
Qed.

Theorem equality_factory : forall E M n p T x y,
  below n M -> gives M (RLoc p) (enc_ty T) -> ty_fits T -> term_fits x -> term_fits y ->
  factory_units E M n (prop_header "Proposition::equality" 0)
    [RLoc p; RVal (enc_of_term x); RVal (enc_of_term y)]
    (RVal (enc_of_prop (PEq T x y))).
Proof.
  intros * B Read TypeFit Left Right. factory_body.
  all: apply yields_factory; [exact B|]; intros m Size; apply proposition_equality_spec; auto; reflexivity.
Qed.

Lemma proposition_all_spec : forall E a b T P M n,
  below n M -> gives M a (enc_ty T) -> gives M b (enc_of_prop P) ->
  ty_fits T -> prop_fits P ->
  pure (kernel E (prop_header "Proposition::for_all" 0) [a;b]) M n
    (yields (enc_of_prop (PAll T P))) only_allocation.
Proof.
  intros E a b T P M n B A1 A2 H1 H2. enter. unfold pure. fact_run. all: close.
Qed.

Theorem quantifier_factory : forall E M n p T P,
  below n M -> gives M (RLoc p) (enc_ty T) -> ty_fits T -> prop_fits P ->
  factory_units E M n (prop_header "Proposition::for_all" 0)
    [RLoc p; RVal (enc_of_prop P)] (RVal (enc_of_prop (PAll T P))).
Proof.
  intros * B Read TypeFit Fit. factory_body.
  all: apply yields_factory; [exact B|]; intros m Size; apply proposition_all_spec; auto; reflexivity.
Qed.
