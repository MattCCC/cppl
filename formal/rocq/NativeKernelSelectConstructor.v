From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelIntFactTerms NativeKernelFloatFactTerms NativeKernelDepth NativeKernelFactorySupply NativeKernelFactoryLeaves NativeKernelFactoryDisjunction NativeKernelFactoryTypeCalls NativeKernelQuantifiedConstructors NativeKernelConnectiveSites NativeKernelCheckedChain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Definition select_operation := VEnum E_PrimOp 8.
Definition select_init c t f := VInit [enc_term c;enc_term t;enc_term f].

Theorem select_constructor : forall E a b w s c t f M n,
  below n M -> gives M a select_operation -> gives M b (enc_int w s) ->
  fits_type (RawInt w s) -> fits_term c -> fits_term t -> fits_term f ->
  pure (kernel E (term_header "Term::primitive" 0) [a;b;RVal (select_init c t f)]) M n
    (yields (enc_term (NPrim 8 w s [c;t;f]))) only_allocation.
Proof.
  unfold select_operation,select_init.
  intros E a b w s c t f M n B A1 A2 H1 H2 H3 H4.
  enter. unfold pure. fact_run. all: close.
Qed.

Lemma select_prepared : forall E a b w s c t f M n,
  below n M -> gives M a select_operation -> gives M b (enc_int w s) ->
  fits_type (RawInt w s) -> fits_term c -> fits_term t -> fits_term f ->
  pure (kernel E (term_header "Term::primitive" 0) [a;b;RVal (VVec (RClass C_Term) [enc_term c;enc_term t;enc_term f])]) M n
    (yields (enc_term (NPrim 8 w s [c;t;f]))) only_allocation.
Proof.
  unfold select_operation.
  intros E a b w s c t f M n B A1 A2 H1 H2 H3 H4.
  enter. unfold pure. fact_run. all: close.
Qed.
