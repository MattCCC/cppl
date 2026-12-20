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

Lemma implication_spec : forall E a b P Q M n,
  below n M -> gives M a (enc_of_prop P) -> gives M b (enc_of_prop Q) ->
  prop_fits P -> prop_fits Q ->
  pure (kernel E (prop_header "Proposition::implication" 0) [a; b]) M n
    (yields (enc_of_prop (PImp P Q))) only_allocation.
Proof.
  intros E a b P Q M n B A1 A2 H1 H2. enter. unfold pure. fact_run. all: close.
Qed.

Lemma conjunction_spec : forall E a b P Q M n,
  below n M -> gives M a (enc_of_prop P) -> gives M b (enc_of_prop Q) ->
  prop_fits P -> prop_fits Q ->
  pure (kernel E (prop_header "Proposition::conjunction" 0) [a; b]) M n
    (yields (enc_of_prop (PAnd P Q))) only_allocation.
Proof.
  intros E a b P Q M n B A1 A2 H1 H2. enter. unfold pure. fact_run. all: close.
Qed.

Lemma connective_fits : forall c P Q, prop_fits P -> prop_fits Q -> prop_fits (connect_prop c P Q).
Proof. intros []; cbn; auto. Qed.

Theorem construct_connective : forall E c P Q M n,
  below n M -> prop_fits P -> prop_fits Q ->
  checked_run (kernel E (connect_id c) [RVal (enc_of_prop P);RVal (enc_of_prop Q)])
    M n (Some (connect_prop c P Q)) enc_of_prop prop_fits.
Proof.
  intros * B A D. apply from_constructor;[now apply connective_fits|].
  destruct c.
  - exact (implication_spec E (RVal (enc_of_prop P)) (RVal (enc_of_prop Q)) P Q M n B eq_refl eq_refl A D).
  - exact (conjunction_spec E (RVal (enc_of_prop P)) (RVal (enc_of_prop Q)) P Q M n B eq_refl eq_refl A D).
  - exact (disjunction_spec E (RVal (enc_of_prop P)) (RVal (enc_of_prop Q)) P Q M n B eq_refl eq_refl A D).
Qed.

Theorem construct_equality : forall E t T a b M n,
  below n M -> fetch M t = Some (enc_ty T) -> ty_fits T -> term_fits a -> term_fits b ->
  checked_run (kernel E equal_id [RLoc t;RVal (enc_of_term a);RVal (enc_of_term b)])
    M n (Some (PEq T a b)) enc_of_prop prop_fits.
Proof.
  intros * B Get Ty A D. apply from_constructor;[now repeat split|].
  exact (proposition_equality_spec E (RLoc t) (RVal (enc_of_term a)) (RVal (enc_of_term b))
    T a b M n B Get eq_refl eq_refl Ty A D).
Qed.
