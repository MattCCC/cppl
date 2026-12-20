From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts NativeTypeAdmission NativeExecution NativeCxxSyntax
  NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic
  NativeKernelTypes NativeKernelInterface NativeKernelBoxes NativeKernelFactSteps NativeKernelIntFactTerms NativeKernelFloatFactTerms NativeKernelDepth NativeKernelFactorySupply NativeKernelFactoryLeaves NativeKernelFactoryTypeCalls NativeKernelQuantifiedSites NativeKernelQuantifiedCalls NativeKernelCheckedChain.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
#[local] Unset Lia Cache.

Lemma proposition_exists_spec : forall E a b T P M n,
  below n M -> gives M a (enc_ty T) -> gives M b (enc_of_prop P) ->
  ty_fits T -> prop_fits P ->
  pure (kernel E (prop_header "Proposition::exists" 0) [a;b]) M n
    (yields (enc_of_prop (PEx T P))) only_allocation.
Proof.
  intros E a b T P M n B A1 A2 H1 H2. enter. unfold pure. fact_run. all: close.
Qed.

Definition quantified_prop q := match q with UniversalBody => PAll | WitnessBody => PEx end.

Lemma quantified_prop_fits : forall q T P, ty_fits T -> prop_fits P ->
  prop_fits (quantified_prop q T P).
Proof. intros []; cbn; auto. Qed.

Lemma from_constructor : forall m M n P, prop_fits P ->
  pure m M n (yields (enc_of_prop P)) only_allocation ->
  checked_run m M n (Some P) enc_of_prop prop_fits.
Proof.
  intros * Fit Run. eapply wp_pure; [exact Run| |].
  - intros j r Le Eq. split; [reflexivity|]. split;[exact Le|]. exists P. auto.
  - intros j e Le Err. split;[reflexivity|]. split;[exact Le|now left].
Qed.

Theorem construct_quantifier : forall E q a T P M n,
  below n M -> gives M a (enc_ty T) -> ty_fits T -> prop_fits P ->
  checked_run (kernel E (quantify_id q) [a;RVal (enc_of_prop P)])
    M n (Some (quantified_prop q T P)) enc_of_prop prop_fits.
Proof.
  intros * B Get Ty Fit. apply from_constructor; [now apply quantified_prop_fits|].
  destruct q.
  - exact (proposition_all_spec E a (RVal (enc_of_prop P)) T P M n B Get eq_refl Ty Fit).
  - exact (proposition_exists_spec E a (RVal (enc_of_prop P)) T P M n B Get eq_refl Ty Fit).
Qed.
