From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState.
From CppL Require Import NativeKernelLinear NativeKernelSubtractDiagnostic
  NativeKernelSubtractAgreement NativeKernelSubtractDecision.
From CppL Require Import NativeKernelRowFault.
From CppL Require Import NativeKernelFaultPersistence.
From CppL Require Import NativeKernelFirstFault.
From CppL Require Import NativeKernelFaultDecision.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Local Open Scope list_scope.
Definition predict_site R D x y : option overflow_site :=
  match first_fault R D with
  | Some _ => Some Coefficient
  | None => if in_kind (KI 128) (x-y) then None else Some Constant
  end.

Definition predict_answer R D x y :=
  match predict_site R D x y with
  | None => expression_success (enc_expression (subtract_rows D R) (x-y))
  | Some site => rejection site
  end.

Theorem diagnose_coefficient : forall R D x y, increasing R -> increasing D ->
  rows_fit R -> rows_fit D ->
  (predict_site R D x y = Some Coefficient <-> ~ rows_fit (subtract_rows D R)).
Proof.
  intros * Left Right Fit Valid. unfold predict_site.
  rewrite (fits_iff_search R D Left Right Fit Valid).
  destruct (first_fault R D);[intuition congruence|].
  destruct (in_kind (KI 128) (x-y));intuition congruence.
Qed.

Theorem diagnose_constant : forall R D x y, increasing R -> increasing D ->
  rows_fit R -> rows_fit D ->
  (predict_site R D x y = Some Constant <->
   rows_fit (subtract_rows D R) /\ ~ fits_wide (x-y)).
Proof.
  intros * Left Right Fit Valid. unfold predict_site.
  rewrite (fits_iff_search R D Left Right Fit Valid),<- wide_in_kind.
  destruct (first_fault R D),(in_kind (KI 128) (x-y));intuition congruence.
Qed.

Theorem diagnose_success : forall R D x y, increasing R -> increasing D ->
  rows_fit R -> rows_fit D ->
  (predict_site R D x y = None <-> difference_fits R D x y).
Proof.
  intros * Left Right Fit Valid. unfold predict_site,difference_fits.
  rewrite (fits_iff_search R D Left Right Fit Valid),<- wide_in_kind.
  destruct (first_fault R D),(in_kind (KI 128) (x-y));intuition congruence.
Qed.

Theorem predicted_answer_exact : forall R D x y r, increasing R -> increasing D ->
  precise_answer R D x y r -> r = predict_answer R D x y.
Proof.
  intros * Left Right Answer. unfold predict_answer,predict_site.
  destruct Answer as [[Eq [_ [Fit Wide]]]|[[Eq Fault]|[Eq [Fit Fail]]]].
  - rewrite (fit_search _ _ Left Right Fit),(proj2 (wide_in_kind _) Wide). exact Eq.
  - destruct (fault_search _ _ Left Right Fault) as (i & v & c & Found & _).
    rewrite Found. exact Eq.
  - rewrite (fit_search _ _ Left Right Fit),Fail. exact Eq.
Qed.

Theorem prediction_realizes_answer : forall R D x y, increasing R -> increasing D ->
  rows_fit R -> rows_fit D -> precise_answer R D x y (predict_answer R D x y).
Proof.
  intros * Left Right Fit Valid. unfold predict_answer.
  destruct (predict_site R D x y) as [[|]|] eqn:Site.
  - right. left. split;[reflexivity|]. apply (proj2 (row_fault_iff _ _ Left Right Fit Valid)).
    exact (proj1 (diagnose_coefficient _ _ _ _ Left Right Fit Valid) Site).
  - right. right. split;[reflexivity|].
    destruct (proj1 (diagnose_constant _ _ _ _ Left Right Fit Valid) Site) as [Good No].
    split;[exact Good|]. destruct (in_kind (KI 128) (x-y)) eqn:Wide;[|reflexivity].
    exfalso. exact (No (proj1 (wide_in_kind _) Wide)).
  - left. split;[reflexivity|]. split;[exact (increasing_subtract_rows D R Left)|].
    exact (proj1 (diagnose_success _ _ _ _ Left Right Fit Valid) Site).
Qed.

Theorem diagnosis_iff : forall R D x y r, increasing R -> increasing D ->
  rows_fit R -> rows_fit D ->
  (precise_answer R D x y r <-> r = predict_answer R D x y).
Proof.
  intros * Left Right Fit Valid. split;[exact (predicted_answer_exact _ _ _ _ _ Left Right)|].
  intros ->. exact (prediction_realizes_answer _ _ _ _ Left Right Fit Valid).
Qed.
