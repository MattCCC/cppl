From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState.
From CppL Require Import NativeKernelLinear NativeKernelSubtractDiagnostic
  NativeKernelSubtractAgreement NativeKernelSubtractDecision.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.

(* The error retains the failing row and its mathematical prefix.
   A constant failure has a complete, representable term table. *)
Definition rejected_row R D i v c :=
  nth_error D i = Some (v,c) /\
  rows_fit (subtract_rows (firstn i D) R) /\
  in_kind (KI 128) (coeff (subtract_rows (firstn i D) R) v - c) = false.

Definition row_fault R D := exists i v c, rejected_row R D i v c.

Definition precise_answer R D x y r :=
  (r = expression_success (enc_expression (subtract_rows D R) (x-y)) /\
   increasing (subtract_rows D R) /\ difference_fits R D x y) \/
  (r = rejection Coefficient /\ row_fault R D) \/
  (r = rejection Constant /\ rows_fit (subtract_rows D R) /\
   in_kind (KI 128) (x-y) = false).

Lemma found_fault : forall R D i v c old pre,
  nth_error D i = Some (v,c) -> pre = subtract_rows (firstn i D) R ->
  increasing pre -> rows_fit pre ->
  nth_error pre (below_count v pre) = Some (v,old) ->
  in_kind (KI 128) (old-c) = false -> row_fault R D.
Proof.
  intros * At Eq Inc Fit Get Bad. exists i,v,c. unfold rejected_row.
  rewrite <- Eq,(coeff_member _ _ _ Inc (nth_error_In _ _ Get)).
  exact (conj At (conj Fit Bad)).
Qed.

Lemma missing_fault : forall R D i v c pre,
  nth_error D i = Some (v,c) -> pre = subtract_rows (firstn i D) R ->
  rows_fit pre -> has_key v pre = false ->
  in_kind (KI 128) (0-c) = false -> row_fault R D.
Proof.
  intros * At Eq Fit Miss Bad. exists i,v,c. unfold rejected_row.
  rewrite <- Eq,(absent_coeff _ _ Miss). exact (conj At (conj Fit Bad)).
Qed.
