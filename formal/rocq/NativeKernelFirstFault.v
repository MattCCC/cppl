From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState.
From CppL Require Import NativeKernelLinear NativeKernelSubtractDiagnostic
  NativeKernelSubtractAgreement NativeKernelSubtractDecision.
From CppL Require Import NativeKernelRowFault.
From CppL Require Import NativeKernelFaultPersistence.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Local Open Scope list_scope.
(* The search need not build the intermediate tables. Each donor key
   occurs once, so testing against the original left coefficient suffices. *)
Definition fails_at R (item : nat * Z) :=
  negb (in_kind (KI 128) (coeff R (fst item) - snd item)).
Definition first_fault R D := List.find (fails_at R) D.

Lemma fails_at_iff : forall R v c, fails_at R (v,c) = true <->
  ~ fits_wide (coeff R v - c).
Proof.
  intros. unfold fails_at. cbn [fst snd]. rewrite negb_true_iff,<- wide_in_kind.
  destruct (in_kind _ _);intuition congruence.
Qed.

Lemma no_bad_member : forall R D, increasing R -> increasing D ->
  rows_fit (subtract_rows D R) -> forall v c, In (v,c) D -> fails_at R (v,c) = false.
Proof.
  intros * Left Right Fit v c Member.
  pose proof (coeff_fits _ v (increasing_subtract_rows D R Left) Fit) as Fine.
  rewrite coeff_subtract_rows,(coeff_member _ v c Right Member) in Fine.
  unfold fails_at. cbn [fst snd]. rewrite (proj2 (wide_in_kind _) Fine). reflexivity.
Qed.

Theorem fit_search : forall R D, increasing R -> increasing D ->
  rows_fit (subtract_rows D R) -> first_fault R D = None.
Proof.
  intros * Left Right Fit. unfold first_fault.
  destruct (List.find _ _) as [[v c]|] eqn:Bad;[|reflexivity].
  apply find_some in Bad as [Member Fail].
  rewrite (no_bad_member _ _ Left Right Fit _ _ Member) in Fail. discriminate.
Qed.

Lemma failed_search_tail : forall R D, first_fault R D = None ->
  forall rest, first_fault R (D ++ rest) = first_fault R rest.
Proof.
  intros R D. unfold first_fault. induction D as [|a D IH];[reflexivity|].
  cbn [List.find app]. destruct (fails_at R a);[discriminate|exact IH].
Qed.

Lemma split_fault_row : forall (D : list (nat * Z)) i x,
  nth_error D i = Some x -> exists tail, D = firstn i D ++ x :: tail.
Proof.
  induction D as [|a D IH];intros [|i] x Get;try discriminate.
  - injection Get as <-. exists D. reflexivity.
  - destruct (IH i x Get) as [tail Eq]. exists tail. cbn [firstn app]. now f_equal.
Qed.

Theorem fault_position : forall R D i v c, increasing R -> increasing D ->
  rejected_row R D i v c -> first_fault R D = Some (v,c).
Proof.
  intros * Left Right Bad.
  pose proof (proj2 (fails_at_iff R v c) (rejected_key _ _ _ _ _ Right Bad)) as Fail.
  pose proof (fit_search _ _ Left (ordered_donor_prefix D i Right) (proj1 (proj2 Bad))) as Good.
  destruct (split_fault_row _ _ _ (proj1 Bad)) as [tail Cut].
  rewrite Cut at 1. rewrite (failed_search_tail _ _ Good).
  unfold first_fault. cbn [List.find]. now rewrite Fail.
Qed.

Theorem fault_search : forall R D, increasing R -> increasing D ->
  row_fault R D -> exists i v c, first_fault R D = Some (v,c) /\
    rejected_row R D i v c /\
    forall j w z, rejected_row R D j w z -> i = j /\ v = w /\ c = z.
Proof.
  intros * Left Right (i & v & c & Bad). exists i,v,c.
  split;[exact (fault_position _ _ _ _ _ Left Right Bad)|].
  split;[exact Bad|]. intros j w z Other. exact (fault_unique _ _ _ _ _ _ _ _ Left Right Bad Other).
Qed.
