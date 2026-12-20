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
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Local Open Scope list_scope.
Lemma result_source : forall D R item, In item (subtract_rows D R) ->
  In item R \/ exists c, In (fst item,c) D.
Proof.
  induction D as [|[v z] D IH];intros R item Member.
  - now left.
  - destruct (IH (subtract_row v z R) item Member) as [Hit|[c Hit]].
    + destruct (subtract_row_keys _ _ _ _ Hit) as [Old|Key];[now left|].
      right. exists z. left. now rewrite Key.
    + right. exists c. now right.
Qed.

Lemma search_member : forall R D, first_fault R D = None ->
  forall v c, In (v,c) D -> fits_wide (coeff R v - c).
Proof.
  intros * Clear v c Member. unfold first_fault in Clear.
  pose proof (find_none _ _ Clear (v,c) Member) as Good.
  unfold fails_at in Good. cbn [fst snd] in Good.
  apply wide_in_kind. now apply negb_false_iff in Good.
Qed.

Theorem search_fit : forall R D, increasing R -> increasing D ->
  rows_fit R -> rows_fit D -> first_fault R D = None -> rows_fit (subtract_rows D R).
Proof.
  intros * Left Right Fit Valid Clear.
  unfold rows_fit in *. rewrite every_forall,Forall_forall in *.
  intros [v z] Member.
  destruct (result_source _ _ _ Member) as [Same|[c Hit]];[exact (Fit _ Same)|].
  cbn [fst] in Hit. split;[exact (proj1 (Valid _ Hit))|]. cbn [snd].
  pose proof (coeff_member _ v z (increasing_subtract_rows D R Left) Member) as Value.
  rewrite coeff_subtract_rows,(coeff_member _ _ _ Right Hit) in Value.
  rewrite <- Value. exact (search_member _ _ Clear _ _ Hit).
Qed.

Theorem fits_iff_search : forall R D, increasing R -> increasing D ->
  rows_fit R -> rows_fit D ->
  (rows_fit (subtract_rows D R) <-> first_fault R D = None).
Proof.
  intros * Left Right Fit Valid.
  exact (conj (fit_search _ _ Left Right) (search_fit _ _ Left Right Fit Valid)).
Qed.

Lemma search_cut : forall R D item, first_fault R D = Some item ->
  exists i, nth_error D i = Some item /\ first_fault R (firstn i D) = None /\
    fails_at R item = true.
Proof.
  intros R D. induction D as [|a D IH];intros item Found;[discriminate|].
  unfold first_fault in Found. cbn [List.find] in Found.
  destruct (fails_at R a) eqn:Bad.
  - injection Found as <-. exists 0. exact (conj eq_refl (conj eq_refl Bad)).
  - destruct (IH _ Found) as (i & At & Earlier & Fail).
    exists (S i). split;[exact At|]. split;[|exact Fail].
    unfold first_fault. cbn [firstn List.find]. now rewrite Bad.
Qed.

Theorem search_rejection : forall R D v c,
  increasing R -> increasing D -> rows_fit R -> rows_fit D ->
  first_fault R D = Some (v,c) -> exists i, rejected_row R D i v c.
Proof.
  intros * Left Right Fit Valid Found.
  destruct (search_cut _ _ _ Found) as (i & At & Earlier & Fail).
  exists i. split;[exact At|]. split.
  - exact (search_fit _ _ Left (ordered_donor_prefix D i Right) Fit
      (every_firstn _ _ i D Valid) Earlier).
  - rewrite coeff_subtract_rows,(unused_donor_key _ _ _ _ Right At),Z.sub_0_r.
    unfold fails_at in Fail. cbn [fst snd] in Fail. now apply negb_true_iff in Fail.
Qed.

Theorem row_fault_iff : forall R D, increasing R -> increasing D ->
  rows_fit R -> rows_fit D ->
  (row_fault R D <-> ~ rows_fit (subtract_rows D R)).
Proof.
  intros * Left Right Fit Valid. split;[exact (fault_excludes_rows _ _ Left Right)|].
  intros Bad. destruct (first_fault R D) as [[v c]|] eqn:Found.
  - destruct (search_rejection _ _ _ _ Left Right Fit Valid Found) as [i Reject].
    exists i,v,c. exact Reject.
  - exfalso. exact (Bad (search_fit _ _ Left Right Fit Valid Found)).
Qed.
