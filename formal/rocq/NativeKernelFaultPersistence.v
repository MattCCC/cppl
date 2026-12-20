From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation Sorting.Sorted.
From CppL Require Import Syntax Semantics Normalize Certificate Linear NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeCxxMaps NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelLinearState.
From CppL Require Import NativeKernelLinear NativeKernelSubtractDiagnostic
  NativeKernelSubtractAgreement NativeKernelSubtractDecision.
From CppL Require Import NativeKernelRowFault.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.
Local Open Scope exec_scope.


Local Open Scope list_scope.
(* A donor with strictly increasing keys cannot repair an overflow
   by a later update to the same coefficient. *)
Lemma unused_donor_key : forall D i v c, increasing D -> nth_error D i = Some (v,c) ->
  coeff (firstn i D) v = 0%Z.
Proof.
  induction D as [|[k z] D IH];intros [|i] v c Inc Hit;try discriminate.
  - apply coeff_nil.
  - apply StronglySorted_inv in Inc as [Tail Above]. cbn [nth_error] in Hit.
    apply Forall_forall with (x := (v,c)) in Above;[|exact (nth_error_In _ _ Hit)].
    cbn [fst] in Above. cbn [firstn]. rewrite coeff_cons. cbn [fst snd].
    rewrite (proj2 (Nat.eqb_neq k v)) by lia.
    rewrite (IH i v c Tail Hit). lia.
Qed.

Lemma donor_prefix_hit : forall (D : list (nat * Z)) i x j,
  nth_error D i = Some x -> i < j -> In x (firstn j D).
Proof.
  induction D as [|a D IH];intros [|i] x [|j] Hit Less;try discriminate;try lia.
  - injection Hit as <-. now left.
  - right. exact (IH i x j Hit ltac:(lia)).
Qed.

Lemma ordered_donor_prefix : forall D j, increasing D -> increasing (firstn j D).
Proof.
  induction D as [|a D IH];intros [|j] Inc;try constructor.
  - exact (IH j (proj1 (StronglySorted_inv Inc))).
  - apply Forall_forall. intros x InX.
    exact (proj1 (Forall_forall _ _) (proj2 (StronglySorted_inv Inc))
      x (in_firstn _ j D x InX)).
Qed.

Theorem rejected_key : forall R D i v c, increasing D -> rejected_row R D i v c ->
  ~ fits_wide (coeff R v - c).
Proof.
  intros * Inc [Hit [_ Bad]] Fits.
  rewrite coeff_subtract_rows,(unused_donor_key _ _ _ _ Inc Hit),Z.sub_0_r in Bad.
  rewrite (proj2 (wide_in_kind _) Fits) in Bad. discriminate.
Qed.

Theorem fault_persists : forall R D i v c, increasing R -> increasing D ->
  rejected_row R D i v c -> forall j, i < j -> ~ rows_fit (subtract_rows (firstn j D) R).
Proof.
  intros * Left Right Bad j Later Fits.
  pose proof (coeff_fits _ v (increasing_subtract_rows (firstn j D) R Left) Fits) as Fine.
  rewrite coeff_subtract_rows,(coeff_member _ v c (ordered_donor_prefix D j Right)
    (donor_prefix_hit D i (v,c) j (proj1 Bad) Later)) in Fine.
  exact (rejected_key _ _ _ _ _ Right Bad Fine).
Qed.

Theorem fault_excludes_rows : forall R D, increasing R -> increasing D ->
  row_fault R D -> ~ rows_fit (subtract_rows D R).
Proof.
  intros * Left Right (i & v & c & Bad).
  assert (Less : i < length D) by (apply nth_error_Some;rewrite (proj1 Bad);discriminate).
  pose proof (fault_persists _ _ _ _ _ Left Right Bad _ Less) as No.
  now rewrite firstn_all in No.
Qed.

Theorem fault_unique : forall R D i v c j w z, increasing R -> increasing D ->
  rejected_row R D i v c -> rejected_row R D j w z -> i = j /\ v = w /\ c = z.
Proof.
  intros * Left Right First Second. destruct (Nat.lt_trichotomy i j) as [Less|[Eq|More]].
  - exfalso. exact (fault_persists _ _ _ _ _ Left Right First _ Less (proj1 (proj2 Second))).
  - subst j. pose proof (proj1 First) as A. pose proof (proj1 Second) as B.
    rewrite A in B. injection B as -> ->. auto.
  - exfalso. exact (fault_persists _ _ _ _ _ Left Right Second _ More (proj1 (proj2 First))).
Qed.
