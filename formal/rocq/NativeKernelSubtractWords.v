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
From CppL Require Import NativeKernelPredictDiagnostic NativeKernelSubtractDiagnosticSpec
  NativeWideSubtract NativeKernelSysvEncoding NativeKernelDiagnosticCall NativeKernelDiagnosticText.
Import ListNotations.
Local Open Scope nat_scope.

(* Evaluate OF with the carry from the low half. Donor keys are distinct,
   so the first rejected row can read the original left coefficient. *)
Definition word_fault x y :=
  overflow64 (upper_word x) (upper_word y)
    (borrow64 (lower_word x) (lower_word y) false).

Definition word_site R D x y :=
  match List.find (fun row => word_fault (coeff R (fst row)) (snd row)) D with
  | Some _ => Some Coefficient
  | None => if word_fault x y then Some Constant else None
  end.

Lemma word_fault_exact : forall x y, fits_wide x -> fits_wide y ->
  word_fault x y = negb (in_kind (KI 128) (x-y)).
Proof.
  intros x y X Y. apply wide_in_kind in X,Y.
  pose proof (proj2 (subtract_words _ _ _ _ (lower_word_valid x) (upper_word_valid x X)
    (lower_word_valid y) (upper_word_valid y Y))) as Test.
  rewrite (split_constant _ X),(split_constant _ Y) in Test.
  unfold word_fault. rewrite <- Test. symmetry. apply negb_involutive.
Qed.

Lemma word_site_exact : forall R D x y, increasing R -> rows_fit R -> rows_fit D ->
  fits_wide x -> fits_wide y -> word_site R D x y = predict_site R D x y.
Proof.
  intros R D x y I Fit Valid X Y.
  unfold word_site,predict_site,first_fault,fails_at. rewrite (word_fault_exact _ _ X Y).
  induction D as [|[v c] D IH].
  - cbn [List.find]. now destruct (in_kind (KI 128) (x-y)).
  - destruct Valid as [[_ C] Tail]. cbn [snd] in C. cbn [List.find fails_at fst snd].
    rewrite (word_fault_exact _ _ (coeff_fits _ v I Fit) C).
    destruct (negb (in_kind (KI 128) (coeff R v - c)));[reflexivity|exact (IH Tail)].
Qed.

Definition word_result R D x y r :=
  match word_site R D x y with
  | Some site => r = rejection site /\ text_image site (allocation_bytes site)
  | None => r = expression_success (enc_expression (subtract_rows D R) (x-y)) /\
      increasing (subtract_rows D R) /\ difference_fits R D x y
  end.

Theorem word_subtraction : forall E a b R x D y M n,
  below n M -> gives M a (enc_expression R x) -> gives M b (enc_expression D y) ->
  rows_fit R -> increasing R -> fits_wide x -> rows_fit D -> increasing D -> fits_wide y ->
  pure (builder_subtract E a b) M n (word_result R D x y) only_allocation.
Proof.
  intros * B A C F I X G J Y.
  eapply wp_mono;[exact (subtract_diagnostic_spec E a b R x D y M n B A C F I X G J Y)| |auto].
  intros t r [Same [Later Answer]]. split;[exact Same|]. split;[exact Later|].
  pose proof (predicted_answer_exact _ _ _ _ _ I J Answer) as Eq.
  unfold word_result. rewrite (word_site_exact _ _ _ _ I F G X Y).
  unfold predict_answer in Eq. destruct (predict_site R D x y) as [site|] eqn:Site.
  - exact (conj Eq (text_image_exact site)).
  - split;[exact Eq|]. split;[exact (increasing_subtract_rows D R I)|].
    exact (proj1 (diagnose_success _ _ _ _ I J F G) Site).
Qed.

Lemma word_prediction : forall R D x y r, increasing R -> rows_fit R -> rows_fit D ->
  fits_wide x -> fits_wide y -> word_result R D x y r -> r = predict_answer R D x y.
Proof.
  intros * I F G X Y. unfold word_result,predict_answer.
  rewrite (word_site_exact _ _ _ _ I F G X Y).
  destruct (predict_site R D x y);intros [Eq _];exact Eq.
Qed.

(* Split at the actual call site, before the enclosing member forgets
   the error detail. Keep the overflow site and its byte image together. *)
Ltac split_word_result H Inc Fit Wide :=
  unfold word_result in H;
  lazymatch type of H with
  | context [word_site ?R ?D ?x ?y] =>
    let site := fresh "site" in
    let branch := fresh "branch" in
    let image := fresh "image" in
    destruct (word_site R D x y) as [site|] eqn:branch in H;
    [ unfold rejection,malformed in H; destruct H as [-> image]
    | unfold expression_success in H; destruct H as [-> [Inc [Fit Wide]]] ]
  end.
