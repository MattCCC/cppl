From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition minimum_id := ltac:(function_number "kernel/src/types.cpp" "minimum_value" 0).
Definition literal_id := term_header "Term::literal" 0.

Lemma lowest_fits : forall w s, fits_wide (lowest_value w s).
Proof.
  intros. unfold lowest_value,fits_wide. destruct (machine w s && Nat.eqb s 0) eqn:Test;
    [|lia]. apply andb_true_iff in Test as [Mach _].
  unfold machine in Mach. apply andb_true_iff in Mach as [Size _].
  unfold int_ok in Size. apply andb_true_iff in Size as [Lo Hi].
  apply Nat.leb_le in Lo. apply Nat.leb_le in Hi.
  assert (Range : (0 < 2 ^ (Z.of_nat w - 1) <= 2 ^ 127)%Z).
  { split; [apply Z.pow_pos_nonneg|apply Z.pow_le_mono_r]; lia. } lia.
Qed.

Lemma minimum_factory : forall E M n p w s, below n M ->
  gives M (RLoc p) (V_int w s) -> fits_width w ->
  factory_units E M n minimum_id [RLoc p] (RVal (V_wide (lowest_value w (sign_number s)))).
Proof.
  intros * B Read W. factory_body.
  all: apply yields_factory; [exact B|]; intros m Size; apply minimum_value_spec; auto; reflexivity.
Qed.

Lemma int_literal_factory : forall E M n p w s k z, below n M ->
  gives M (RLoc p) (V_int w s) -> fits_width w -> fits_wide z ->
  factory_units E M n literal_id [RLoc p; RVal (VInt k z)] (RVal (enc_of_term (Lit w s z))).
Proof.
  intros * B Read W Z. factory_body.
  all: apply yields_factory; [exact B|]; intros m Size; eapply term_literal_spec; eauto; reflexivity.
Qed.

Definition int_minus_one := EUn UNeg (EInt 1 SufNone).

Lemma int_minus_one_valid : forall E sc env M n p q w s,
  let a := IntNumber (KI 32) (-1) in
  int_fits a /\ supply E sc env M n int_minus_one (int_result w s p q a).
Proof.
  intros E sc env M n p q w s a. split; [unfold a; cbn [int_fits]; unfold fits_wide; lia|].
  split; [reflexivity|]. split; [reflexivity|].
  intros m Le. exists (Returned (State M m) (int_result w s p q a)).
  split; [exists 0; intros; reflexivity|]. exact (conj eq_refl (conj (le_n _) eq_refl)).
Qed.

Lemma int_one_valid : forall E sc env M n p q w s,
  let a := IntNumber (KI 32) 1 in
  int_fits a /\ supply E sc env M n (EInt 1 SufNone) (int_result w s p q a).
Proof.
  intros E sc env M n p q w s a. split; [unfold a; cbn [int_fits]; unfold fits_wide; lia|].
  split; [reflexivity|]. split; [reflexivity|].
  intros m Le. exists (Returned (State M m) (int_result w s p q a)).
  split; [exists 0; intros; reflexivity|]. exact (conj eq_refl (conj (le_n _) eq_refl)).
Qed.
