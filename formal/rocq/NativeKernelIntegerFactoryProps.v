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
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelIndexedRead NativeKernelGuardOrder NativeKernelOrderScope NativeKernelIndexedSites NativeKernelNonMapIndex NativeKernelNonMapOrder NativeKernelSubscriptInventory NativeKernelIndexBindings NativeKernelConditionalReturn NativeKernelRemainingShapes NativeKernelMoveReadOnly NativeKernelMovedPartition NativeKernelFloatLiteralClock NativeKernelConstantTiming NativeKernelExtendedTiming NativeKernelConstantSites NativeKernelExtendedPartition NativeKernelFactorySupply NativeKernelFactorySchedules NativeKernelFactoryLeaves NativeKernelFactoryOutcomes NativeKernelFloatFactoryTypes NativeKernelFloatFactoryCheck NativeKernelFloatFactoryNames NativeKernelFloatFactoryLeaves NativeKernelFloatFactoryTree NativeKernelFloatFactoryStrategy NativeKernelFloatFactorySites NativeKernelFloatFactoryCalls NativeKernelFloatFactoryComplete NativeKernelFloatFactoryResults NativeKernelBuilderGrammar NativeKernelTypedFloatParts NativeKernelTypedFloatBuilder NativeKernelTypedFloatSites NativeKernelRowClasses NativeKernelIntegerFactoryParts NativeKernelIntegerFactoryLiterals NativeKernelIntegerFactoryNames NativeKernelIntegerFactorySteps NativeKernelRowOwners NativeKernelFactoryTypeCalls NativeKernelFactoryDisjunction NativeKernelFactoryRoutes NativeKernelValues NativeKernelTrees NativeKernelTypes NativeKernelFactSteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition both_int w s P := PAll (TInt w s) (PAll (TInt w s) P).
Definition three_int w s P := PAll (TInt w s) (both_int w s P).

Definition product_condition w s P :=
  both_int w s (PImp P (IntFacts.is1 (Prim MulFits w s [Prim OQuot w s [Var 1;Var 0];Var 0]))).

Definition toward_condition w s A B :=
  three_int w s (PImp A (PImp B (PImp (IntFacts.is1 (Prim MulFits w s [Var 1;Var 0]))
    (IntFacts.is1 (Prim MulFits w s [Var 2;Var 0]))))).

Definition antitone_condition w s A x y :=
  three_int w s (PImp A (PImp (IntFacts.is1 (Prim OLt w s [Lit w s 0;Var 1]))
    (PImp (IntFacts.is1 (Prim OLe w s [Var 1;Var 0])) (IntFacts.is1 (Prim OLe w s [x;y]))))).

Inductive proposition_step w s : positive -> list integer_part -> integer_part -> Prop :=
| SetOne : forall x, proposition_step w s (ints "is1" 0) [IntTerm x] (IntProp (IntFacts.is1 x))
| SetZero : forall x, proposition_step w s (ints "is0" 0) [IntTerm x] (IntProp (IntFacts.is0 x))
| Consequence : forall A B, proposition_step w s (ints "implies" 0)
    [IntProp A;IntProp B] (IntProp (PImp A B))
| BindTwo : forall A, proposition_step w s (ints "all2" 0)
    [IntCell;IntProp A] (IntProp (both_int w s A))
| BindThree : forall A, proposition_step w s (ints "all3" 0)
    [IntCell;IntProp A] (IntProp (three_int w s A))
| ProductFits : forall A, proposition_step w s (ints "quotient_product_fits" 0)
    [IntCell;IntProp A] (IntProp (product_condition w s A))
| TowardZero : forall A B, proposition_step w s (ints "toward_zero" 0)
    [IntCell;IntProp A;IntProp B] (IntProp (toward_condition w s A B))
| Antitone : forall A x y, proposition_step w s (ints "antitone" 0)
    [IntCell;IntProp A;IntTerm x;IntTerm y] (IntProp (antitone_condition w s A x y)).

Local Ltac int_inputs :=
  repeat match goal with
    | H : Forall int_fits (_ :: _) |- _ => apply Forall_cons_iff in H; destruct H
    | H : Forall int_fits [] |- _ => clear H
  end; cbn [int_fits] in *.

Lemma proposition_step_fits : forall w s i args v, fits_width w ->
  proposition_step w s i args v -> Forall int_fits args -> int_fits v.
Proof.
  intros * W Step All. destruct Step; int_inputs;
    cbn [both_int three_int product_condition toward_condition antitone_condition
      IntFacts.is1 IntFacts.is0 term_fits prop_fits ty_fits every List.length];
    repeat split; try assumption; try exact I;
    unfold fits_width, fits_index, fits_size, fits_wide; lia.
Qed.

Theorem proposition_step_valid : forall E M n p q w s i args v,
  below n M -> gives M (RLoc p) (V_int w s) -> fits_width w ->
  proposition_step w s i args v -> Forall int_fits args ->
  factory E M n i (map (int_result p q) args) (int_result p q v).
Proof.
  intros * B Read Width Step All. destruct Step; int_inputs; cbn [map int_result];
    (apply yields_factory; [exact B|intros m Bound]).
  - eapply int_is1_spec; eauto; reflexivity.
  - eapply int_is0_spec; eauto; reflexivity.
  - eapply int_implies_spec; eauto; reflexivity.
  - eapply int_all2_spec; eauto; reflexivity.
  - eapply int_all3_spec; eauto; reflexivity.
  - eapply quotient_product_fits_spec; eauto; reflexivity.
  - eapply toward_zero_spec; eauto; reflexivity.
  - eapply antitone_spec; eauto; reflexivity.
Qed.
