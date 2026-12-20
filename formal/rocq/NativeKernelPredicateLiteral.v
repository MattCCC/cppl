From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface.
From CppL Require Import NativeKernelGuardOrder NativeKernelOrderScope.
From CppL Require Import NativeKernelIndexedRead.
From CppL Require Import NativeKernelConditionalReturn NativeKernelRowOwners
  NativeKernelExtendedPartition NativeKernelMagnitudeSites NativeKernelMagnitudePartition
  NativeKernelStaticMovePartition NativeKernelIntegerFactoryParts NativeKernelPremisePlaces.
From CppL Require Import NativeTypeAdmission NativeKernelOutsideCall NativeKernelLimitsPartition NativeKernelBracedInteger NativeKernelIntegerFactoryNames NativeKernelIntegerFactoryLiterals NativeKernelBoxedField NativeKernelPremiseHeap NativeKernelTypes NativeKernelValues NativeKernelTrees NativeKernelFactSteps NativeKernelFactorySupply NativeKernelFactoryLeaves NativeKernelFactoryTypeCalls NativeKernelRecursiveExits.
From CppL Require Import NativeKernelPredicateSites.
From CppL Require Import NativeKernelPredicateNames.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma named_value_supply : forall E sc env M j e r,
  named_argument E sc env M e r -> moved_names e = [] ->
  supply E sc env M j e r.
Proof.
  intros * [Keep Read] NoMoves. split;[exact Keep|]. split;[exact NoMoves|].
  intros m Le. exists (Returned (State M m) r). split.
  - exists 0. intros. apply Read.
  - exact (conj eq_refl (conj (le_n _) eq_refl)).
Qed.

Definition positive_local env M b :=
  exists a, cell_named env "positive" a /\ fetch M a = Some (VBool b).
Definition bool_digit (b : bool) := if b then 1%Z else 0%Z.

Lemma positive_read : forall E sc env M b, positive_local env M b ->
  named_argument E sc env M positive_choice (RVal (VInt (KI 32) (bool_digit b))).
Proof.
  intros * (a & Cell & Get).
  destruct (named_cell E sc env M "positive" a ltac:(discriminate) Cell) as [_ Eval].
  split;[reflexivity|]. intros d j. unfold positive_choice,fact_arg,argument_role in *.
  cbn [operand_of act] in *. rewrite eval_conditional. unfold chain at 1.
  rewrite Eval. cbv beta iota zeta delta [chain truth read load memory NativeCxxMachine.ret].
  rewrite Get. destruct b;reflexivity.
Qed.

Lemma bool_literal : forall E sc env M j e z, below j M ->
  predicate_scope sc -> assoc "kBoolean" env = None -> fits_wide z ->
  named_argument E sc env M e (RVal (VInt (KI 32) z)) -> moved_names e = [] ->
  supply E sc env M j (bool_lit e) (RVal (enc_of_term (Lit 1 false z))).
Proof.
  intros * B Scope Clear Fit Name NoMoves.
  unfold bool_lit. apply (factory_supplies E sc env M j _
    [RVal (enc_int 1 1);RVal (VInt (KI 32) z)]).
  - constructor;[exact (named_value_supply E sc env M j bool_name _
      (boolean_lookup E sc env M Scope Clear) eq_refl)|].
    constructor;[now apply named_value_supply|constructor].
  - apply yields_factory;[exact B|]. intros m Size.
    exact (term_literal_spec E (RVal (enc_int 1 1)) (RVal (VInt (KI 32) z)) 1 false
      (KI 32) z M m Size eq_refl eq_refl ltac:(unfold fits_width;lia) Fit).
Qed.

Theorem positive_literal : forall E sc env M j b, below j M ->
  predicate_scope sc -> assoc "kBoolean" env = None -> positive_local env M b ->
  supply E sc env M j (bool_lit positive_choice)
    (RVal (enc_of_term (Lit 1 false (bool_digit b)))).
Proof.
  intros * B Scope Clear Pos.
  exact (bool_literal E sc env M j positive_choice (bool_digit b) B Scope Clear
    ltac:(destruct b;unfold fits_wide,bool_digit;lia) (positive_read E sc env M b Pos) eq_refl).
Qed.
