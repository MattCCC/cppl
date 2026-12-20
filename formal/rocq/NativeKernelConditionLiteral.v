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
From CppL Require Import NativeKernelPredicateLiteral.
From CppL Require Import NativeKernelPredicateFields NativeKernelPairSlot.
From CppL Require Import NativeKernelComparisonInputs.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition condition_frame env M x b :=
  (exists a p, cell_named env "term" a /\ fetch M a = Some (VPtr (Some p)) /\
    fetch M p = Some (enc_of_term x)) /\ term_fits x /\
    positive_local env M b /\ assoc "kBoolean" env = None.

Lemma bool_type_supply : forall E sc env M j, predicate_scope sc ->
  assoc "kBoolean" env = None ->
  supply E sc env M j (type_expr bool_name) (RVal (enc_ty (TInt 1 false))).
Proof.
  intros * Scope Plain.
  exact (named_value_supply E sc env M j _ _ (boolean_type_read E sc env M Scope Plain) eq_refl).
Qed.

Lemma bool_term_fits : forall b, term_fits (Lit 1 false (bool_digit b)).
Proof. intros [];cbn [term_fits bool_digit];unfold fits_width,fits_wide;split;lia. Qed.

Lemma general_inputs : forall E sc env M j x b, below j M ->
  predicate_scope sc -> condition_frame env M x b ->
  pred_inputs E sc env M j pred_general (TInt 1 false) x (Lit 1 false (bool_digit b)).
Proof.
  intros * B Scope [(a & p & Name & Ptr & Term) [Fit [Pos Plain]]].
  exists (RVal (enc_ty (TInt 1 false))),(RLoc p),(RVal (enc_of_term (Lit 1 false (bool_digit b)))).
  split;[reflexivity|]. split;[exact Term|]. split;[reflexivity|].
  split;[cbn [ty_fits];unfold fits_width;lia|]. split;[exact Fit|]. split;[apply bool_term_fits|].
  constructor;[exact (bool_type_supply E sc env M j Scope Plain)|].
  constructor;[|constructor;[exact (positive_literal E sc env M j b B Scope Plain Pos)|constructor]].
  exact (named_value_supply E sc env M j _ _
    (named_pointee E sc env M "term" a p ltac:(discriminate) Name Ptr) eq_refl).
Qed.

Lemma zero_literal : forall E sc env M j, below j M ->
  predicate_scope sc -> assoc "kBoolean" env = None ->
  supply E sc env M j (bool_lit (EInt 0 SufNone)) (RVal (enc_of_term (Lit 1 false 0))).
Proof.
  intros * B Scope Clear. apply bool_literal;[exact B|exact Scope|exact Clear| | |reflexivity].
  - unfold fits_wide;lia.
  - split;[reflexivity|]. intros;reflexivity.
Qed.
