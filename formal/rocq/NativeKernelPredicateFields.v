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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.
From CppL Require NativeKernelLinear.

Definition primitive_pair env M p op w s x y :=
  (exists a, cell_named env "primitive" a /\ fetch M a = Some (VPtr (Some p))) /\
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]).

Lemma primitive_fields : forall env M p op w s x y, primitive_pair env M p op w s x y ->
  fetch M (member p F_type) = Some (V_int w s) /\
  fetch M (member p F_arguments) = Some (VVec (RClass C_Term) [enc_of_term x;enc_of_term y]).
Proof.
  intros * [_ Get]. split;[exact (fetch_member M p F_type _ (V_int w s) Get eq_refl)|
    exact (fetch_member M p F_arguments _ (VVec (RClass C_Term) [enc_of_term x;enc_of_term y]) Get eq_refl)].
Qed.

Lemma primitive_names_read : forall E sc env M p op w s x y,
  primitive_pair env M p op w s x y ->
  named_argument E sc env M (prim_field "type") (RLoc (member p F_type)) /\
  named_argument E sc env M (prim_field "arguments") (RLoc (member p F_arguments)).
Proof.
  intros * [(a & Cell & Get) _]. split.
  - exact (named_arrow_cell E sc env M "primitive" "type" F_type a p
      ltac:(discriminate) eq_refl eq_refl Cell Get).
  - exact (named_arrow_cell E sc env M "primitive" "arguments" F_arguments a p
      ltac:(discriminate) eq_refl eq_refl Cell Get).
Qed.

Lemma primitive_type_read : forall E sc env M p op w s x y,
  predicate_scope sc -> primitive_pair env M p op w s x y ->
  named_argument E sc env M (type_expr (prim_field "type")) (RVal (enc_ty (TInt w s))).
Proof.
  intros * Scope Pair.
  exact (braced_integer_read E sc env M (prim_field "type") (RLoc (member p F_type))
    w (sign_number s) (proj1 (predicate_lookup_sound sc Scope))
    (proj1 (primitive_names_read E sc env M p op w s x y Pair))
    (proj1 (primitive_fields env M p op w s x y Pair))).
Qed.
