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
From CppL Require Import NativeKernelConditionLiteral NativeKernelPrimitiveVector.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition comparison_op := RVal (VEnum E_PrimOp (Z.of_nat (op_number OEq))).
Definition compare_terms w s x y := Prim OEq w s [x;y].
Definition compare_expr := ECall (EFunction term_compare_id)
  [equal_name;prim_field "type";prim_field "arguments"].

Lemma comparison_terms_fit : forall w s x y,
  fits_width w -> term_fits x -> term_fits y -> term_fits (compare_terms w s x y).
Proof.
  intros * W X Y. split;[exact W|]. split;[cbn;unfold fits_size;lia|].
  exact (conj X (conj Y I)).
Qed.

Lemma comparison_factory : forall E env M j p op w s x y, below j M ->
  comparison_frame env M p op w s x y ->
  factory E M j term_compare_id [comparison_op;RLoc (member p F_type);RLoc (member p F_arguments)]
    (RVal (enc_of_term (compare_terms w s x y))).
Proof.
  intros * B [Obj [W [X Y]]]. destruct (primitive_fields _ _ _ _ _ _ _ _ Obj) as [Ty Vec].
  apply yields_factory;[exact B|]. intros m Size.
  exact (primitive_vector E comparison_op (RLoc (member p F_type)) (RLoc (member p F_arguments))
    OEq w s [x;y] M m Size eq_refl Ty Vec W ltac:(cbn;unfold fits_size;lia) (conj X (conj Y I))).
Qed.

Lemma compare_supplies : forall E sc env M j p op w s x y,
  predicate_scope sc -> primitive_clear env -> primitive_pair env M p op w s x y ->
  supplies E sc env M j [equal_name;prim_field "type";prim_field "arguments"]
    [comparison_op;RLoc (member p F_type);RLoc (member p F_arguments)].
Proof.
  intros * Scope Clean Obj. destruct (primitive_names_read E sc env M p op w s x y Obj) as [Ty Vec].
  destruct (predicate_lookup_sound sc Scope) as [_ [_ [_ [_ Op]]]].
  constructor;[exact (recognize_primitive_sound E sc env M j p p _ OEq Clean Op)|].
  constructor;[exact (named_value_supply E sc env M j _ _ Ty eq_refl)|].
  constructor;[exact (named_value_supply E sc env M j _ _ Vec eq_refl)|constructor].
Qed.

Theorem negative_inputs : forall E sc env M j p op w s x y,
  below j M -> predicate_scope sc -> primitive_clear env -> assoc "kBoolean" env = None ->
  comparison_frame env M p op w s x y ->
  pred_inputs E sc env M j pred_negative (TInt 1 false) (compare_terms w s x y) (Lit 1 false 0).
Proof.
  intros * B Scope Clear Plain Obj.
  destruct Obj as [Pair [W [X Y]]].
  exists (RVal (enc_ty (TInt 1 false))),(RVal (enc_of_term (compare_terms w s x y))),
    (RVal (enc_of_term (Lit 1 false 0))).
  split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
  split;[cbn [ty_fits];unfold fits_width;lia|].
  split;[now apply comparison_terms_fit|]. split;[exact (bool_term_fits false)|].
  constructor;[exact (bool_type_supply E sc env M j Scope Plain)|].
  constructor;[|constructor;[exact (zero_literal E sc env M j B Scope Plain)|constructor]].
  exact (factory_supplies E sc env M j _ _ term_compare_id _
    (compare_supplies E sc env M j p op w s x y Scope Clear Pair)
    (comparison_factory E env M j p op w s x y B (conj Pair (conj W (conj X Y))))).
Qed.
