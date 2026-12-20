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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition predicate_scope sc := pred_signature sc = pred_bindings.

Lemma predicate_form : forall id f i es, In (id,f) kernel_functions ->
  In (i,es) (pred_sites id f) ->
  i = comparison_id /\ (es = pred_direct \/ es = pred_negative \/ es = pred_general).
Proof.
  intros * Owner Site.
  assert (Member : In (i,es) (by_function pred_sites)).
  { unfold by_function. apply in_flat_map. exists (id,f). now split. }
  rewrite predicate_code in Member.
  destruct Member as [H|[H|[H|[]]]];injection H as <- <-;auto.
Qed.

Lemma predicate_names : forall id f p, In (id,f) kernel_functions ->
  In p (pred_sites id f) -> predicate_scope (scope_of f).
Proof.
  intros * Owner Site.
  assert (Member : In (pred_signature (scope_of f)) (flat_map pred_scopes kernel_functions)).
  { apply in_flat_map. exists (id,f). split; [exact Owner|]. unfold pred_scopes.
    apply in_map_iff. exists p. now split. }
  rewrite predicate_lookup in Member. apply repeat_spec in Member. exact Member.
Qed.

Lemma predicate_lookup_sound : forall sc, predicate_scope sc ->
  type_resolves sc /\ fields_of_class kernel_names (sc_class sc) = [] /\
  enumerator kernel_names sc "kBoolean" = None /\
  scoped_lookup kernel_global sc "kBoolean" = Some (enc_int 1 1) /\
  recognize_primitive sc "PrimOp::Equal" = Some OEq.
Proof.
  intros sc. unfold predicate_scope,pred_signature,pred_bindings,type_resolves.
  generalize (recognize_primitive sc "PrimOp::Equal").
  generalize (resolved kernel_names sc (TyName "Type" [])) (fields_of_class kernel_names (sc_class sc))
    (enumerator kernel_names sc "kBoolean") (scoped_lookup kernel_global sc "kBoolean").
  intros t fs en g r H. injection H as -> -> -> -> ->. auto.
Qed.

Lemma boolean_lookup : forall E sc env M,
  predicate_scope sc -> assoc "kBoolean" env = None ->
  named_argument E sc env M bool_name (RVal (enc_int 1 1)).
Proof.
  intros * Scope Plain. destruct (predicate_lookup_sound sc Scope) as [_ [Empty [NotEnum [Value _]]]].
  unfold bool_name. split;[cbn [drops_self];now rewrite Plain|].
  intros d n. unfold fact_arg,argument_role. cbn [operand_of act]. rewrite eval_name.
  unfold variable_named. now rewrite Plain,Empty,NotEnum,Value.
Qed.

Theorem boolean_type_read : forall E sc env M,
  predicate_scope sc -> assoc "kBoolean" env = None ->
  named_argument E sc env M (type_expr bool_name) (RVal (enc_type (RawInt 1 1))).
Proof.
  intros * Scope Clear.
  exact (braced_integer_read E sc env M bool_name (RVal (enc_int 1 1)) 1 1
    (proj1 (predicate_lookup_sound sc Scope)) (boolean_lookup E sc env M Scope Clear) eq_refl).
Qed.
