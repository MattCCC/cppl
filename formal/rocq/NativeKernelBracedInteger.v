From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeTypeAdmission IntFacts FloatFacts NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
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


Definition named_argument E sc env M e r :=
  drops_self env e = false /\ forall d j,
  act (fact_arg E sc env e) d (State M j) = Some (Returned (State M j) r).

Lemma named_cell : forall E sc env M x p, x <> "std::is_same_v" ->
  cell_named env x p -> named_argument E sc env M (EId x []) (RLoc p).
Proof.
  intros * Ne [t [Obj|Ref]]; split;
    [cbn [drops_self];now rewrite Obj| |cbn [drops_self];now rewrite Ref|];
    intros d n; unfold fact_arg,argument_role; cbn [operand_of act]; rewrite eval_name;
    rewrite (proj2 (String.eqb_neq _ _) Ne); unfold variable_named; first [now rewrite Obj|now rewrite Ref].
Qed.

Lemma named_value_supply : forall E sc env M j e r,
  named_argument E sc env M e r -> moved_names e = [] ->
  supply E sc env M j e r.
Proof.
  intros * [Keep Read] NoMoves. split;[exact Keep|]. split;[exact NoMoves|].
  intros m Le. exists (Returned (State M m) r). split.
  - exists 0. intros. apply Read.
  - exact (conj eq_refl (conj (le_n _) eq_refl)).
Qed.

Definition type_expr e := EBraced (TyName "Type" []) [e].
Definition type_resolves sc := resolved kernel_names sc (TyName "Type" []) = Some (RClass C_Type).

Lemma obtain_integer : forall E M n r w s, gives M r (enc_int w s) ->
  forall d, obtain E r d (State M n) = Some (Returned (State M n) (enc_int w s)).
Proof.
  intros E M n [v|p|p] w s Get d.
  - cbn [gives] in Get. now subst v.
  - cbn [gives] in Get. cbv beta iota zeta delta [obtain load memory chain].
    rewrite Get. reflexivity.
  - contradiction.
Qed.

Lemma braced_integer_step : forall E M n r w s d, gives M r (enc_int w s) ->
  constructed kernel_layout E kernel_tables (RClass C_Type) true [r] d (State M n) =
    Some (Returned (State M n) (enc_type (RawInt w s))).
Proof.
  intros * Get. unfold constructed.
  assert (Agg : aggregate kernel_tables (RClass C_Type) 1 = true) by reflexivity.
  cbn [length]. rewrite Agg. cbn [construct]. unfold chain at 1.
  rewrite (obtain_integer E M n r w s Get d). reflexivity.
Qed.

Theorem braced_integer_read : forall E sc env M e r w s,
  type_resolves sc -> named_argument E sc env M e r -> gives M r (enc_int w s) ->
  named_argument E sc env M (type_expr e) (RVal (enc_type (RawInt w s))).
Proof.
  intros * Resolve [Keep Read] Get. split;[reflexivity|]. intros d n.
  unfold type_resolves in Resolve. unfold type_expr,fact_arg,argument_role in *.
  cbn [operand_of act] in *. rewrite eval_braced,Resolve. cbn [roles_in]. rewrite Keep.
  assert (No : interfere [fact_arg E sc env e] = false).
  { unfold interfere,concerned. destruct (kind (fact_arg E sc env e));reflexivity. }
  unfold fact_arg,argument_role in No. unfold operands. rewrite No.
  cbn [in_turn operand_of act]. unfold chain at 1. rewrite Read.
  cbv beta iota zeta. unfold chain at 1. rewrite (braced_integer_step E M n r w s d Get).
  reflexivity.
Qed.
