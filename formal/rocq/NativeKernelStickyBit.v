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
From CppL Require Import NativeKernelVectorCalls.
From CppL Require Import NativeKernelBoundReader NativeKernelVectorReaders.
From CppL Require Import NativeKernelVectorReplay NativeKernelValues NativeKernelTypes NativeKernelFloatingFields NativeKernelFloatingCells.
From CppL Require Import NativeKernelRoundingArguments NativeKernelTwoEvaluations NativeKernelHalfSpacing.
From CppL Require FloatCell.
Import FloatingHints ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition exact_half n k s := negb s && Z.eqb (n mod 2 ^ k)%Z 0.
Definition exact_rv n k s := RVal (VBool (exact_half n k s)).

Lemma sticky_pure : forall E sc env M j n k s,
  below j M -> rounding_locals env M n k s ->
  pure (act (fact_arg E sc env sticky_test)) M j (eq (exact_rv n k s)) nothing.
Proof.
  intros * Below [N [K [(a & ty & A & X) [(b & u & B & Y) (c & w & C & Zs)]]]].
  unfold sticky_test,fact_arg,argument_role. cbn [operand_of act].
  rewrite eval_binary. cbv beta iota zeta. rewrite eval_unary,eval_name.
  unfold variable_named. rewrite C. cbv beta iota zeta.
  pose proof (shift_bounds n k ltac:(lia) ltac:(lia)).
  destruct s; unfold exact_rv,exact_half; cbn [negb andb].
  - drive. all: try (leave;reflexivity).
  - rewrite eval_binary. cbv beta iota zeta. rewrite eval_function.
    cbn [filter roles_in drops_self]. rewrite A,B.
    cbn [negb].
    assert (Modes : modes_for (param_kinds kernel_tables) low_target [EId "n" [];EId "k" []] =
      Some [NativeCxxUnits.ByValue (RInt (KU 128));NativeCxxUnits.ByValue (RInt (KI 64))]) by (vm_compute; reflexivity).
    rewrite Modes.
    cbv beta iota zeta delta [argument_units prepared value_unit NativeCxxUnits.unit_of
      NativeCxxUnits.unit_kind NativeCxxUnits.scalar_type NativeCxxUnits.settle].
    cbn [operands interfere concerned kind role_of names_object operand_of in_turn act].
    rewrite !eval_name. unfold variable_named. rewrite A,B.
    cbv beta iota zeta delta [operand_of act interfere concerned changing kind role_of names_object in_turn operands].
    unfold low_target. numerals. drive. all: try lia. all: try (leave;reflexivity).
Qed.

(* The leading negation can suppress the call even in a context
   without bindings for the significand and the shift count. *)
Theorem sticky_bypass : forall E sc env M j,
  local_value env M "s" (VBool true) ->
  ends (act (fact_arg E sc env sticky_test)) (State M j)
    (Returned (State M j) (RVal (VBool false))).
Proof.
  intros * (a & ty & A & X).
  unfold sticky_test,fact_arg,argument_role. cbn [operand_of act].
  rewrite eval_binary. cbv beta iota zeta. rewrite eval_unary,eval_name.
  unfold variable_named. rewrite A. assert (Other : String.eqb "s" "std::is_same_v" = false) by reflexivity.
  rewrite Other. exists 0. intros.
  cbv beta iota zeta delta [chain truth read load memory NativeCxxMachine.ret].
  rewrite X. reflexivity.
Qed.

Theorem sticky_return : forall E sc env M j n k s,
  below j M -> rounding_locals env M n k s ->
  exists h, j <= h /\ ends (act (fact_arg E sc env sticky_test)) (State M j)
    (Returned (State M h) (exact_rv n k s)).
Proof.
  intros * B L. destruct (sticky_pure E sc env M j n k s B L) as [o [End Post]].
  destruct o as [[N h] r|t e| |];try contradiction.
  - destruct Post as [Eq [Le Value]]. cbn in Eq. subst. exists h;auto.
  - destruct Post as [_ [_ Bad]]. contradiction.
Qed.
