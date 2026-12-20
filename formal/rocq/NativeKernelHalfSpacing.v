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
From CppL Require Import NativeKernelRoundingArguments NativeKernelTwoEvaluations.
From CppL Require FloatCell.
Import FloatingHints ListNotations.
#[local] Unset Lia Cache.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition local_value env M name v :=
  exists a ty, assoc name env = Some (BObj ty a) /\ fetch M a = Some v.

Definition rounding_locals env M n k s :=
  (0 <= n < 2 ^ 128)%Z /\ (0 <= k < 128)%Z /\
  local_value env M "n" (VInt (KU 128) n) /\
  local_value env M "k" (VInt (KI 64) k) /\
  local_value env M "s" (VBool s).

Definition shift_resolves sc := resolved kernel_names sc unsigned_expr = Some (RInt (KU 32)).
Definition half_value n k := RVal (VInt (KU 128) (n / 2 ^ k)%Z).

Lemma half_read : forall E sc env M j n k s,
  shift_resolves sc -> rounding_locals env M n k s ->
  wp (act (fact_arg E sc env half_spacing))
    (fun t r => t = State M j /\ r = half_value n k)
    (fun _ _ => False) (State M j).
Proof.
  intros * Scope [N [K [(a & ty & A & X) [(b & u & B & Y) _]]]].
  unfold shift_resolves in Scope. unfold half_spacing,fact_arg,argument_role.
  cbn [operand_of act]. rewrite eval_binary. cbv beta iota zeta.
  rewrite eval_name,eval_cast,Scope,eval_name. unfold variable_named. rewrite A,B.
  pose proof (shift_bounds n k ltac:(lia) ltac:(lia)).
  numerals. drive. all: try lia. all: try reflexivity.
  all: try (split;[reflexivity|]).
  all: try (unfold half_value;peel;small_mods;lia).
Qed.

Theorem half_return : forall E sc env M j n k s,
  shift_resolves sc -> rounding_locals env M n k s ->
  ends (act (fact_arg E sc env half_spacing)) (State M j)
    (Returned (State M j) (half_value n k)).
Proof.
  intros * Scope Locals.
  destruct (half_read E sc env M j n k s Scope Locals) as [o [End Post]].
  destruct o as [t r| | |];try contradiction. destruct Post as [-> ->]. exact End.
Qed.
