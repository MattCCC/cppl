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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition vector_slot env s :=
  exists a ty T vs, assoc "operands" env = Some (BObj ty a) /\
    fetch (memory s) a = Some (VVec T vs).
Definition primitive_slot env s :=
  exists a ty T vs, assoc "primitive" env = Some (BRef ty a) /\
    fetch (memory s) (member a F_arguments) = Some (VVec T vs).

Lemma conversion_base : forall E sc env s, primitive_slot env s ->
  vector_base E sc env s (EMember (EId "primitive" []) "arguments").
Proof.
  intros * (a & ty & T & vs & Ref & Field).
  exists (member a F_arguments), T, vs. split;[|exact Field].
  intros d. rewrite eval_member, eval_name. unfold variable_named. rewrite Ref. reflexivity.
Qed.

(* A group begins its operands on the store it was given. *)
Lemma start_memory : forall us s,
  memory (if free false us then NativeCxxOrderBridge.begun us s else s) = memory s.
Proof.
  intros. destruct (free false us); [unfold NativeCxxOrderBridge.begun; destruct (interfere us)|];
    reflexivity.
Qed.

Lemma representability_reads : forall E f env s, vector_slot env s ->
  call_replayed E f env (snd compare_input) s.
Proof.
  intros E f env s (a & ty & T & vs & Obj & Vec).
  apply replay_readers. cbn [compare_input snd].
  rewrite <- start_memory with (us := entry_roles E (kernel E) f env (snd compare_input)) in Vec.
  pose proof (operands_base E (scope_of f) env _ _ _ _ _ Obj Vec) as Base.
  constructor;[|constructor;[|constructor]];
    unfold fact_arg,argument_role; cbn [operand_of act]; apply vector_index_read; [exact Base|reflexivity|exact Base|reflexivity].
Qed.

Theorem conversion_reads : forall E f env s, primitive_slot env s ->
  call_replayed E f env (snd type_input) s.
Proof.
  intros E f env s (a & ty & T & vs & Ref & Field). apply replay_readers. cbn [type_input snd].
  rewrite <- start_memory with (us := entry_roles E (kernel E) f env (snd type_input)) in Field.
  assert (Slot : primitive_slot env (if free false (entry_roles E (kernel E) f env (snd type_input))
    then NativeCxxOrderBridge.begun (entry_roles E (kernel E) f env (snd type_input)) s else s))
    by (exists a, ty, T, vs; split; [exact Ref|exact Field]).
  constructor;[|constructor;[|constructor;[|constructor;[|constructor]]]].
  3: { unfold fact_arg,argument_role; cbn [operand_of act]. apply vector_index_read;
       [exact (conversion_base E _ _ _ Slot)|reflexivity]. }
  all: lazymatch goal with |- reads_here _ (act (fact_arg _ ?sc _ ?e)) =>
    intros d t v H; exact (guard_observation E sc env e eq_refl d _ t v H) end.
Qed.
