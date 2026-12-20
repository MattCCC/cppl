From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelNamedSites NativeKernelMemberOperands.
From CppL Require Import NativeKernelParameterTasks NativeKernelSerialTasks NativeKernelTaskEvaluation NativeKernelMemberSites.
From CppL Require Import NativeKernelReferenceTasks.
From CppL Require Import NativeKernelTaskSlots NativeKernelTaskSchedule NativeKernelTaskRoutes NativeKernelTaskCardinality NativeKernelStagedCall.
From CppL Require Import NativeKernelFieldScheduleCounts NativeKernelTaskDispatch NativeKernelTaskReplay NativeKernelTaskRealization NativeKernelOrderBallots NativeKernelScriptedOrder.
From CppL Require Import NativeKernelTaskVector.
From CppL Require Import NativeKernelReferenceVector NativeKernelReferenceActivation.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Local Opaque resolved.

Section Places.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.

Definition verified_place s p r q :=
  exists ty, resolved N sc (par_type p) = Some ty /\ direct_place r = Some q /\
    binds ty q (memory s).

Lemma check_place_result : forall d s p r v,
  act (check_ref N layout E sc p r) d s = Some (Returned s v) <->
  exists q, v = RLoc q /\ verified_place s p r q.
Proof.
  intros. split.
  - unfold check_ref. cbn [act].
    destruct (resolved N sc (par_type p)) as [ty|] eqn:TypeOf,
      (direct_place r) as [q|] eqn:Place;try discriminate.
    intros Run.
    assert (Live : binds ty q (memory s)).
    { apply (bind_required E layout rv ty q (fun l => NativeCxxMachine.ret (RLoc l)) d s).
      rewrite Run. discriminate. }
    rewrite (bind_success E layout _ _ _ _ _ _ Live) in Run.
    unfold NativeCxxMachine.ret in Run. injection Run as <-.
    exists q. split;[reflexivity|]. exists ty. exact (conj TypeOf (conj Place Live)).
  - intros (q & -> & ty & TypeOf & Place & Live).
    unfold check_ref. cbn [act]. rewrite TypeOf,Place.
    exact (bind_success E layout rv ty q (fun l => NativeCxxMachine.ret (RLoc l)) d s Live).
Qed.

Theorem place_failure : forall d s p r, act (check_ref N layout E sc p r) d s = Some Undefined <->
  ~ exists q, verified_place s p r q.
Proof.
  intros. split.
  - intros Bad (q & Live). pose proof (proj2 (check_place_result d s p r (RLoc q))
      (ex_intro _ q (conj eq_refl Live))) as Run. rewrite Bad in Run. discriminate.
  - intros No. destruct (check_location N layout E sc p r d s) as [Bad|(ty & q & Ty & Run)];
      [exact Bad|]. destruct (proj1 (check_place_result _ _ _ _ _) Run) as (l & _ & Live).
    exfalso. apply No. now exists l.
Qed.

Theorem place_deterministic : forall s p r q q',
  verified_place s p r q -> verified_place s p r q' -> q = q'.
Proof. intros * (ty & _ & A & _) (ty' & _ & B & _). congruence. Qed.

Theorem verified_later : forall s t p r q, extends (memory s) (memory t) ->
  verified_place s p r q -> verified_place t p r q.
Proof.
  intros * Ext (ty & Ty & Place & Live). exists ty.
  split;[assumption|]. split;[assumption|exact (binds_later _ _ _ _ Live Ext)].
Qed.

Theorem check_place_later : forall d j s t p r v, extends (memory s) (memory t) ->
  act (check_ref N layout E sc p r) d s = Some (Returned s v) ->
  act (check_ref N layout E sc p r) j t = Some (Returned t v).
Proof.
  intros * Ext Step. apply check_place_result in Step as (q & -> & Live).
  apply check_place_result. exists q. split;[reflexivity|exact (verified_later _ _ _ _ _ Ext Live)].
Qed.

Theorem ref_result_iff : forall d s a v, ref_result N layout E sc d s a v <->
  exists r q, act (snd a) d s = Some (Returned s r) /\ v = RLoc q /\
    verified_place s (fst a) r q.
Proof.
  intros. split.
  - intros (r & Run & Bound).
    destruct (proj1 (check_place_result _ _ _ _ _) Bound) as (q & Eq & Live).
    exists r,q. exact (conj Run (conj Eq Live)).
  - intros (r & q & Run & Eq & Live). exists r. split;[assumption|].
    exact (proj2 (check_place_result _ _ _ _ _) (ex_intro _ q (conj Eq Live))).
Qed.

Theorem ref_error_iff : forall d s a, ref_error N layout E sc d s a <->
  act (snd a) d s = Some Undefined \/
  exists r, act (snd a) d s = Some (Returned s r) /\
    ~ exists q, verified_place s (fst a) r q.
Proof.
  intros. unfold ref_error. split;intros [Bad|(r & Run & Fail)];[left;exact Bad| |left;exact Bad|].
  - right. exists r. split;[assumption|]. exact (proj1 (place_failure _ _ _ _) Fail).
  - right. exists r. split;[assumption|]. exact (proj2 (place_failure _ _ _ _) Fail).
Qed.
End Places.
