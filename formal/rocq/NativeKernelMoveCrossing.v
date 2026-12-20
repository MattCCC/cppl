From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition move_safe s arg l r early late :=
  fits_clock s && test_plan s l && test_plan s early &&
  late_valid s arg r && late_valid s arg late.

Theorem move_safe_exact : forall s arg l r early late,
  move_safe s arg l r early late = true <->
  below (next s) (memory s) /\ live_plan s l /\ live_plan s early /\
  late_valid s arg r = true /\ late_valid s arg late = true.
Proof.
  intros. unfold move_safe. rewrite !andb_true_iff,!test_plan_exact.
  assert (C : fits_clock s = true <-> below (next s) (memory s))
    by (split; [apply fits_bound|apply bound_fits]).
  rewrite C. tauto.
Qed.

Lemma prior_transfer : forall s ty arg l r early late,
  Permutation (l ++ r) (early ++ late) -> transferable s ty arg l r = true ->
  move_safe s arg l r early late = true.
Proof.
  intros * Order Prior. apply transferable_exact in Prior as [_ [Safe [Bound Live]]].
  pose proof (live_reorder _ _ _ Order Live) as New.
  apply live_split in Live as [L R]. apply live_split in New as [A B].
  apply move_safe_exact. repeat split; try assumption; now apply scalar_preserved.
Qed.

Section Shift.
Variable E : platform.
Variable layout : sym -> option (list (sym * rty * option value)).
Variables l r : list named_parameter.
Variable x : string.
Variable ty : rty.
Variable arg : rv.
Variable env : environment.
Variable k : environment -> exec rv.

(* The same conversion is executed at the same clock in both orders.
   Its source may change, and its result still owns the same cell. *)
Theorem move_shift : forall early late d s,
  ty <> RSpan -> Permutation (l ++ r) (early ++ late) ->
  move_safe s arg l r early late = true ->
  shifted_slot E layout l r x ty (into E layout ty arg) env k early late d s =
    ordinary_slot E layout l r x ty (into E layout ty arg) env k d s.
Proof.
  intros * NonSpan Order Safe. apply move_safe_exact in Safe as [Bound [L [A [R B]]]].
  unfold shifted_slot, ordinary_slot.
  rewrite (activate_live _ _ A), (activate_live _ _ L).
  unfold chain. destruct (into E layout ty arg d s) as [[t v| | |]|] eqn:Run; try reflexivity.
  rewrite <- !opened_value. unfold close_value.
  rewrite (activate_live _ _ (late_cell _ _ _ _ _ _ _ _ _ NonSpan Bound B Run)).
  rewrite (activate_live _ _ (late_cell _ _ _ _ _ _ _ _ _ NonSpan Bound R Run)).
  reflexivity.
Qed.
End Shift.

Theorem move_parameters : forall N layout E sc ps args l qs rs r p ty,
  reference_plan N sc ps args = Some l -> reference_plan N sc qs rs = Some r ->
  resolved N sc (par_type p) = Some ty -> is_reference (par_type p) = false ->
  ty <> RSpan -> forall arg env (k : environment -> exec rv) early late d s,
  Permutation (l ++ r) (early ++ late) -> move_safe s arg l r early late = true ->
  shifted_slot E layout l r (par_name p) ty (into E layout ty arg) env k early late d s =
    bind_params N layout E sc (ps ++ p::qs) (args ++ arg::rs) env k d s.
Proof.
  intros * L R TypeOf Plain NonSpan arg env k early late d s Order Safe.
  rewrite (ordinary_parameters _ _ _ _ _ _ _ _ _ _ _ _ L R TypeOf Plain NonSpan).
  now apply move_shift.
Qed.
