From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Parameters.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.

Lemma split_parameters : forall ps args, length ps = length args ->
  forall qs rs env (k : environment -> exec rv) d s,
  bind_params N layout E sc (ps ++ qs) (args ++ rs) env k d s =
    bind_params N layout E sc ps args env (fun e => bind_params N layout E sc qs rs e k) d s.
Proof.
  induction ps as [|p ps IH]; intros [|r args] Len qs rs env k d s;
    try discriminate; [reflexivity|].
  cbn [app bind_params]. apply declare_pointwise. intros. apply IH. now injection Len.
Qed.

Lemma split_planned : forall ps args plan,
  reference_plan N sc ps args = Some plan ->
  forall qs rs env (k : environment -> exec rv) d s,
  bind_params N layout E sc (ps ++ qs) (args ++ rs) env k d s =
    bind_named E layout plan env (fun e => bind_params N layout E sc qs rs e k) d s.
Proof.
  intros * Run qs rs env k d s.
  destruct (reference_plan_lengths _ _ _ _ _ Run) as [P Q].
  rewrite split_parameters by congruence.
  rewrite (captured_reference_plan _ _ _ _ _ Run). apply named_sequence.
Qed.

Lemma plain_parameter : forall p ty,
  resolved N sc (par_type p) = Some ty -> is_reference (par_type p) = false ->
  ty <> RSpan -> forall arg env (k : environment -> exec rv),
  declare N layout E sc (par_type p) (par_name p) arg env k =
    chain (into E layout ty arg) (fun v =>
      with_cell v (fun addr => k ((par_name p,BObj ty addr)::env))).
Proof.
  intros * TypeOf Plain NonSpan arg env k. unfold declare. rewrite TypeOf, Plain.
  destruct ty; try contradiction; reflexivity.
Qed.

Theorem ordinary_parameters : forall ps args l qs rs r p ty,
  reference_plan N sc ps args = Some l -> reference_plan N sc qs rs = Some r ->
  resolved N sc (par_type p) = Some ty -> is_reference (par_type p) = false ->
  ty <> RSpan -> forall arg env (k : environment -> exec rv) d s,
  bind_params N layout E sc (ps ++ p::qs) (args ++ arg::rs) env k d s =
    ordinary_slot E layout l r (par_name p) ty (into E layout ty arg) env k d s.
Proof.
  intros * L R TypeOf Plain NonSpan arg env k d s.
  rewrite (split_planned _ _ _ L). unfold ordinary_slot.
  apply named_pointwise. intros. cbn [bind_params].
  rewrite (plain_parameter _ _ TypeOf Plain NonSpan).
  apply chain_pointwise. intros. apply receiver_pointwise. intros.
  rewrite (captured_reference_plan _ _ _ _ _ R). apply named_sequence.
Qed.

Theorem shifted_parameters : forall ps args l qs rs r p ty,
  reference_plan N sc ps args = Some l -> reference_plan N sc qs rs = Some r ->
  resolved N sc (par_type p) = Some ty -> is_reference (par_type p) = false ->
  ty <> RSpan -> forall arg env (k : environment -> exec rv) early late d s,
  Permutation (l ++ r) (early ++ late) -> live_plan s (l ++ r) ->
  keeps_input (into E layout ty arg) d s ->
  shifted_slot E layout l r (par_name p) ty (into E layout ty arg) env k early late d s =
    bind_params N layout E sc (ps ++ p::qs) (args ++ arg::rs) env k d s.
Proof.
  intros * L R TypeOf Plain NonSpan arg env k early late d s Order Live Keep.
  rewrite (ordinary_parameters _ _ _ _ _ _ _ _ L R TypeOf Plain NonSpan).
  now apply cross_value.
Qed.
End Parameters.
