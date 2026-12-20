From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelReferenceActivation NativeKernelTransferCheck NativeKernelReferenceGather NativeKernelReferenceAdmission NativeKernelReferenceEntry
  NativeKernelNamedSites NativeKernelMemberOperands NativeKernelMemberSites NativeKernelExpressionAdmission NativeKernelFixedAdmission.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition observed_location (out : option (outcome state rv)) : option rv :=
  match out with Some (Returned _ r) => Some r | _ => None end.

Lemma field_clock : forall reference f p d s t,
  memory s = memory t ->
  observed_location (field_access reference f (RLoc p) d s) =
    observed_location (field_access reference f (RLoc p) d t).
Proof.
  intros [|] f p d s t Mem; [|reflexivity].
  unfold field_access,chain,peek. rewrite Mem.
  destruct (fetch (memory t) (member p f)); reflexivity.
Qed.

Lemma gather_step : forall d s u us,
  gather d s (u::us) =
    match observed_location (act u d s) with
    | None => None
    | Some r => option_map (cons r) (gather d s us)
    end.
Proof. intros. cbn [gather]. destruct (act u d s) as [[| | |]|]; reflexivity. Qed.

Section Memory.
Variable E : platform.
Variable sc : scope.
Variable env : environment.

Lemma path_clock : forall e, path_name (object_name env) e = true ->
  forall d s t, memory s = memory t ->
  observed_location (act (local_role E sc env e) d s) =
  observed_location (act (local_role E sc env e) d t).
Proof.
  induction e; intros Test d st later Mem; try discriminate.
  - match type of Test with context [EId ?x ?args] =>
      destruct (named_role E sc env (EId x args) Test) as [_ [_ [_ [p Run]]]] end.
    now rewrite Run.
  - specialize (IHe Test d st later Mem).
    unfold local_role,argument_role,operand_of in *. cbn [act] in *.
    rewrite !eval_member. unfold chain.
    destruct (local_member E sc env e Test d st) as [[p R]|R],
      (local_member E sc env e Test d later) as [[q T]|T];
      rewrite R,T in IHe |- *; try discriminate; try reflexivity.
    injection IHe as <-. match goal with |- context [intern kernel_names ?x] =>
      destruct (intern kernel_names x) end; [now apply field_clock|reflexivity].
Qed.

Theorem gather_clock : forall es, forallb (path_name (object_name env)) es = true ->
  forall d s t, memory s = memory t ->
  gather d s (actual_operands E sc env es) = gather d t (actual_operands E sc env es).
Proof.
  induction es as [|e es IH]; intros Test d s t Mem; [reflexivity|].
  apply andb_true_iff in Test as [Here Tail].
  pose proof (proj1 (path_shape E sc env e Here)) as Keep.
  assert (Args : actual_operands E sc env (e::es) =
    local_role E sc env e :: actual_operands E sc env es).
  { unfold actual_operands, call_roles. cbn [roles_in]. now rewrite Keep. }
  rewrite Args,!gather_step,(path_clock _ Here _ _ _ Mem),(IH Tail d _ _ Mem). reflexivity.
Qed.
End Memory.
