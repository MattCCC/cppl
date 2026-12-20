From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelReferenceActivation NativeKernelTransferCheck NativeKernelReferenceGather NativeKernelReferenceAdmission NativeKernelReferenceEntry NativeKernelNamedOperands
  NativeKernelNamedSites NativeKernelMemberOperands NativeKernelMemberSites NativeKernelExpressionAdmission.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma member_depth : forall ref f p d j s,
  field_access ref f (RLoc p) d s = field_access ref f (RLoc p) j s.
Proof. intros [|] f p d j s; reflexivity. Qed.

Section Fixed.
Variable env : environment.

Lemma fixed_name : forall x args, object_name env (EId x args) = true ->
  forall E F sc tc d j s,
  eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env (EId x args) d s =
    eval kernel_names kernel_global kernel_layout F kernel_tables (kernel F) tc env (EId x args) j s.
Proof.
  intros * Name E F sc tc d j s. cbn [object_name] in Name.
  apply andb_true_iff in Name as [Plain Obj]. apply negb_true_iff in Plain.
  cbn [eval]. rewrite Plain. unfold variable_named.
  destruct (assoc x env) as [b|]; [destruct b|]; try discriminate; reflexivity.
Qed.

Lemma fixed_path : forall e, path_name (object_name env) e = true ->
  forall E F sc tc d j s,
  eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env e d s =
    eval kernel_names kernel_global kernel_layout F kernel_tables (kernel F) tc env e j s.
Proof.
  induction e; intros Test E F sc tc d j st; try discriminate.
  - now apply fixed_name.
  - rewrite !eval_member. unfold chain.
    rewrite (IHe Test E F sc tc d j st).
    destruct (local_member F tc env e Test j st) as [[p Run]|Bad];
      [rewrite Run|now rewrite Bad].
    match goal with |- context [intern kernel_names ?x] => destruct (intern kernel_names x) end;
      [apply member_depth|reflexivity].
Qed.

Theorem fixed_arguments : forall es, forallb (path_name (object_name env)) es = true ->
  forall E F sc tc d j s,
  gather d s (actual_operands E sc env es) = gather j s (actual_operands F tc env es).
Proof.
  induction es as [|e es IH]; intros Test E F sc tc d j s; [reflexivity|].
  apply andb_true_iff in Test as [Here Tail].
  pose proof (proj1 (path_shape E sc env e Here)) as Keep.
  specialize (IH Tail E F sc tc d j s).
  unfold actual_operands,call_roles in *. cbn [roles_in]. rewrite Keep.
  cbn [gather argument_role operand_of act]. now rewrite IH, (fixed_path _ Here E F sc tc d j s).
Qed.

Definition entry_at_store f es s :=
  actual_plan plain_platform (scope_of f) env f es 0 s.

Theorem fixed_plan : forall f es, length (fn_params f) = length es -> forallb (path_name (object_name env)) es = true ->
  forall E sc d s, actual_plan E sc env f es d s = entry_at_store f es s.
Proof.
  intros f es L Names E sc d s. unfold entry_at_store, actual_plan, admitted_plan.
  destruct (checked_paths E sc env es Names) as [Len _].
  destruct (checked_paths plain_platform (scope_of f) env es Names) as [Other _].
  destruct (paired_exact _ _ _ _ (eq_trans L (eq_sym Len))) as [Ps [Us _]].
  destruct (paired_exact _ _ _ _ (eq_trans L (eq_sym Other))) as [Qs [Vs _]].
  rewrite Ps, Us, Qs, Vs.
  now rewrite (fixed_arguments es Names E plain_platform sc (scope_of f) d 0 s).
Qed.
End Fixed.
