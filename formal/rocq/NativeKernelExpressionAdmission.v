From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelReferenceActivation NativeKernelTransferCheck NativeKernelReferenceGather NativeKernelReferenceAdmission NativeKernelReferenceEntry NativeKernelNamedOperands
  NativeKernelNamedSites NativeKernelMemberOperands NativeKernelMemberSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma guard_undefined : forall flag m d s,
  guard_exit flag m d s = Some Undefined <-> m d s = Some Undefined.
Proof.
  intros [|] m d s; [|reflexivity]. unfold guard_exit, quiet.
  destruct (m d s) as [[| | |]|]; intuition discriminate.
Qed.

Lemma guard_entry : forall flag (m h : exec rv) d s,
  m d s = h d s -> guard_exit flag m d s = guard_exit flag h d s.
Proof. intros [|] m h d s H; unfold guard_exit,quiet; now rewrite H. Qed.

Section Entry.
Variable E : platform.
Variable sc : scope.
Variable env : environment.
Variable i : positive.
Variable f : func.
Variable body : stmt.
Variable ty : result_kind.
Variable es : list expr.

Definition actual_plan d s :=
  admitted_plan kernel_names (scope_of f) (combine (fn_params f) (actual_operands E sc env es)) d s.

Definition actual_body j plan :=
  continue_body kernel_names kernel_global kernel_layout E kernel_tables
    (kernel_at E j) (scope_of f) ty body (activate plan []).

Theorem enter_expression : forall j s, applicable E sc env i f body ty es (S j) s ->
  ordinary_expression E sc env i es (S j) s =
    match actual_plan (S j) s with
    | None => Some Undefined
    | Some plan => guard_exit (fn_noexcept f) (actual_body j plan) (S j) s
    end.
Proof.
  intros j s Ready. rewrite <- (immediate_expression_exact _ _ _ left_to_right _ _ _ _ _ _ _ Ready).
  pose proof (direct_reads _ _ _ _ _ _ _ _ _ _ Ready) as Good.
  unfold immediate_expression, immediate_call, actual_plan, actual_body.
  pose proof (reference_entry kernel_names (scope_of f)
    (combine (fn_params f) (actual_operands E sc env es)) kernel_layout E (S j) s Good
    left_to_right [] (continue_body kernel_names kernel_global kernel_layout E kernel_tables
      (kernel_at E j) (scope_of f) ty body)) as Step.
  destruct (admitted_plan _ _ _ _ _) as [plan|].
  - now apply guard_entry.
  - now apply guard_undefined.
Qed.

Theorem undefined_origin : forall j s, applicable E sc env i f body ty es (S j) s ->
  (ordinary_expression E sc env i es (S j) s = Some Undefined <->
    actual_plan (S j) s = None \/
    exists plan, actual_plan (S j) s = Some plan /\
      actual_body j plan (S j) s = Some Undefined).
Proof.
  intros j s Ready. rewrite enter_expression by exact Ready.
  destruct (actual_plan (S j) s) as [plan|].
  - rewrite guard_undefined. split; [intros; right; now exists plan|].
    intros [Bad|[p [Eq Run]]]; [discriminate|now injection Eq as <-].
  - intuition.
Qed.

Theorem call_defined : forall j s, applicable E sc env i f body ty es (S j) s ->
  (ordinary_expression E sc env i es (S j) s <> Some Undefined <->
   exists plan, actual_plan (S j) s = Some plan /\
    actual_body j plan (S j) s <> Some Undefined).
Proof.
  intros j s Ready. rewrite enter_expression by exact Ready.
  destruct (actual_plan (S j) s) as [plan|].
  - unfold not at 1. rewrite guard_undefined. split; [intros; now exists plan|].
    intros [p [Eq Run]]. now injection Eq as <-.
  - split; [intros Bad; exfalso; now apply Bad|intros [p [Eq _]]; discriminate].
Qed.
End Entry.
