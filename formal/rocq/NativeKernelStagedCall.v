From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelNamedSites NativeKernelMemberOperands.
From CppL Require Import NativeKernelParameterTasks NativeKernelSerialTasks NativeKernelTaskEvaluation NativeKernelMemberSites.
From CppL Require Import NativeKernelReferenceTasks.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Section Call.
Variable N : names.
Variable global : string -> option value.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable T : tables.
Variable call : BinNums.positive -> list rv -> exec rv.

Definition staged_call pick f stmt ty xs :=
  guard_exit (fn_noexcept f) (staged_refs N layout E (scope_of f) pick xs []
    (continue_body N global layout E T call (scope_of f) ty stmt)).

Theorem staged_immediate_call : forall pick f stmt ty xs d s,
  Forall (ref_operand d s) xs -> forall immediate,
  staged_call pick f stmt ty xs d s = immediate_call N global layout E T call immediate f stmt ty xs d s.
Proof.
  intros * Good immediate.
  unfold staged_call,immediate_call,guard_exit,quiet.
  destruct (fn_noexcept f);now rewrite (staged_immediate N layout E _ _ _ _ Good pick immediate).
Qed.

Theorem staged_free : forall f stmt ty,
  fn_body f = Some stmt -> kind_of N (scope_of f) (fn_return f) = Some ty ->
  (String.eqb (fn_class f) "" || fn_static f)%bool = true ->
  forall xs, map fst xs = fn_params f -> length (fn_defaults f) = length xs ->
  forall pick d s, Forall (ref_operand d s) xs ->
  staged_call pick f stmt ty xs d s =
    in_turn false (map snd xs) (run_function N global layout E T call f) d s.
Proof.
  intros * Body Ty Free xs Params Count pick d s Good.
  rewrite (staged_immediate_call _ _ _ _ _ _ _ Good left_to_right).
  exact (immediate_free _ _ _ _ _ _ _ _ _ Body Ty Free _ Params Count _ _ _ Good).
Qed.
End Call.

Section Expression.
Variable E : platform.
Variable sc : scope.
Variable env : environment.

Definition staged_expression pick i f stmt ty es : exec rv :=
  fun d => match d with
  | O => ordinary_expression E sc env i es 0
  | S j => staged_call kernel_names kernel_global kernel_layout E kernel_tables
    (kernel_at E j) pick f stmt ty (combine (fn_params f) (actual_operands E sc env es)) (S j)
  end.

Theorem staged_expression_exact : forall pick i f stmt ty es d s,
  applicable E sc env i f stmt ty es d s ->
  staged_expression pick i f stmt ty es d s = ordinary_expression E sc env i es d s.
Proof.
  intros * Ready.
  rewrite <- (immediate_expression_exact E sc env left_to_right _ _ _ _ _ _ _ Ready).
  destruct d;[reflexivity|]. unfold staged_expression,immediate_expression.
  apply staged_immediate_call. exact (direct_reads _ _ _ _ _ _ _ _ _ _ Ready).
Qed.

Theorem staged_expression_ends : forall pick i f stmt ty es s,
  (forall d, applicable E sc env i f stmt ty es d s) ->
  forall o, ends (staged_expression pick i f stmt ty es) s o <->
    ends (ordinary_expression E sc env i es) s o.
Proof.
  intros * Ready o. split;intros [n End];exists n;intros d High;
    [rewrite <- (staged_expression_exact pick _ _ _ _ _ _ _ (Ready d))|
     rewrite (staged_expression_exact pick _ _ _ _ _ _ _ (Ready d))];now apply End.
Qed.

Definition staged_local pick i es :=
  match kernel_function i with
  | Some f =>
    match fn_body f, kind_of kernel_names (scope_of f) (fn_return f) with
    | Some stmt,Some ty => staged_expression pick i f stmt ty es
    | _,_ => undefined
    end
  | None => undefined
  end.

Theorem staged_local_applicable : forall pick i f stmt ty es d s,
  applicable E sc env i f stmt ty es d s ->
  staged_local pick i es d s = ordinary_expression E sc env i es d s.
Proof.
  intros * Ready. pose proof Ready as Facts. destruct Facts as [Def Body Ty _ _ _ _ _].
  unfold staged_local. rewrite Def,Body,Ty. exact (staged_expression_exact _ _ _ _ _ _ _ _ Ready).
Qed.

Theorem staged_local_exact : forall i es, local_call env (i,es) = true ->
  forall pick d s, staged_local pick i es d s = ordinary_expression E sc env i es d s.
Proof.
  intros * Site pick d s. destruct (local_applicable _ _ _ Site) as (f & stmt & ty & Ready).
  exact (staged_local_applicable pick _ _ _ _ _ _ _ (Ready E sc d s)).
Qed.
End Expression.

Theorem field_stages : forall i es, In (i,es) field_sites ->
  forall env, forallb (path_name (object_name env)) es = true ->
  forall E sc pick d s,
    staged_local E sc env pick i es d s = ordinary_expression E sc env i es d s.
Proof.
  intros i es. unfold field_sites. generalize direct_calls. intros sites Inside env Names E sc pick d s.
  apply filter_In in Inside as [_ Site].
  destruct (field_applicable _ _ _ Site Names) as (f & stmt & ty & Ready).
  exact (staged_local_applicable E sc env pick _ _ _ _ _ _ _ (Ready E sc d s)).
Qed.

Theorem field_stage_agreement : forall i es, In (i,es) field_sites ->
  forall env, forallb (path_name (object_name env)) es = true ->
  forall E sc p q d s,
    staged_local E sc env p i es d s = local_expression E sc env q i es d s.
Proof.
  intros * Site env Names E sc p q d s.
  rewrite (field_stages _ _ Site env Names),(field_permutation _ _ Site env Names).
  reflexivity.
Qed.
