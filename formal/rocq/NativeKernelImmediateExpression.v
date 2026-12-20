From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Invocation.
Variable E : platform.
Variable sc : scope.
Variable env : environment.

Definition actual_operands := call_roles kernel_names kernel_global kernel_layout E
  kernel_tables (kernel E) sc env.
Definition ordinary_expression i es :=
  eval kernel_names kernel_global kernel_layout E kernel_tables (kernel E) sc env
    (ECall (EFunction i) es).

Lemma expression_operands : forall i es, interfere (actual_operands es) = false ->
  ordinary_expression i es = in_turn false (actual_operands es) (kernel E i).
Proof.
  intros * Independent.
  change (operands E false (actual_operands es) (kernel E i) = in_turn false (actual_operands es) (kernel E i)).
  unfold operands. now rewrite Independent.
Qed.

Definition immediate_expression pick i f stmt ty es : exec rv :=
  fun d => match d with
  | O => ordinary_expression i es 0
  | S j => immediate_call kernel_names kernel_global kernel_layout E kernel_tables
    (kernel_at E j) pick f stmt ty (combine (fn_params f) (actual_operands es)) (S j)
  end.

Record applicable i f stmt ty es d s : Prop := {
  active_definition : kernel_function i = Some f;
  active_body : fn_body f = Some stmt;
  active_kind : kind_of kernel_names (scope_of f) (fn_return f) = Some ty;
  freely_called : (String.eqb (fn_class f) "" || fn_static f)%bool = true;
  full_arguments : length (fn_params f) = length (actual_operands es);
  full_defaults : length (fn_defaults f) = length (fn_params f);
  independent : interfere (actual_operands es) = false;
  direct_reads : Forall (ref_operand d s) (combine (fn_params f) (actual_operands es))
}.

Lemma paired_exact : forall A B (xs : list A) (ys : list B), length xs = length ys ->
  map fst (combine xs ys) = xs /\ map snd (combine xs ys) = ys /\
  length (combine xs ys) = length xs.
Proof.
  intros A B xs. induction xs as [|x xs IH]; intros [|y ys] Len;
    try discriminate; [auto|].
  destruct (IH ys (Nat.succ_inj _ _ Len)) as [L [R Count]].
  cbn [map combine fst snd length]. now rewrite L,R,Count.
Qed.

Theorem immediate_expression_exact : forall pick i f stmt ty es d s,
  applicable i f stmt ty es d s ->
  immediate_expression pick i f stmt ty es d s = ordinary_expression i es d s.
Proof.
  intros pick i f stmt ty es [|j] s Ready; [reflexivity|].
  destruct Ready as [Def Body Ty Free Len Count NoChange Reads].
  destruct (paired_exact _ _ _ _ Len) as [Ps [Us L]].
  unfold immediate_expression.
  rewrite (immediate_free _ _ _ _ _ _ _ _ _ Body Ty Free _ Ps
    (eq_trans Count (eq_sym L)) _ _ _ Reads).
  rewrite (expression_operands _ _ NoChange), Us.
  apply inspect_continue; [rewrite <- Us; now apply direct_operands|].
  intros rs. unfold kernel. cbn [kernel_at]. unfold kernel_body. now rewrite Def.
Qed.

Theorem immediate_expression_ends : forall pick i f stmt ty es s,
  (forall d, applicable i f stmt ty es d s) ->
  forall o, ends (immediate_expression pick i f stmt ty es) s o <-> ends (ordinary_expression i es) s o.
Proof.
  intros * Ready o. split; intros [n Run]; exists n; intros d Le; specialize (Run d Le).
  - now rewrite (immediate_expression_exact _ _ _ _ _ _ _ _ (Ready d)) in Run.
  - now rewrite (immediate_expression_exact _ _ _ _ _ _ _ _ (Ready d)).
Qed.
End Invocation.
