From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition object_name (env : environment) e :=
  match e with
  | EId x _ => negb (String.eqb x "std::is_same_v") &&
    match assoc x env with Some (BObj _ _) | Some (BRef _ _) => true | _ => false end
  | _ => false
  end.

Section Names.
Variable E : platform.
Variable sc : scope.
Variable env : environment.

Definition local_role := argument_role kernel_names kernel_global kernel_layout E
  kernel_tables (kernel E) sc env.

Lemma named_role : forall e, object_name env e = true ->
  drops_self env e = false /\ kind (local_role e) = Name /\ spent (local_role e) = [] /\
  exists p, act (local_role e) = NativeCxxMachine.ret (RLoc p).
Proof.
  intros e H. destruct e; try discriminate.
  cbn [object_name] in H. apply andb_true_iff in H as [Plain Bound].
  apply negb_true_iff in Plain.
  match type of Bound with context [assoc ?x env] =>
    destruct (assoc x env) as [b|] eqn:Found; [destruct b|]; try discriminate end.
  all: split; [cbn [drops_self]; now rewrite Found|].
  all: split; [reflexivity|]. all: split; [reflexivity|].
  all: unfold local_role, argument_role, operand_of; cbn [act eval];
    rewrite Plain; unfold variable_named; rewrite Found; eexists; reflexivity.
Qed.

Lemma local_direct : forall e, object_name env e = true ->
  forall d s, direct_at d s (local_role e).
Proof.
  intros e H d s. destruct (named_role _ H) as [_ [_ [_ [p Run]]]].
  unfold direct_at, inspection. rewrite Run. split.
  - left. now exists (RLoc p).
  - intros r Eq. now injection Eq as <-.
Qed.

Lemma named_operands : forall es, forallb (object_name env) es = true ->
  actual_operands E sc env es = map local_role es /\ changing (map local_role es) = false.
Proof.
  induction es as [|e es IH]; intros All; [split; reflexivity|].
  apply andb_true_iff in All as [Obj Rest]. destruct (IH Rest) as [Args Same].
  destruct (named_role _ Obj) as [Keep [Tag [Spent _]]].
  split.
  - unfold actual_operands, call_roles in *. cbn [roles_in map]. now rewrite Keep,Args.
  - cbn [changing map]. now rewrite Tag,Spent.
Qed.

Lemma named_independent : forall es, forallb (object_name env) es = true ->
  interfere (actual_operands E sc env es) = false.
Proof.
  intros es All. destruct (named_operands es All) as [Args Same].
  rewrite Args. unfold interfere. rewrite Same. now destruct (concerned (map local_role es)) as [|[|]].
Qed.

Lemma named_pairs : forall ps es, forallb (fun p => is_reference (par_type p)) ps = true ->
  forallb (object_name env) es = true -> forall d s,
    Forall (ref_operand d s) (combine ps (map local_role es)).
Proof.
  induction ps as [|p ps IH]; intros [|e es] Refs Names d s; try solve [constructor].
  apply andb_true_iff in Refs as [Ref R]. apply andb_true_iff in Names as [Obj O].
  cbn [map combine]. constructor; [split; [exact Ref|now apply local_direct]|now apply IH].
Qed.
End Names.
