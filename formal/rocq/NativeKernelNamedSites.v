From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition named_signature f (es : list expr) :=
  (String.eqb (fn_class f) "" || fn_static f) &&
  Nat.eqb (length (fn_params f)) (length es) &&
  Nat.eqb (length (fn_defaults f)) (length (fn_params f)) &&
  forallb (fun p => is_reference (par_type p)) (fn_params f).

Definition local_call env (p : site) :=
  match kernel_function (fst p) with
  | None => false
  | Some f => has_body f && named_signature f (snd p) && forallb (object_name env) (snd p)
  end.

Theorem local_applicable : forall env i es, local_call env (i,es) = true ->
  exists f stmt ty, forall E sc d s, applicable E sc env i f stmt ty es d s.
Proof.
  intros env i es Test. unfold local_call in Test. cbn [fst snd] in Test.
  destruct (kernel_function i) as [f|] eqn:Def; [|discriminate].
  apply andb_true_iff in Test as [Site Names].
  apply andb_true_iff in Site as [Body Sig]. unfold named_signature in Sig.
  rewrite !andb_true_iff in Sig. destruct Sig as [[[Free Len] Defaults] Refs].
  apply Nat.eqb_eq in Len, Defaults. unfold has_body in Body.
  destruct (fn_body f) as [stmt|] eqn:Stmt,
    (kind_of kernel_names (scope_of f) (fn_return f)) as [ty|] eqn:Ty; try discriminate.
  exists f,stmt,ty. intros E sc d s. constructor; try assumption.
  - rewrite (proj1 (named_operands E sc env es Names)), length_map. exact Len.
  - now apply named_independent.
  - rewrite (proj1 (named_operands E sc env es Names)). now apply named_pairs.
Qed.

Definition local_expression E sc env pick i es :=
  match kernel_function i with
  | Some f =>
    match fn_body f, kind_of kernel_names (scope_of f) (fn_return f) with
    | Some stmt,Some ty => immediate_expression E sc env pick i f stmt ty es
    | _,_ => undefined
    end
  | None => undefined
  end.

Theorem local_expression_exact : forall env i es, local_call env (i,es) = true ->
  forall E sc pick d s,
    local_expression E sc env pick i es d s = ordinary_expression E sc env i es d s.
Proof.
  intros * Test E sc pick d s. destruct (local_applicable _ _ _ Test) as (f & stmt & ty & Ready).
  pose proof (Ready E sc d s) as H. destruct H as [Def Body Ty _ _ _ _ _].
  unfold local_expression. rewrite Def,Body,Ty. apply immediate_expression_exact. apply Ready.
Qed.

Definition bare_name e :=
  match e with EId x _ => negb (String.eqb x "std::is_same_v") | _ => false end.

Definition named_site (p : site) :=
  match kernel_function (fst p) with
  | None => false
  | Some f => has_body f && named_signature f (snd p) && forallb bare_name (snd p)
  end.
Definition named_sites := filter named_site direct_calls.
Definition multi_named := filter (fun p => Nat.leb 2 (length (snd p))) named_sites.
Definition named_counts := (length named_sites, length multi_named).
Lemma local_site_exact : forall env p,
  local_call env p = true <->
  named_site p = true /\ forallb (object_name env) (snd p) = true.
Proof.
  intros env p. unfold local_call,named_site.
  destruct (kernel_function (fst p)) as [f|]; [|intuition discriminate].
  assert (Names : forallb (object_name env) (snd p) = true -> forallb bare_name (snd p) = true).
  { rewrite !forallb_forall. intros Good e InE. specialize (Good e InE).
    destruct e; try discriminate. apply andb_true_iff in Good. exact (proj1 Good). }
  rewrite !andb_true_iff. tauto.
Qed.

Theorem named_permutation : forall i es, In (i,es) named_sites ->
  forall env, forallb (object_name env) es = true ->
  forall E sc pick d s,
    local_expression E sc env pick i es d s = ordinary_expression E sc env i es d s.
Proof.
  intros i es. unfold named_sites. generalize direct_calls. intros sites Inside env Names E sc pick d s.
  apply filter_In in Inside as [_ Site]. apply local_expression_exact. apply local_site_exact. auto.
Qed.

Example named_inventory : named_counts = (11,11).
Proof. vm_compute. reflexivity. Qed.
