From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelNamedSites NativeKernelMemberOperands.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Paths.
Variable E : platform.
Variable sc : scope.
Variable env : environment.

Lemma checked_paths : forall es,
  forallb (path_name (object_name env)) es = true ->
  length (actual_operands E sc env es) = length es /\
  changing (actual_operands E sc env es) = false /\
  forall d s, Forall (direct_at d s) (actual_operands E sc env es).
Proof.
  induction es as [|e es IH]; intros Test.
  - split; [reflexivity|]. split; [reflexivity|]. intros. constructor.
  - apply andb_true_iff in Test as [Here Later].
    destruct (path_operand E sc env e Here) as [Keep [Tag [Spent Read]]].
    destruct (IH Later) as [Len [Same Good]].
    assert (Step : actual_operands E sc env (e::es) =
      local_role E sc env e :: actual_operands E sc env es).
    { unfold actual_operands, call_roles. cbn [roles_in]. now rewrite Keep. }
    rewrite Step. cbn [length changing]. rewrite Len,Tag,Spent. split; [reflexivity|].
    split; [assumption|]. intros. constructor; auto.
Qed.

Lemma paired_direct : forall d s ps us,
  forallb (fun p => is_reference (par_type p)) ps = true ->
  Forall (direct_at d s) us -> Forall (ref_operand d s) (combine ps us).
Proof.
  intros d s ps. induction ps as [|p ps IH]; intros [|u us] Refs Args; try solve [constructor].
  apply andb_true_iff in Refs as [Ref R]. inversion Args; subst.
  constructor; [now split|now apply IH].
Qed.
End Paths.

Definition field_site (p : site) :=
  match kernel_function (fst p) with
  | None => false
  | Some f => has_body f && named_signature f (snd p) && forallb (path_name bare_name) (snd p)
  end.

Theorem field_applicable : forall env i es, field_site (i,es) = true ->
  forallb (path_name (object_name env)) es = true ->
  exists f stmt ty, forall E sc d s, applicable E sc env i f stmt ty es d s.
Proof.
  intros env i es Test Names. unfold field_site in Test. cbn [fst snd] in Test.
  destruct (kernel_function i) as [f|] eqn:Def; [|discriminate].
  apply andb_true_iff in Test as [Site _].
  apply andb_true_iff in Site as [Body Sig]. unfold named_signature in Sig.
  rewrite !andb_true_iff in Sig. destruct Sig as [[[Free Len] Defaults] Refs].
  apply Nat.eqb_eq in Len, Defaults. unfold has_body in Body.
  destruct (fn_body f) as [stmt|] eqn:Stmt,
    (kind_of kernel_names (scope_of f) (fn_return f)) as [ty|] eqn:Ty; try discriminate.
  exists f,stmt,ty. intros E sc d s.
  destruct (checked_paths E sc env es Names) as [Arity [Same Direct]].
  constructor; try assumption.
  - congruence.
  - unfold interfere. rewrite Same. now destruct (concerned (actual_operands E sc env es)) as [|[|]].
  - apply paired_direct; auto.
Qed.

Definition field_sites := filter field_site direct_calls.
Definition multi_fields := filter (fun p => Nat.leb 2 (length (snd p))) field_sites.
Definition field_counts := (length field_sites, length multi_fields).

Theorem field_permutation : forall i es, In (i,es) field_sites ->
  forall env, forallb (path_name (object_name env)) es = true ->
  forall E sc pick d s,
    local_expression E sc env pick i es d s = ordinary_expression E sc env i es d s.
Proof.
  intros i es. unfold field_sites. generalize direct_calls. intros sites Inside env Names E sc pick d s.
  apply filter_In in Inside as [_ Site].
  destruct (field_applicable _ _ _ Site Names) as (f & stmt & ty & Ready).
  pose proof (Ready E sc d s) as H. destruct H as [Def Body Ty _ _ _ _ _].
  unfold local_expression. rewrite Def,Body,Ty. apply immediate_expression_exact. apply Ready.
Qed.

Lemma name_is_field_path : forall p, named_site p = true -> field_site p = true.
Proof.
  intros p. unfold named_site, field_site. destruct (kernel_function (fst p)); [|discriminate].
  rewrite !andb_true_iff, !forallb_forall.
  intros [Ready Names]. split; [assumption|]. intros e Inside.
  specialize (Names e Inside). destruct e; try discriminate. exact Names.
Qed.

Definition additional_paths := filter (fun p => negb (named_site p)) field_sites.

Lemma path_partition : Permutation field_sites (named_sites ++ additional_paths).
Proof.
  unfold additional_paths, field_sites, named_sites. generalize direct_calls. intros sites.
  induction sites as [|p sites IH]; [constructor|].
  cbn [filter]. destruct (named_site p) eqn:Named.
  - rewrite (name_is_field_path p Named). cbn [filter app]. rewrite Named.
    now apply perm_skip.
  - destruct (field_site p); [|assumption].
    cbn [filter]. rewrite Named. cbn [negb].
    eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Example field_inventory : field_counts = (23,23).
Proof. vm_compute. reflexivity. Qed.

Theorem additional_inventory : length additional_paths = 12.
Proof.
  pose proof (Permutation_length path_partition) as Len. rewrite length_app in Len.
  assert (Count : forall a b c x y : nat, a = b + c ->
    (a,x) = (23,23) -> (b,y) = (11,11) -> c = 12).
  { intros * Eq F N. injection N as A _. injection F as B _. lia. }
  exact (Count _ _ _ (length multi_fields) (length multi_named) Len field_inventory named_inventory).
Qed.
