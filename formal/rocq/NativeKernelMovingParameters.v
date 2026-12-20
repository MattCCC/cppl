From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut NativeKernelMoveCrossing NativeKernelAutomaticCrossing
  NativeKernelParameterGroups NativeKernelGroupedFunctions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Move.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.
Variable choose : cut_choice.

Definition approved s arg l r :=
  let parts := proj1_sig (choose (l ++ r) s) in
  move_safe s arg l r (fst parts) (snd parts).

Lemma accepted_before : forall s ty arg l r, transferable s ty arg l r = true ->
  approved s arg l r = true.
Proof.
  intros * Old. exact (prior_transfer s ty arg l r _ _ (proj2_sig (choose (l ++ r) s)) Old).
Qed.

Definition attempt_move ps args qs rs env (k : environment -> exec rv) s : option (exec rv) :=
  match qs,rs with
  | p::tail,arg::rest =>
    match reference_plan N sc ps args, reference_plan N sc tail rest,
          resolved N sc (par_type p), is_reference (par_type p) with
    | Some l,Some r,Some ty,false =>
      if (match ty with RSpan => false | _ => true end && approved s arg l r)%bool then
        let parts := proj1_sig (choose (l ++ r) s) in
        Some (shifted_slot E layout l r (par_name p) ty (into E layout ty arg)
          env k (fst parts) (snd parts))
      else None
    | _,_,_,_ => None
    end
  | _,_ => None
  end.

Theorem old_attempt_kept : forall ps args qs rs env k s m,
  try_cut N layout E sc choose ps args qs rs env k s = Some m ->
  attempt_move ps args qs rs env k s = Some m.
Proof.
  intros ps args [|p tail] [|arg rest] env k s m Take; try discriminate.
  unfold try_cut in Take. unfold attempt_move.
  destruct (reference_plan N sc ps args) as [l|],
    (reference_plan N sc tail rest) as [r|],
    (resolved N sc (par_type p)) as [ty|],
    (is_reference (par_type p)); try discriminate.
  destruct (transferable s ty arg l r) eqn:Ok; [|discriminate].
  rewrite (accepted_before _ _ _ _ _ Ok). apply transferable_exact in Ok as [NotSpan _].
  destruct ty; try contradiction; exact Take.
Qed.

Lemma attempt_move_exact : forall ps args qs rs env k d s m,
  attempt_move ps args qs rs env k s = Some m ->
  m d s = bind_params N layout E sc (ps ++ qs) (args ++ rs) env k d s.
Proof.
  intros ps args [|p tail] [|arg rest] env k d s m Take; try discriminate.
  unfold attempt_move in Take.
  destruct (reference_plan N sc ps args) as [l|] eqn:L,
    (reference_plan N sc tail rest) as [r|] eqn:R,
    (resolved N sc (par_type p)) as [ty|] eqn:Ty,
    (is_reference (par_type p)) eqn:Ref; try discriminate.
  destruct (match ty with RSpan => false | _ => true end && approved s arg l r)%bool
    eqn:Ok; [|discriminate].
  apply andb_true_iff in Ok as [NoSpan Check]. injection Take as <-.
  assert (NonSpan : ty <> RSpan) by (intros ->; discriminate).
  exact (move_parameters _ _ _ _ _ _ _ _ _ _ _ _ L R Ty Ref NonSpan
    _ _ _ _ _ d _ (proj2_sig (choose (l ++ r) s)) Check).
Qed.

Definition checked_moves fallback ps args env (k : environment -> exec rv) : exec rv :=
  let j := automatic_index N sc ps in
  fun d s => match attempt_move (firstn j ps) (firstn j args) (skipn j ps) (skipn j args) env k s with
    | Some m => m d s
    | None => grouped_params N layout E fallback sc ps args env k d s
    end.

Theorem checked_moves_exact : forall fallback ps args env k d s,
  checked_moves fallback ps args env k d s = bind_params N layout E sc ps args env k d s.
Proof.
  intros. unfold checked_moves. destruct (attempt_move _ _ _ _ _ _ _) as [m|] eqn:Attempt.
  - rewrite (attempt_move_exact _ _ _ _ _ _ d _ _ Attempt). now rewrite !firstn_skipn.
  - apply grouped_params_exact.
Qed.
End Move.
