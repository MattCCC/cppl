From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut NativeKernelMoveCrossing NativeKernelAutomaticCrossing
  NativeKernelParameterGroups NativeKernelGroupedFunctions NativeKernelMovingParameters NativeKernelDividedDispatch NativeKernelComposedInitialization NativeKernelSpanConversion NativeKernelSpanCrossing NativeKernelComposedDispatch.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Fixpoint leading_refs (ps : list param) : nat :=
  match ps with
  | [] => 0
  | p::tail => if is_reference (par_type p) then S (leading_refs tail) else 0
  end.

Lemma leading_position : forall ps p tail,
  forallb (fun q => is_reference (par_type q)) ps = true ->
  is_reference (par_type p) = false ->
  leading_refs (ps ++ p::tail) = length ps.
Proof.
  induction ps as [|a ps IH]; intros p tail All Value.
  - cbn [app leading_refs]. now rewrite Value.
  - apply andb_true_iff in All as [A R]. cbn [app leading_refs length].
    now rewrite A, (IH p tail R Value).
Qed.

Section Span.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.
Variable choose : cut_choice.

Definition try_span ps args qs rs env (k : environment -> exec rv) s : option (exec rv) :=
  match qs,rs with
  | p::tail,arg::rest =>
    match reference_plan N sc ps args, reference_plan N sc tail rest,
          resolved N sc (par_type p), is_reference (par_type p) with
    | Some l,Some r,Some RSpan,false =>
      if (fits_clock s && test_plan s (l ++ r))%bool then
        let parts := proj1_sig (choose (l ++ r) s) in
        Some (reordered_span E layout l r (par_name p) arg env k (fst parts) (snd parts))
      else None
    | _,_,_,_ => None
    end
  | _,_ => None
  end.

Lemma try_span_exact : forall ps args qs rs env k d s m,
  try_span ps args qs rs env k s = Some m ->
  m d s = bind_params N layout E sc (ps ++ qs) (args ++ rs) env k d s.
Proof.
  intros ps args [|p tail] [|arg rest] env k d s m Take; try discriminate.
  unfold try_span in Take.
  destruct (reference_plan N sc ps args) as [l|] eqn:L; [|discriminate].
  destruct (reference_plan N sc tail rest) as [r|] eqn:R; [|discriminate].
  destruct (resolved N sc (par_type p)) as [ty|] eqn:Ty; [|discriminate].
  destruct ty; try discriminate.
  destruct (is_reference (par_type p)) eqn:Ref; [discriminate|].
  destruct (fits_clock s && test_plan s (l ++ r)) eqn:Ok; [|discriminate].
  apply andb_true_iff in Ok as [Clock Live]. injection Take as <-.
  exact (shifted_span _ _ _ _ _ _ _ _ _ _ _ L R Ty Ref
    _ _ _ _ _ d _ (proj2_sig (choose (l ++ r) s)) Clock Live).
Qed.

Definition span_or_move fallback ps args env (k : environment -> exec rv) : exec rv :=
  let j := leading_refs ps in
  fun d s => match try_span (firstn j ps) (firstn j args) (skipn j ps) (skipn j args) env k s with
    | Some m => m d s
    | None => checked_moves N layout E sc choose fallback ps args env k d s
    end.

Theorem span_or_move_exact : forall fallback ps args env k d s,
  span_or_move fallback ps args env k d s = bind_params N layout E sc ps args env k d s.
Proof.
  intros. unfold span_or_move. destruct (try_span _ _ _ _ _ _ _) as [m|] eqn:Attempt.
  - rewrite (try_span_exact _ _ _ _ _ _ d _ _ Attempt). now rewrite !firstn_skipn.
  - apply checked_moves_exact.
Qed.
End Span.

Definition full_group N layout E cut fallback : initialization N layout E :=
  InitParams N layout E (fun sc => span_or_move N layout E sc cut fallback)
    (fun sc => span_or_move_exact N layout E sc cut fallback).
