From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition cut_choice := forall (plan : list named_parameter) (s : state),
  { parts : list named_parameter * list named_parameter |
    Permutation plan (fst parts ++ snd parts) }.

Definition put_first : cut_choice :=
  fun plan _ => exist _ ([],plan) (Permutation_refl plan).

Definition put_last : cut_choice.
Proof.
  intros plan s. exists (plan,[]). cbn [fst snd]. now rewrite app_nil_r.
Defined.

Definition reverse_at (n : nat) : cut_choice.
Proof.
  intros plan s. exists (firstn n (rev plan),skipn n (rev plan)).
  cbn [fst snd]. rewrite firstn_skipn. apply Permutation_rev.
Defined.

Section Cut.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.
Variable choose : cut_choice.

Definition try_cut ps args qs rs env (k : environment -> exec rv) s : option (exec rv) :=
  match qs,rs with
  | p::tail,arg::rest =>
    match reference_plan N sc ps args, reference_plan N sc tail rest,
          resolved N sc (par_type p), is_reference (par_type p) with
    | Some l,Some r,Some ty,false =>
      if transferable s ty arg l r then
        let parts := proj1_sig (choose (l ++ r) s) in
        Some (shifted_slot E layout l r (par_name p) ty (into E layout ty arg)
          env k (fst parts) (snd parts))
      else None
    | _,_,_,_ => None
    end
  | _,_ => None
  end.

Lemma cut_exact : forall ps args qs rs env k d s m,
  try_cut ps args qs rs env k s = Some m ->
  m d s = bind_params N layout E sc (ps ++ qs) (args ++ rs) env k d s.
Proof.
  intros ps args [|p tail] [|arg rest] env k d s m Take; try discriminate.
  unfold try_cut in Take.
  destruct (reference_plan N sc ps args) as [l|] eqn:L,
    (reference_plan N sc tail rest) as [r|] eqn:R,
    (resolved N sc (par_type p)) as [ty|] eqn:Ty,
    (is_reference (par_type p)) eqn:Ref; try discriminate.
  destruct (transferable s ty arg l r) eqn:Ok; [|discriminate].
  injection Take as <-.
  exact (checked_shift _ _ _ _ _ _ _ _ _ _ _ _ L R Ty Ref
    _ _ _ _ _ d _ Ok (proj2_sig (choose (l ++ r) s))).
Qed.

Definition cut_params (fallback : segment_policy) j ps args env (k : environment -> exec rv) : exec rv :=
  fun d s => match try_cut (firstn j ps) (firstn j args) (skipn j ps) (skipn j args) env k s with
    | Some m => m d s
    | None => grouped_params N layout E fallback sc ps args env k d s
    end.

Theorem cut_params_exact : forall fallback j ps args env k d s,
  cut_params fallback j ps args env k d s = bind_params N layout E sc ps args env k d s.
Proof.
  intros. unfold cut_params.
  destruct (try_cut _ _ _ _ _ _ _) as [m|] eqn:Attempt.
  - rewrite (cut_exact _ _ _ _ _ _ d _ _ Attempt). now rewrite !firstn_skipn.
  - apply grouped_params_exact.
Qed.
End Cut.
