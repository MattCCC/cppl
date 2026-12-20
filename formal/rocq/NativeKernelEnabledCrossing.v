From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Selection.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.

(* Success depends only on the argument list, declarations and
   caller memory. No body evaluation or policy prediction is needed. *)
Definition can_cross ps args p arg qs rs s :=
  plain_value N sc p = true /\ safe_argument s arg = true /\
  below (next s) (memory s) /\
  exists l r, reference_plan N sc ps args = Some l /\
    reference_plan N sc qs rs = Some r /\ live_plan s (l ++ r).

Theorem cut_enabled : forall choose ps args p arg qs rs env k s,
  (exists m, try_cut N layout E sc choose ps args (p::qs) (arg::rs) env k s = Some m)
  <-> can_cross ps args p arg qs rs s.
Proof.
  intros. unfold can_cross, try_cut. rewrite plain_value_exact. split.
  - intros [m Test].
    destruct (reference_plan N sc ps args) as [l|] eqn:L,
      (reference_plan N sc qs rs) as [r|] eqn:R,
      (resolved N sc (par_type p)) as [ty|] eqn:Ty,
      (is_reference (par_type p)) eqn:Ref; try discriminate.
    destruct (transferable s ty arg l r) eqn:Ok; [|discriminate].
    apply transferable_exact in Ok as [NotSpan [Safe [B Live]]].
    split; [split; [reflexivity|now exists ty]|].
    split; [exact Safe|]. split; [exact B|]. now exists l,r.
  - intros [[Plain [ty [Ty NotSpan]]] [Safe [B [l [r [L [R Live]]]]]]].
    rewrite L,R,Ty,Plain.
    rewrite (proj2 (transferable_exact s ty arg l r)
      (conj NotSpan (conj Safe (conj B Live)))). eexists. reflexivity.
Qed.

Lemma plan_parameters : forall ps args plan,
  reference_plan N sc ps args = Some plan ->
  length ps = length args /\ forallb (resolved_ref N sc) ps = true.
Proof.
  intros * Run. destruct (proj1 (plan_exists _ _ _ _) (ex_intro _ plan Run)) as [L [P _]].
  auto.
Qed.

Lemma enabled_offset : forall ps args p arg qs rs s,
  can_cross ps args p arg qs rs s ->
  scan_value N sc (ps ++ p::qs) = Some (length args).
Proof.
  intros * [P [_ [_ [l [r [L [R _]]]]]]].
  destruct (plan_parameters _ _ _ L) as [Len Left].
  destruct (plan_parameters _ _ _ R) as [_ Right].
  apply scan_value_exact. exists ps,p,qs. auto.
Qed.

Lemma enabled_unique : forall ps args p arg qs rs s ps' args' p' arg' qs' rs' t,
  ps ++ p::qs = ps' ++ p'::qs' ->
  can_cross ps args p arg qs rs s -> can_cross ps' args' p' arg' qs' rs' t ->
  length args = length args'.
Proof.
  intros * Same A B. pose proof (enabled_offset _ _ _ _ _ _ _ A) as At.
  rewrite Same,(enabled_offset _ _ _ _ _ _ _ B) in At. congruence.
Qed.

Theorem enabled_choice : forall ps args p arg qs rs s,
  can_cross ps args p arg qs rs s ->
  forall choose env k, exists m,
    try_cut N layout E sc choose ps args (p::qs) (arg::rs) env k s = Some m /\
    forall d, m d s =
      bind_params N layout E sc (ps ++ p::qs) (args ++ arg::rs) env k d s.
Proof.
  intros * Good choose env k.
  destruct (proj2 (cut_enabled choose ps args p arg qs rs env k s) Good) as [m Test].
  exists m. split; [exact Test|]. intros. eapply cut_exact. exact Test.
Qed.
End Selection.
