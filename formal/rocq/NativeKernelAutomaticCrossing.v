From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan NativeKernelEnabledCrossing.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Automatic.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.

Definition automatic_index ps :=
  match scan_value N sc ps with Some j => j | None => 0 end.

Lemma prefix_split : forall A (l r : list A) j, length l = j ->
  firstn j (l ++ r) = l /\ skipn j (l ++ r) = r.
Proof.
  intros A l. induction l as [|a l IH]; intros r j <-; [auto|].
  destruct (IH r _ eq_refl) as [L R]. cbn [length firstn skipn app]. now rewrite L,R.
Qed.

Definition attempt choose ps args env k s :=
  let j := automatic_index ps in
  try_cut N layout E sc choose (firstn j ps) (firstn j args)
    (skipn j ps) (skipn j args) env k s.

(* The automatically selected position cannot miss a feasible split. *)
Theorem automatic_hit : forall ps args p arg qs rs s,
  can_cross N sc ps args p arg qs rs s ->
  forall choose env k,
    exists m, attempt choose (ps ++ p::qs) (args ++ arg::rs) env k s = Some m.
Proof.
  intros * Ready choose env k. unfold attempt, automatic_index.
  rewrite (enabled_offset _ _ _ _ _ _ _ _ _ Ready).
  pose proof Ready as [_ [_ [_ [l [r [L _]]]]]].
  destruct (plan_parameters _ _ _ _ _ L) as [Len _].
  destruct (prefix_split _ ps (p::qs) _ Len) as [P Q].
  destruct (prefix_split _ args (arg::rs) _ eq_refl) as [A B].
  rewrite P,Q,A,B. apply cut_enabled. exact Ready.
Qed.

Theorem automatic_only : forall choose ps args env k s m,
  attempt choose ps args env k s = Some m ->
  exists left xs p arg right ys,
    ps = left ++ p::right /\ args = xs ++ arg::ys /\
    can_cross N sc left xs p arg right ys s.
Proof.
  intros * Test. unfold attempt in Test. set (j := automatic_index ps) in *.
  pose proof (firstn_skipn j ps) as P. pose proof (firstn_skipn j args) as A.
  destruct (skipn j ps) as [|p right], (skipn j args) as [|arg ys]; try discriminate.
  exists (firstn j ps),(firstn j args),p,arg,right,ys.
  split; [symmetry; exact P|]. split; [symmetry; exact A|].
  apply (proj1 (cut_enabled N layout E sc choose _ _ _ _ _ _ env k s)).
  now exists m.
Qed.

Theorem automatic_miss : forall choose ps args env k s,
  attempt choose ps args env k s = None ->
  forall left xs p arg right ys, ps = left ++ p::right -> args = xs ++ arg::ys ->
    ~ can_cross N sc left xs p arg right ys s.
Proof.
  intros * Miss left xs p arg right ys -> -> Ready.
  destruct (automatic_hit _ _ _ _ _ _ _ Ready choose env k) as [m Eq]. congruence.
Qed.
End Automatic.

Definition automatic_choice N cut fallback : after_defaults :=
  fun sc ps _ _ _ _ => BindingRequest (automatic_index N sc ps) cut fallback.

Definition automatic_orders cut fallback : cross_policy :=
  fun _ _ _ _ _ => automatic_choice kernel_names cut fallback.
