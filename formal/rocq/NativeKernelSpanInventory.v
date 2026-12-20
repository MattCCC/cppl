From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut NativeKernelMoveCrossing NativeKernelAutomaticCrossing
  NativeKernelParameterGroups NativeKernelGroupedFunctions NativeKernelMovingParameters NativeKernelDividedDispatch NativeKernelComposedInitialization NativeKernelSpanConversion NativeKernelSpanCrossing NativeKernelComposedDispatch NativeKernelSpanSchedule NativeKernelPairInventory NativeKernelPairWidths
  NativeKernelDisjointPairs NativeKernelPackedParameters.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition span_arg N sc p :=
  negb (is_reference (par_type p)) &&
  match resolved N sc (par_type p) with Some RSpan => true | _ => false end.

Definition span_pair N sc a b :=
  (span_arg N sc a && resolved_ref N sc b) || (resolved_ref N sc a && span_arg N sc b).

Definition with_spans N sc a b := allowed_pair N sc a b || span_pair N sc a b.

Lemma pair_extension : forall N sc xs n,
  pairing (allowed_pair N sc) xs n -> pairing (with_spans N sc) xs n.
Proof.
  intros * P. induction P.
  - apply no_pairs.
  - now apply skip_one.
  - apply use_pair; [unfold with_spans; now rewrite H|assumption].
Qed.

Theorem count_extension : forall N sc xs,
  pair_count (allowed_pair N sc) xs <= pair_count (with_spans N sc) xs.
Proof. intros. apply greatest_pairing. apply pair_extension. apply realized_pairing. Qed.

Definition combined_groups N layout E sc ps cut fallback :=
  let check := full_group N layout E cut fallback in
  assemble_groups N layout E
    (map (fun n => (n,check)) (pair_widths (with_spans N sc) ps)) check.

Definition combined_policy E cut fallback : composed_policy E :=
  fun _ _ _ _ _ _ => choose_group kernel_names kernel_layout E
    (fun sc ps _ _ _ _ => combined_groups kernel_names kernel_layout E sc ps cut fallback).

Theorem combined_execution : forall E cut fallback i args d s,
  composed_kernel E (combined_policy E cut fallback) i args d s = kernel E i args d s.
Proof. intros. apply composed_result. Qed.

Theorem combined_optimal : forall N sc ps ns, divides (with_spans N sc) ps ns ->
  count_occ Nat.eq_dec ns 2 <=
    count_occ Nat.eq_dec (pair_widths (with_spans N sc) ps) 2.
Proof. intros. now apply scan_optimal. Qed.

Definition span_number f := pair_count (span_pair kernel_names (scope_of f)) (fn_params f).
Definition combined_number f := pair_count (with_spans kernel_names (scope_of f)) (fn_params f).
Definition combined_candidates :=
  filter (fun e => Nat.ltb 0 (combined_number (snd e))) executable_bodies.
Definition span_totals :=
  (length combined_candidates,
   length (filter (fun e => Nat.ltb 0 (span_number (snd e))) executable_bodies),
   fold_right Nat.add 0 (map (fun e => combined_number (snd e)) executable_bodies)).
Theorem prior_included : forall id f,
  In (id,f) pair_candidates -> In (id,f) combined_candidates.
Proof.
  intros id f. unfold pair_candidates, combined_candidates.
  generalize executable_bodies. intros fs Inside. rewrite !filter_In in *.
  destruct Inside as [Member Old]. split; [assumption|].
  apply Nat.ltb_lt. apply Nat.ltb_lt in Old. eapply Nat.lt_le_trans; [exact Old|apply count_extension].
Qed.

Theorem span_only_gain : forall f, pair_number f = 0 ->
  combined_number f = span_number f.
Proof.
  intros f None. unfold pair_number in None. unfold combined_number,span_number.
  generalize dependent (fn_params f). intros ps. revert ps.
  fix IH 1. intros [|a ps] None; [reflexivity|].
  assert (Tail : pair_count (allowed_pair kernel_names (scope_of f)) ps = 0).
  { pose proof (count_step (allowed_pair kernel_names (scope_of f)) ps a). lia. }
  pose proof (IH ps Tail) as Later. destruct ps as [|b ps]; [reflexivity|].
  rewrite count_cons in None. rewrite (count_cons (with_spans _ _) a b ps).
  rewrite (count_cons (span_pair _ _) a b ps).
  destruct (allowed_pair kernel_names (scope_of f) a b) eqn:No; [discriminate|].
  unfold with_spans at 1. rewrite No. cbn [orb].
  destruct (span_pair kernel_names (scope_of f) a b); [|assumption].
  f_equal. apply IH. pose proof (count_step (allowed_pair kernel_names (scope_of f)) ps b). lia.
Qed.

Example span_inventory : span_totals = (92,6,105).
Proof. vm_compute. reflexivity. Qed.
