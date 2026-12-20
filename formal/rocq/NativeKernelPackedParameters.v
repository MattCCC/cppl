From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelGroupedFunctions NativeKernelValueCut NativeKernelCrossDispatch NativeKernelValueScan NativeKernelEnabledCrossing NativeKernelAutomaticCrossing NativeKernelParameterGroups NativeKernelDividedDispatch NativeKernelDisjointPairs NativeKernelAdjacentReferences NativeKernelPairWidths NativeKernelPairInventory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The mixed-only policy prioritizes crossing checks over grouping
   adjacent references. Both use a fresh guard at each group. *)
Definition pack_widths N sc (mixed : bool) ps :=
  pair_widths (if mixed then mixed_pair N sc else allowed_pair N sc) ps.

Definition pack_request N sc mixed cut fallback ps : division :=
  let enter := automatic_choice N cut fallback in
  (map (fun n => (n,enter)) (pack_widths N sc mixed ps),enter).

Definition packs N mixed cut fallback : divide_parameters :=
  fun sc ps _ _ _ _ => pack_request N sc mixed cut fallback ps.

Definition pack_kernel mixed cut fallback : division_policy :=
  fun _ _ _ _ _ _ => packs kernel_names mixed cut fallback.

Lemma packed_sizes : forall N sc mixed cut fallback ps,
  map fst (fst (pack_request N sc mixed cut fallback ps)) = pack_widths N sc mixed ps.
Proof.
  intros. unfold pack_request. cbn [fst]. generalize (pack_widths N sc mixed ps).
  induction l as [|n l IH]; [reflexivity|]. cbn [map fst]. now rewrite IH.
Qed.

Theorem packed_all : forall N sc mixed cut fallback ps,
  fold_right Nat.add 0 (map fst (fst (pack_request N sc mixed cut fallback ps))) = length ps.
Proof. intros. rewrite packed_sizes. eapply lengths_total. apply scan_divides. Qed.

Theorem packed_best : forall N sc (mixed : bool) cut fallback ps ns,
  divides (if mixed then mixed_pair N sc else allowed_pair N sc) ps ns ->
  count_occ Nat.eq_dec ns 2 <=
    count_occ Nat.eq_dec (map fst (fst (pack_request N sc mixed cut fallback ps))) 2.
Proof. intros. rewrite packed_sizes. now apply scan_optimal. Qed.

Theorem packed_count : forall f mixed cut fallback,
  count_occ Nat.eq_dec (map fst (fst (pack_request kernel_names (scope_of f)
    mixed cut fallback (fn_params f)))) 2 =
  if mixed then mixed_number f else pair_number f.
Proof. intros. rewrite packed_sizes. unfold pack_widths. rewrite scan_maximum. now destruct mixed. Qed.

Theorem packed_execution : forall mixed cut fallback E i args d s,
  divided_kernel (pack_kernel mixed cut fallback) E i args d s = kernel E i args d s.
Proof. intros. apply divided_kernel_exact. Qed.

Theorem packed_exit : forall mixed cut fallback E i args s o,
  ends (divided_kernel (pack_kernel mixed cut fallback) E i args) s o <->
    ends (kernel E i args) s o.
Proof.
  intros. split; intros [n Run]; exists n; intros d Le; specialize (Run d Le).
  - now rewrite packed_execution in Run.
  - now rewrite packed_execution.
Qed.
