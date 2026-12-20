From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut NativeKernelMoveCrossing NativeKernelAutomaticCrossing
  NativeKernelParameterGroups NativeKernelGroupedFunctions NativeKernelMovingParameters NativeKernelDividedDispatch NativeKernelComposedInitialization NativeKernelSpanConversion.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Section Span.
Variable E : platform.
Variable layout : sym -> option (list (sym * rty * option value)).
Variables l r : list named_parameter.
Variable x : string.
Variable arg : rv.
Variable env : environment.
Variable k : environment -> exec rv.

(* The backing vector, when needed, is alive around the entire
   parameter cell. A change of order never splits the two lifetimes. *)
Definition ordinary_span :=
  bind_named E layout l env (fun e =>
    spanned arg (fun src =>
      chain (into E layout RSpan src) (fun v =>
        with_cell v (fun p => bind_named E layout r ((x,BObj RSpan p)::e) k)))).

Definition reordered_span early late :=
  bind_named E layout early [] (fun _ =>
    spanned arg (fun src =>
      chain (into E layout RSpan src) (fun v =>
        with_cell v (fun p => bind_named E layout late []
          (fun _ => k (assembled l r x RSpan env p)))))).

Theorem span_exchange : forall early late d s,
  Permutation (l ++ r) (early ++ late) ->
  below (next s) (memory s) -> live_plan s (l ++ r) ->
  reordered_span early late d s = ordinary_span d s.
Proof.
  intros * Order B Live. pose proof (live_reorder _ _ _ Order Live) as New.
  apply live_split in Live as [L R]. apply live_split in New as [A F].
  unfold reordered_span,ordinary_span.
  rewrite (activate_live _ _ A), (activate_live _ _ L).
  apply span_lifetime; [assumption|]. intros src t Start.
  pose proof (still_keep _ (span_unchanged E layout src) d t (proj1 Start)) as Keep.
  unfold chain. destruct (into E layout RSpan src d t) as [[u v| | |]|] eqn:Run; try reflexivity.
  rewrite <- !opened_value. unfold close_value.
  rewrite (activate_live _ _ (live_after_conversion _ _ _ _ _ _
    (span_start_live _ _ _ Start F) Keep Run)).
  rewrite (activate_live _ _ (live_after_conversion _ _ _ _ _ _
    (span_start_live _ _ _ Start R) Keep Run)).
  reflexivity.
Qed.
End Span.

Section Source.
Variable N : names.
Variable layout : sym -> option (list (sym * rty * option value)).
Variable E : platform.
Variable sc : scope.

Theorem span_parameters : forall ps args l qs rs r p,
  reference_plan N sc ps args = Some l -> reference_plan N sc qs rs = Some r ->
  resolved N sc (par_type p) = Some RSpan -> is_reference (par_type p) = false ->
  forall arg env (k : environment -> exec rv) d s,
  bind_params N layout E sc (ps ++ p::qs) (args ++ arg::rs) env k d s =
    ordinary_span E layout l r (par_name p) arg env k d s.
Proof.
  intros * L R TypeOf Plain arg env k d s.
  rewrite (split_planned _ _ _ _ _ _ _ L). unfold ordinary_span.
  apply named_pointwise. intros. cbn [bind_params]. unfold declare. rewrite TypeOf, Plain.
  apply span_pointwise. intros. apply chain_pointwise. intros. apply receiver_pointwise. intros.
  rewrite (captured_reference_plan _ _ _ _ _ R). apply named_sequence.
Qed.

Theorem shifted_span : forall ps args l qs rs r p,
  reference_plan N sc ps args = Some l -> reference_plan N sc qs rs = Some r ->
  resolved N sc (par_type p) = Some RSpan -> is_reference (par_type p) = false ->
  forall arg env (k : environment -> exec rv) early late d s,
  Permutation (l ++ r) (early ++ late) -> fits_clock s = true ->
  test_plan s (l ++ r) = true ->
  reordered_span E layout l r (par_name p) arg env k early late d s =
    bind_params N layout E sc (ps ++ p::qs) (args ++ arg::rs) env k d s.
Proof.
  intros * L R TypeOf Plain arg env k early late d s Order Clock Test.
  rewrite (span_parameters _ _ _ _ _ _ _ L R TypeOf Plain).
  apply span_exchange; [exact Order|now apply fits_bound|now apply test_plan_exact].
Qed.
End Source.
