From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut NativeKernelMoveCrossing NativeKernelAutomaticCrossing
  NativeKernelParameterGroups NativeKernelGroupedFunctions NativeKernelMovingParameters NativeKernelDividedDispatch NativeKernelComposedInitialization
  NativeKernelPackedParameters NativeKernelPairWidths NativeKernelPairInventory.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition composed_policy (E : platform) :=
  nat -> nat -> positive -> func -> list rv -> state ->
  initialization kernel_names kernel_layout E.

(* A moving and a nonmoving group may alternate. Each decision sees
   the current parameters, after any default expressions have run. *)
Definition moving_pack E mixed pick fallback : composed_policy E :=
  fun _ _ _ _ _ _ =>
    choose_group kernel_names kernel_layout E (fun sc ps _ _ _ _ =>
      let move := move_params kernel_names kernel_layout E pick fallback in
      assemble_groups kernel_names kernel_layout E
        (map (fun n => (n,move)) (pack_widths kernel_names sc mixed ps)) move).

Fixpoint composed_at E (select : composed_policy E) depth i args : exec rv :=
  match depth with
  | O => diverge
  | S j =>
    match kernel_function i with
    | None => undefined
    | Some f => fun d s =>
        with_binder kernel_names kernel_global kernel_layout E kernel_tables
          (composed_at E select j) f args
          (enter kernel_names kernel_layout E (select j d i f args s)) d s
    end
  end.

Theorem composed_depth : forall E select depth d,
  same_at d (composed_at E select depth) (kernel_at E depth).
Proof.
  intros E select depth. induction depth as [|j IH]; intros d i args s; [reflexivity|].
  transitivity (kernel_body E (composed_at E select j) i args d s).
  - cbn [composed_at]. unfold kernel_body. destruct (kernel_function i); [apply group_function|reflexivity].
  - exact (body_congruence E _ _ _ (IH d) i args s).
Qed.

Definition composed_kernel E select i args : exec rv := fun d => composed_at E select d i args d.

Theorem composed_result : forall E select i args d s,
  composed_kernel E select i args d s = kernel E i args d s.
Proof. intros. exact (composed_depth _ _ d d i args s). Qed.

Theorem composed_termination : forall E select i args s o,
  ends (composed_kernel E select i args) s o <-> ends (kernel E i args) s o.
Proof.
  intros. split; intros [n Run]; exists n; intros d Le; specialize (Run d Le).
  - now rewrite composed_result in Run.
  - now rewrite composed_result.
Qed.

Theorem composed_deeper : forall E select i args d s o,
  composed_kernel E select i args d s = Some o ->
  forall other j, d <= j -> composed_kernel E other i args j s = Some o.
Proof. intros * Run other j Le. rewrite composed_result in *. eapply kernel_deeper; eassumption. Qed.

Theorem moving_pack_matches : forall E mixed cut fallback i args d s,
  composed_kernel E (moving_pack E mixed cut fallback) i args d s =
    divided_kernel (pack_kernel mixed cut fallback) E i args d s.
Proof. intros. now rewrite composed_result, divided_kernel_exact. Qed.
