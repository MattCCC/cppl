From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore NativeKernelLateReferences NativeKernelValueCut NativeKernelMoveCrossing NativeKernelAutomaticCrossing
  NativeKernelParameterGroups NativeKernelGroupedFunctions NativeKernelMovingParameters NativeKernelDividedDispatch NativeKernelComposedInitialization.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma still_part : forall p st d s t q, part p st d s = Some (Returned t q) ->
  t = s.
Proof.
  intros * Run. unfold part in Run. destruct (lookup (root p) (memory s)) as [c|];
    [destruct (current p c)|]; try discriminate. now injection Run as <- _.
Qed.

Lemma stable_part : forall p st, still_memory (part p st).
Proof.
  intros p st d s t q Run. rewrite (still_part _ _ _ _ _ _ Run). split; auto.
Qed.

(* A span formed from a location or xvalue borrows the vector
   directly. It does not execute the aggregate-move store. *)
Theorem span_unchanged : forall E layout arg, still_memory (into E layout RSpan arg).
Proof.
  intros E layout [v|p|p].
  - change (still_memory (chain (obtain E (RVal v)) (initialize E layout RSpan))).
    apply still_chain; [apply still_obtain_value|apply still_initialize].
  - cbn [into]. apply still_chain; [apply still_load|].
    intros w. destruct w; first [apply still_undefined | apply still_ret |
      apply still_chain; [apply stable_part|intros; apply still_ret]].
  - cbn [into]. apply still_chain; [apply still_load|].
    intros w. destruct w; first [apply still_undefined | apply still_ret |
      apply still_chain; [apply stable_part|intros; apply still_ret]].
Qed.

Lemma extended_bound : forall s v,
  below (next s) (memory s) -> below (next (extended s v)) (memory (extended s v)).
Proof.
  intros s v Bound. cbn [extended next memory]. apply below_cons; [|lia].
  eapply below_later; [exact Bound|lia].
Qed.

Definition span_start (s t : state) :=
  below (next t) (memory t) /\ extends (memory s) (memory t).

Lemma span_start_live : forall s t plan, span_start s t ->
  live_plan s plan -> live_plan t plan.
Proof. intros * [_ Ext] Live. eapply live_later; eassumption. Qed.

Theorem span_lifetime : forall arg d s (k h : rv -> exec rv),
  below (next s) (memory s) ->
  (forall r t, span_start s t -> k r d t = h r d t) ->
  spanned arg k d s = spanned arg h d s.
Proof.
  intros arg d s k h B Same.
  assert (Self : span_start s s) by (split; [exact B|apply extends_refl]).
  destruct arg as [v|p|p]; try solve [apply Same; exact Self].
  destruct v; try solve [apply Same; exact Self].
  cbn [spanned]. rewrite <- !opened_value. unfold close_value.
  rewrite Same; [reflexivity|]. split; [now apply extended_bound|now apply extend_slot].
Qed.
