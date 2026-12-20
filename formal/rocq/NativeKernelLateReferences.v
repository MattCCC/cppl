From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck NativeKernelArgumentStore.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The early references are checked against the initial heap. Only
   references actually bound after conversion need its post-store.
   If no store is possible then the conversion cannot return. *)
Definition late_valid (s : state) arg plan :=
  match after_argument (memory s) arg with
  | None => true
  | Some M => test_plan (State M (next s)) plan
  end.

Lemma late_exact : forall s arg plan, late_valid s arg plan = true <->
  forall M, after_argument (memory s) arg = Some M -> live_plan (State M (next s)) plan.
Proof.
  intros s arg plan. unfold late_valid.
  destruct (after_argument (memory s) arg) as [M|].
  - rewrite test_plan_exact. split; [intros Good U Eq; now injection Eq as <-|auto].
  - split; [intros M U Bad; discriminate|reflexivity].
Qed.

Lemma late_pair : forall s arg l r, late_valid s arg (l ++ r) =
  (late_valid s arg l && late_valid s arg r)%bool.
Proof.
  intros. unfold late_valid. destruct (after_argument (memory s) arg);
    [apply test_join|reflexivity].
Qed.

Lemma roots_preserved : forall s p plan,
  live_plan s plan ->
  Forall (fun item => root (snd (snd item)) <> root p) plan ->
  late_valid s (RMove p) plan = true.
Proof.
  intros * Live Apart. apply late_exact. intros M Post.
  unfold live_plan in *. rewrite Forall_forall in *. intros a Here.
  destruct (Live a Here) as [Any|(v & Fetch & Typed)].
  - now left.
  - right. exists v. split; [|exact Typed]. cbn [memory].
    exact (eq_trans (after_disjoint _ _ _ _ Post (Apart a Here)) Fetch).
Qed.

Lemma scalar_preserved : forall s arg plan,
  safe_argument s arg = true -> live_plan s plan -> late_valid s arg plan = true.
Proof.
  intros s [v|p|p] plan Safe Live; apply late_exact; intros M Post.
  - now injection Post as <-.
  - now injection Post as <-.
  - cbn [after_argument] in Post. cbn [safe_argument] in Safe.
    destruct (fetch (memory s) p) as [x|]; [|discriminate].
    assert (Write : moved_store (memory s) p x = Some M) by (destruct x; try discriminate; exact Post).
    assert (Scalar : is_scalar x = true) by (destruct x; try discriminate; exact Safe).
    unfold moved_store in Write. rewrite Scalar in Write. now injection Write as <-.
Qed.

Theorem late_cell : forall E layout ty arg plan d s t v,
  ty <> RSpan -> below (next s) (memory s) -> late_valid s arg plan = true ->
  into E layout ty arg d s = Some (Returned t v) -> live_plan (extended t v) plan.
Proof.
  intros * NonSpan Bound Late Run.
  destruct (converted_store _ _ _ _ _ _ _ _ NonSpan Run) as [Post Clock].
  apply live_slot.
  - eapply below_later; [exact (after_bound _ _ _ _ Bound Post)|exact Clock].
  - exact (proj1 (late_exact s arg plan) Late _ Post).
Qed.
