From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxHeapLogic NativeKernelReferenceActivation NativeKernelValueCrossing NativeKernelShiftedParameters NativeKernelConversionMemory NativeKernelCopyConversion NativeKernelArgumentMemory NativeKernelTransferCheck.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The initialization following obtain preserves memory, even if it
   advances the counter. Only a move may first overwrite the source. *)
Definition moved_store M p v :=
  if is_scalar v then Some M else assign false M p (moved_from v).

Definition after_argument M r :=
  match r with
  | RMove p => match fetch M p with
    | None | Some VMoved | Some (VUninit _) => None
    | Some v => moved_store M p v
    end
  | _ => Some M
  end.

Lemma loaded_store : forall d s p t v, load p d s = Some (Returned t v) ->
  t = s /\ after_argument (memory s) (RMove p) = moved_store (memory s) p v.
Proof.
  intros * Run. unfold load in Run. cbn [after_argument].
  destruct (fetch (memory s) p) as [x|]; [destruct x|]; try discriminate;
    injection Run as <- <-; split; reflexivity.
Qed.

Lemma obtained_store : forall E r d s t v, obtain E r d s = Some (Returned t v) ->
  after_argument (memory s) r = Some (memory t) /\ next s <= next t.
Proof.
  intros E [a|p|p] d s t v Run.
  - injection Run as <- <-. split; auto.
  - destruct (still_obtain_copy E p d s t v Run) as [Mem Clock]. now rewrite Mem.
  - cbn [obtain] in Run. unfold chain in Run.
    destruct (load p d s) as [[u x| | |]|] eqn:Read; try discriminate.
    destruct (loaded_store _ _ _ _ _ Read) as [-> Store]. rewrite Store.
    unfold moved_store. destruct (is_scalar x).
    + injection Run as <- <-. split; auto.
    + unfold store in Run. destruct (assign false (memory s) p (moved_from x)) as [M|] eqn:Written;
        try discriminate. injection Run as <- <-. cbn. split; auto.
Qed.

Theorem converted_store : forall E layout ty r d s t v, ty <> RSpan ->
  into E layout ty r d s = Some (Returned t v) ->
  after_argument (memory s) r = Some (memory t) /\ next s <= next t.
Proof.
  intros * NonSpan Run. rewrite into_plain in Run by assumption. unfold chain in Run.
  destruct (obtain E r d s) as [[u x| | |]|] eqn:Read; try discriminate.
  destruct (obtained_store _ _ _ _ _ _ Read) as [First L].
  destruct (still_initialize E layout ty x d u t v Run) as [Last R].
  split; [now rewrite Last|lia].
Qed.

Lemma after_bound : forall M r M' n, below n M -> after_argument M r = Some M' ->
  below n M'.
Proof.
  intros M [v|p|p] M' n Bound Post; try solve [injection Post as <-; assumption].
  cbn [after_argument] in Post. destruct (fetch M p) as [x|]; [|discriminate].
  assert (Write : moved_store M p x = Some M') by (destruct x; try discriminate; exact Post).
  unfold moved_store in Write. destruct (is_scalar x); [now injection Write as <-|].
  eapply below_assign; eassumption.
Qed.

Lemma assign_other_root : forall M p v M' q,
  assign false M p v = Some M' -> root q <> root p -> fetch M' q = fetch M q.
Proof.
  intros * Write Other. unfold assign in Write.
  destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate].
  destruct (path_set (path p) v (contents c)); [|discriminate].
  injection Write as <-. unfold fetch. now rewrite lookup_update_other.
Qed.

Lemma after_disjoint : forall M p M' q,
  after_argument M (RMove p) = Some M' -> root q <> root p ->
  fetch M' q = fetch M q.
Proof.
  intros * Post Other. cbn [after_argument] in Post.
  destruct (fetch M p) as [x|]; [|discriminate].
  assert (Write : moved_store M p x = Some M') by (destruct x; try discriminate; exact Post).
  unfold moved_store in Write. destruct (is_scalar x); [now injection Write as <-|].
  eapply assign_other_root; eassumption.
Qed.
