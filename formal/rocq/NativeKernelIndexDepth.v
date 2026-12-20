From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder KernelEntry NativeKernelCallSites NativeKernelLogic NativeKernelInterface NativeKernelIndexSyntax NativeKernelObjects NativeKernelEncoding
  NativeKernelBinaryParameterOrder NativeKernelSlotExchange NativeKernelIndexClient NativeKernelIndexOrderAgreement NativeKernelIndexOperands
  NativeKernelValues NativeKernelSizes NativeKernelBoxes NativeKernelIndexSiteValues NativeKernelIndexSiteOrder NativeCxxParameterCell
  NativeKernelIndexParameterOrder NativeKernelIndexOrderExact NativeKernelImmediateCall NativeKernelIndexInterleave NativeKernelIndexGroups NativeKernelIndexInvocation Syntax NativeKernelTrees NativeKernelIndexVariablePath NativeKernelIndexUniform
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Local Abbreviation index_id := ltac:(function_number "kernel/src/substitution.cpp" "checked_index_add" 0) (only parsing).

Definition persistent {A} (m : exec A) :=
  forall d d' s o, d <= d' -> m d s = Some o -> m d' s = Some o.

Lemma persist_by_follow : forall A (m : exec A),
  (forall near far, near <= far -> follows (fun _ => True) near far m m) -> persistent m.
Proof.
  intros * Step d d' s o Depth Run. specialize (Step _ _ Depth s).
  rewrite Run in Step. destruct o; tauto.
Qed.

Lemma index_finish_follows : forall E p q near far, near <= far ->
  follows (fun _ => True) near far (index_finish E (kernel E) p q) (index_finish E (kernel E) p q).
Proof.
  intros * Range.
  destruct index_signature as [f [stmt [Find [_ [_ [Body _]]]]]].
  pose proof (kernel_function_clean _ _ Find) as Safe.
  unfold clean_function in Safe. rewrite Body in Safe. rewrite !andb_true_iff in Safe.
  unfold index_finish. rewrite Find,Body. unfold continue_body.
  apply follows_chain.
  - apply (execution_follows E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) near far Range).
    + intros. exact (kernel_follows E (fun _ => True) (fun _ _ _ _ _ => I) (fun _ _ => I) _ _ _ _ Range).
    + tauto.
    + apply same_plain; [exact I|]. apply same_plain; [exact I|constructor].
  - intros. apply follows_returned.
Qed.

Theorem bind_two_persistent : forall E a b k,
  (forall p q near far, near <= far -> follows (fun _ => True) near far (k p q) (k p q)) ->
  persistent (bind_two E a b k).
Proof.
  intros * Body. apply persist_by_follow. intros near far Range. unfold bind_two.
  apply follows_chain; [apply follows_into; intros; exact I|].
  intro x. apply follows_cell. intro p.
  apply follows_chain; [apply follows_into; intros; exact I|].
  intro y. apply follows_cell. intro q. now apply Body.
Qed.

Theorem ordered_body_persistent : forall reverse E a b,
  persistent (index_ordered reverse E (kernel E) a b).
Proof.
  intros [] E a b; [rewrite index_reversed_cells|rewrite index_ordered_cells];
    apply bind_two_persistent; intros; now apply index_finish_follows.
Qed.

Theorem ordered_call_persistent : forall reverse E a b,
  persistent (ordered_add reverse E a b).
Proof.
  intros [] E a b.
  - exact (ordered_body_persistent true E a b).
  - intros d d' s o L Done. exact (kernel_deeper _ _ _ _ _ _ _ L Done).
Qed.

Lemma persistent_ends : forall A (m : exec A) s o, persistent m -> ends m s o ->
  forall d result, m d s = Some result -> result = o.
Proof.
  intros * Stable [k Final] d result Done.
  specialize (Stable d (Nat.max d k) s result (Nat.le_max_l _ _) Done).
  rewrite Final in Stable by lia. now injection Stable.
Qed.
