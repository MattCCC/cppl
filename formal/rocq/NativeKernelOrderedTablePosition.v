(* The actual operator() on typed keys may advance the allocation
   counter or throw. It returns the order used by the tree whenever
   it finishes normally. Iterate this argument along position. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms Syntax Linear NativeCxxSemantics NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelValues NativeKernelLogic NativeKernelLinearState NativeKernelLinearValues
  NativeKernelComparison NativeKernelDescriptions NativeKernelOrderedTableTyped.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.


Definition builder_order E :=
  map_order (kernel E) (functors kernel_tables) (Some C_TypedTermOrder).

Lemma builder_comparison : forall E, typed_comparator (builder_order E).
Proof.
  intros E. unfold builder_order.
  eapply (typed_map_order (compare_refines_proof describe_type_spec)). reflexivity.
Qed.

Local Opaque builder_order wp.

Lemma comparison_result : forall E ks x y V m,
  Forall key_fits ks -> typed_domain ks x -> typed_domain ks y -> below m V ->
  pure (builder_order E x y) V m (fun b => b = typed_lt ks x y) only_allocation.
Proof.
  intros E ks x y V m Fit [a [A ->]] [b [B ->]] Bound.
  rewrite (typed_lt_keys _ _ _ Fit A B). rewrite Forall_forall in Fit.
  exact (builder_comparison E a b V m Bound (Fit a A) (Fit b B)).
Qed.

Theorem typed_position : forall E ks x rs i V m,
  Forall key_fits ks -> typed_domain ks x ->
  Forall (fun row => typed_domain ks (fst row)) rs -> below m V ->
  pure (position (builder_order E) x rs i) V m
    (fun p => p = locate (typed_lt ks) x rs i) only_allocation.
Proof.
  intros E ks x rs. induction rs as [|[y v] rs IH]; intros i V m F X Keys B.
  - unfold pure. apply wp_ret. split; [reflexivity|]. split; [apply Nat.le_refl|reflexivity].
  - apply Forall_cons_iff in Keys as [Y Rest]. cbn [fst] in Y.
    unfold pure. cbn [position locate]. apply wp_chain.
    eapply wp_pure; [exact (comparison_result E ks y x V m F Y X B)| |].
    2: { intros p e L Fail. split; [reflexivity|now split]. }
    intros p b L ->. destruct (typed_lt ks y x).
    + eapply wp_pure; [exact (IH (S i) V p F X Rest (below_later _ _ _ B L))| |].
      all: intros q r Time R; split; [reflexivity|]; split; [cbn [next]; lia|exact R].
    + apply wp_chain.
      eapply wp_pure; [exact (comparison_result E ks x y V p F X Y (below_later _ _ _ B L))| |].
      * intros q z Later ->. apply wp_ret. split; [reflexivity|]. split; [cbn [next]; lia|reflexivity].
      * intros q e Later Fail. split; [reflexivity|]. split; [cbn [next]; lia|exact Fail].
Qed.
