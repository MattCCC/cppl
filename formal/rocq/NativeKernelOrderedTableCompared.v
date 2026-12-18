(* The heap evaluator and the checker both invoke the comparator taken
   from the program. They may issue different comparisons. Both preserve
   the caller's store, may advance its counter and can fail for storage.
   If both return, their iterators designate the same row or both end. *)
From Stdlib Require Import List ZArith Lia Permutation Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeCxxDepth NativeCxxMaps NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure
  NativeKernelOrderedTableRemoveErase NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableStorage NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory
  NativeKernelPlatforms Syntax Linear NativeCxxSemantics NativeKernelObjects NativeKernelEncoding
  NativeKernelTrees NativeKernelValues NativeKernelLogic NativeKernelLinearState NativeKernelLinearValues
  NativeKernelComparison NativeKernelDescriptions NativeKernelOrderedTableTyped
  NativeKernelOrderedTablePosition NativeKernelOrderedTableEqual NativeKernelOrderedTableFind
  NativeKernelOrderedTableRank NativeKernelLinear NativeKernelOrderedTableMember
  NativeCxxProgramDepth NativeKernelDepth NativeKernelOrderedTableTraversal.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Lemma builder_steady : forall E, steady (builder_order E).
Proof.
  intros E near far Le. unfold builder_order. apply follows_map_order.
  intros i args. exact (kernel_follows E (fun _ => True) (fun _ _ _ _ _ => I)
    (fun _ _ => I) near far i args Le).
Qed.

Local Opaque kernel builder_order wp.

Lemma compared_search : forall E tv M n a q t ks x,
  Forall key_fits ks -> typed_domain ks x ->
  table_holds (typed_domain ks) (typed_lt ks) M a t -> below n M -> fetch M q = Some x ->
  let i := index_of (locate (typed_lt ks) x (rows t) 0) (length (rows t)) in
  i <= length (rows t) /\
  wp (table_run E (RClass C_TypedTerm) tv (builder_order E) tb_find [RLoc (at_cell a); RLoc q])
    (fun s r => memory s = M /\ n < next s /\ r = RVal (iterator_at (nth_error (cells t) i)))
    (fun s e => memory s = M /\ n < next s /\ only_allocation e) (State M n).
Proof.
  intros E tv M n a q t ks x F X T B Read.
  destruct (search_number _ _ _ _ _ F X T) as [Size Eq]. split; [exact Size|].
  cbv zeta. rewrite <- Eq.
  eapply traverse; [apply builder_steady| | |exact T|exact Read|exact X|exact B].
  - exact (order_proper _ _ _ (typed_strict_weak ks F)).
  - intros y z V m Y Z Bound. exact (comparison_result E ks y z V m F Y Z Bound).
Qed.

Definition compared_lookup V m p tv rs ks :=
  forall E k, key_fits k ->
    let i := builder_index k ks in
    pure (find_member E p (enc_key k)) V m (refers_to V p tv rs i) only_allocation /\
    forall M n a q t, rooted_tree M a t -> rows t = rs -> below n M -> fetch M q = Some (enc_key k) ->
      i <= length rs /\
      wp (table_run E (RClass C_TypedTerm) tv (builder_order E) tb_find [RLoc (at_cell a); RLoc q])
        (fun s r => memory s = M /\ n < next s /\ r = RVal (iterator_at (nth_error (cells t) i)))
        (fun s e => memory s = M /\ n < next s /\ only_allocation e) (State M n).

Theorem compare_member : forall V m p tv rs ks,
  below m V -> fetch V p = Some (typed_rows tv rs) ->
  map fst rs = map enc_key ks -> StronglySorted key_lt ks -> every key_fits ks ->
  compared_lookup V m p tv rs ks.
Proof.
  intros V m p tv rs ks Bound Map Keys Sorted Fits E k K. split.
  - exact (proj1 (matches_member V m p tv rs ks Bound Map Keys Sorted Fits E k K)).
  - intros M n a q t [Root Nodes Owners Shape] <- B Read.
    assert (F : Forall key_fits (k :: ks)) by (constructor; [exact K|now apply every_forall]).
    assert (X : typed_domain (k :: ks) (enc_key k)) by (exists k; split; [now left|reflexivity]).
    destruct (encoded_rows _ _ _ Keys Sorted F (fun a A => or_intror A)) as [D Order].
    assert (T : table_holds (typed_domain (k :: ks)) (typed_lt (k :: ks)) M a t)
      by (constructor; assumption).
    rewrite <- (builder_rank _ ks k Keys Sorted Fits K).
    exact (compared_search E tv M n a q t _ _ F X T B Read).
Qed.
