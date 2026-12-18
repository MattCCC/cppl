(* The shape of a represented receiver says nothing about keys.
   Derive their domain, order and row positions from the Builder. *)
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
  NativeKernelOrderedTableRank NativeKernelLinear.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Record rooted_tree M a t := {
  live_root : exists g, lookup a M = Some (Cell g (VObj s_table [(s_root, owner_of t)]));
  live_nodes : nodes_in M None t;
  unique_nodes : NoDup (a :: cells t);
  tree_balanced : balanced t
}.

Definition matches_lookup V m p tv rs ks :=
  forall E k, key_fits k ->
    let i := builder_index k ks in
    pure (find_member E p (enc_key k)) V m (refers_to V p tv rs i) only_allocation /\
    forall M n a q t, rooted_tree M a t -> rows t = rs -> below n M -> fetch M q = Some (enc_key k) ->
      wp (table_run E (RClass C_TypedTerm) tv (tree_order (k :: ks)) tb_find [RLoc (at_cell a); RLoc q])
        (fun s r => memory s = M /\ i <= length rs /\ r = RVal (iterator_at (nth_error (cells t) i)))
        (fun _ _ => False) (State M n).

Local Opaque kernel wp.

Theorem matches_member : forall V m p tv rs ks,
  below m V -> fetch V p = Some (typed_rows tv rs) ->
  map fst rs = map enc_key ks -> StronglySorted key_lt ks -> every key_fits ks ->
  matches_lookup V m p tv rs ks.
Proof.
  intros V m p tv rs ks Bound Map Keys Sorted Fits E k K.
  assert (F : Forall key_fits (k :: ks)) by (constructor; [exact K|now apply every_forall]).
  assert (X : typed_domain (k :: ks) (enc_key k)) by (exists k; split; [now left|reflexivity]).
  destruct (encoded_rows _ _ _ Keys Sorted F (fun a A => or_intror A)) as [D Order].
  cbv zeta. rewrite <- (builder_rank rs ks k Keys Sorted Fits K).
  split; [exact (member_lookup E _ _ _ V m _ _ F X D Bound Map)|].
  intros M n a q t [Root Nodes Owners Shape] <- B Read.
  assert (T : table_holds (typed_domain (k :: ks)) (typed_lt (k :: ks)) M a t)
    by (constructor; assumption).
  eapply wp_mono; [exact (table_find_search E _ tv _ (tree_order_steady _) M n a t _ _ q _
    (typed_strict_weak _ F) T Read X B)| |auto].
  intros s r [Mem ->]. destruct (search_number _ _ _ _ _ F X T) as [Size Eq].
  split; [exact Mem|]. split; [exact Size|]. rewrite Eq. reflexivity.
Qed.
