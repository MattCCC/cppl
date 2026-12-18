(* The Builder stores rows in key order. Include the query in the
   decoding list, since a lookup need not succeed. The count of smaller
   keys is the insertion position, not the end iterator on a miss. *)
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
  NativeKernelOrderedTablePosition NativeKernelOrderedTableEqual NativeKernelOrderedTableFind.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.


Lemma encoded_rows : forall (rs : list (NativeCxxValue.value * NativeCxxValue.value)) ks all,
  map fst rs = map enc_key ks -> StronglySorted key_lt ks ->
  Forall key_fits all -> incl ks all ->
  Forall (fun row => typed_domain all (fst row)) rs /\ Sorted (NativeKernelOrderedTable.before (typed_lt all)) rs.
Proof.
  intros rs ks all Keys Sorted Fit Sub.
  split.
  - rewrite Forall_forall. intros row Member.
    pose proof (in_map fst rs row Member) as I. rewrite Keys in I.
    apply in_map_iff in I as [a [Eq A]]. exists a. split; [apply Sub, A|symmetry; exact Eq].
  - apply StronglySorted_Sorted. unfold NativeKernelOrderedTable.before.
    apply (proj2 (sorted_map_of _ _ fst (fun a b => typed_lt all a b = true) rs)).
    rewrite Keys. apply (proj1 (sorted_map_of _ _ enc_key (fun a b => typed_lt all a b = true) ks)).
    clear Keys rs. induction Sorted as [|a ks S IH H]; [constructor|].
    constructor.
    + apply IH. intros b B. apply Sub. now right.
    + rewrite Forall_forall in H |- *. intros b B.
      rewrite typed_lt_keys; [apply key_ltb_lt, H, B|exact Fit|apply Sub; now left|apply Sub; now right].
Qed.

Lemma locate_keys : forall rs ks all k i,
  map fst rs = map enc_key ks -> StronglySorted key_lt ks ->
  Forall key_fits all -> incl ks all -> In k all ->
  locate (typed_lt all) (enc_key k) rs i = (i + keys_below k ks, key_in k ks).
Proof.
  induction rs as [|[x v] rs IH]; intros [|a ks] all k i Keys Sorted Fit Sub K;
    cbn [map fst] in Keys; try discriminate.
  - unfold keys_below, key_in. cbn [locate filter existsb length]. now rewrite Nat.add_0_r.
  - injection Keys as -> Keys. apply StronglySorted_inv in Sorted as [S H].
    assert (A : In a all) by (apply Sub; now left).
    cbn [locate]. rewrite (typed_lt_keys _ _ _ Fit A K), (typed_lt_keys _ _ _ Fit K A).
    unfold keys_below, key_in. cbn [filter existsb]. destruct (key_ltb a k) eqn:L.
    + rewrite IH with (ks := ks); [|exact Keys|exact S|exact Fit|intros b B; apply Sub; now right|exact K].
      rewrite (same_key_gt _ _ (proj1 (key_ltb_lt _ _) L)). unfold keys_below, key_in.
      cbn [orb length]. now rewrite Nat.add_succ_r.
    + pose proof (key_not_below _ _ L) as Order.
      destruct (keys_above_none k ks (keys_above_le k a ks H Order)) as [Size Miss].
      unfold keys_below, key_in in Size, Miss. rewrite Size, Miss, Nat.add_0_r, Bool.orb_false_r.
      destruct Order as [Lt|<-].
      * rewrite (same_key_lt _ _ Lt), (proj2 (key_ltb_lt _ _) Lt). reflexivity.
      * now rewrite L, same_key_refl.
Qed.

Definition builder_index k ks :=
  if key_in k ks then keys_below k ks else length ks.

Lemma builder_rank : forall rs ks k,
  map fst rs = map enc_key ks -> StronglySorted key_lt ks ->
  every key_fits ks -> key_fits k ->
  index_of (locate (typed_lt (k :: ks)) (enc_key k) rs 0) (length rs) = builder_index k ks.
Proof.
  intros rs ks k Keys Sorted F K. apply every_forall in F.
  pose proof (f_equal (@length NativeCxxValue.value) Keys) as Size. rewrite !length_map in Size.
  rewrite (locate_keys rs ks (k :: ks) k 0 Keys Sorted); [now rewrite Size|now constructor| |now left].
  intros b B. now right.
Qed.
