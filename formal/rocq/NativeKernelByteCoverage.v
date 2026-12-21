From Stdlib Require Import Sorting.Sorted List ZArith Bool Lia Permutation.
From CppL Require Import LinearCanonical NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelOrderedTableStorage
  NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeWideMemory NativeX86Copy NativeWideFrame NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeKernelSysvFrames NativeKernelWalkLinks NativeKernelWalkFrame NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableRegion.
From CppL Require Import NativeKernelTableLayout.
From CppL Require Import NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkDispatch NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan.
From CppL Require Import NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy.
From CppL Require Import NativeKernelTableBind NativeKernelSysvInputs NativeKernelSysvOperands NativeKernelSysvLayout NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTableHistory NativeKernelTableRead.
From CppL Require Import NativeKernelExpressionScan.
From CppL Require Import NativeKernelTableCaller NativeKernelImageStorage NativeKernelTableExtract NativeKernelWalkMachineTotal.
From CppL Require Import NativeKernelTablePrepared.
From CppL Require Import NativeKernelTableLiveBlocks NativeKernelTableBoot NativeKernelTableStarted NativeKernelTableCaptured.
Import ListNotations.
Local Open Scope Z_scope.

(* Include both boundary words even for a byte-sized allocation or an
   interior pointer. A zero-length range has no readable byte. *)
Definition containing_word a := a - a mod 8.
Definition block_start (b : NativeCxxRepresentation.block) := NativeCxxRepresentation.base b.
Definition block_end b := block_start b + extent b.
Definition covered_words b :=
  if block_start b <? block_end b then
    let lo := block_start b / 8 in
    let hi := (block_end b - 1) / 8 in
    map (fun i => 8 * (lo + Z.of_nat i)) (seq 0 (Z.to_nat (hi-lo+1)))
  else [].

Definition reserved_words bs := flat_map covered_words bs.

Lemma containing_word_index : forall a, containing_word a = 8 * (a / 8).
Proof. intros. unfold containing_word. pose proof (Z.div_mod a 8 ltac:(lia)). lia. Qed.

Lemma containing_word_bounds : forall a,
  (8 | containing_word a) /\ containing_word a <= a < containing_word a+8.
Proof.
  intros a. split.
  - rewrite containing_word_index. exists (a / 8). lia.
  - unfold containing_word. pose proof (Z.mod_pos_bound a 8 ltac:(lia)). lia.
Qed.

Lemma containing_word_unique : forall a w, (8 | w) -> w <= a < w + 8 -> containing_word a = w.
Proof.
  intros * [k K] Bounds. destruct (containing_word_bounds a) as [[m M] B]. lia.
Qed.

Lemma containing_word_away : forall a p width,
  (8 | p) -> (8 | width) -> (a < p \/ p+width <= a) ->
  containing_word a + 8 <= p \/ p+width <= containing_word a.
Proof.
  intros * [j P] [k W] Away. destruct (containing_word_bounds a) as [[m M] B]. lia.
Qed.

Theorem covers_live_byte : forall b a,
  contains_byte b a -> In (containing_word a) (covered_words b).
Proof.
  intros b a C. change (block_start b <= a < block_end b) in C.
  unfold covered_words. destruct (Z.ltb_spec (block_start b) (block_end b));[|lia].
  pose proof (Z.div_le_mono (block_start b) a 8 ltac:(lia) ltac:(lia)) as Lo.
  pose proof (Z.div_le_mono a (block_end b-1) 8 ltac:(lia) ltac:(lia)) as Hi.
  apply in_map_iff. exists (Z.to_nat (a/8 - block_start b/8)).
  split;[rewrite containing_word_index;lia|apply in_seq;lia].
Qed.

Theorem covered_intersects : forall b w, In w (covered_words b) ->
  exists a, contains_byte b a /\ containing_word a = w.
Proof.
  intros b w I. unfold covered_words in I.
  destruct (Z.ltb_spec (block_start b) (block_end b));[|contradiction].
  apply in_map_iff in I as (i & <- & I). apply in_seq in I.
  pose proof (proj2 (containing_word_bounds (block_start b))) as Lo.
  pose proof (proj2 (containing_word_bounds (block_end b-1))) as Hi.
  rewrite containing_word_index in Lo,Hi.
  exists (Z.max (block_start b) (8*(block_start b/8+Z.of_nat i))).
  split.
  - unfold contains_byte,block_end,block_start in *. lia.
  - apply containing_word_unique;[exists (block_start b/8+Z.of_nat i)|];lia.
Qed.

Theorem reserved_words_exact : forall bs w,
  In w (reserved_words bs) <->
  exists b a, In b bs /\ contains_byte b a /\ containing_word a = w.
Proof.
  intros. unfold reserved_words. rewrite in_flat_map. split.
  - intros (b & I & W). destruct (covered_intersects _ _ W) as (a & C & E).
    exists b,a. exact (conj I (conj C E)).
  - intros (b & a & I & C & <-). exists b. exact (conj I (covers_live_byte _ _ C)).
Qed.
