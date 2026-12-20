From Stdlib Require Import Permutation List ZArith Bool Lia.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeCxxRepresentation
  NativeKernelFrameBuffer NativeKernelFrameBufferSteps NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideFrame.
From CppL Require Import NativeKernelBufferPointers.
From CppL Require Import NativeKernelImageStorage NativeKernelSubscriptAllocation NativeKernelBufferIndex.
From CppL Require Import NativeKernelBufferSearch NativeKernelBufferSource NativeKernelProgram.
From CppL Require Import NativeKernelBufferRange NativeKernelBufferHeader.
From CppL Require Import NativeKernelBufferResident.
From CppL Require Import NativeKernelBufferAccess NativeKernelFrameBufferShared.
From CppL Require Import NativeKernelBufferMapped.
Import ListNotations.
Local Open Scope Z_scope.

Definition headers_apart h g := h + 32 <= g \/ g + 32 <= h.

Theorem headers_checked : forall h g bs, disjoint (header_region h :: header_region g :: bs) ->
  headers_apart h g.
Proof.
  intros * D. apply scan_exact in D. cbn [scan_blocks] in D.
  apply andb_true_iff in D as [R _]. unfold room_between in R.
  apply andb_true_iff in R as [_ F]. cbn [forallb] in F.
  apply andb_true_iff in F as [Sep _]. unfold NativeKernelSubscriptAllocation.separate in Sep.
  rewrite orb_true_iff, !Z.leb_le in Sep. exact Sep.
Qed.

Theorem reserve_second_header : forall E t h data cap bs p g,
  disjoint (stored_blocks E t h data cap (header_region g :: bs) p) ->
  disjoint (header_region g :: stored_blocks E t h data cap bs p).
Proof.
  intros * (sorted & P & L). exists sorted. split;[|exact L].
  eapply Permutation_trans;[|exact P]. destruct data;cbn [stored_blocks].
  - eapply Permutation_trans;[apply perm_swap|apply perm_skip;apply perm_swap].
  - apply perm_swap.
Qed.

Theorem header_pair_preserved : forall m h g p size cap q len room,
  header_fits h -> headers_apart h g -> header_image m h p size cap ->
  header_image (header_set m g q len room) h p size cap.
Proof.
  intros * Fits D H. destruct (header_offsets _ Fits) as (P & S & C & _).
  unfold header_image in *. unfold headers_apart in D. rewrite P,S,C in H |- *.
  rewrite !header_other by lia. exact H.
Qed.

Theorem resident_kept : forall E t M a data xs cap h p bs m g q len room,
  resident_buffer E t M a data xs cap h p bs m ->
  headers_apart h g -> data_words (header_set m g q len room) ->
  resident_buffer E t M a data xs cap h p bs (header_set m g q len room).
Proof.
  intros * [H [Head [Array [_ Header]]]] D W.
  exact (conj H (conj Head (conj Array (conj W
    (header_pair_preserved _ _ _ _ _ _ _ _ _ Head D Header))))).
Qed.

Theorem ledger_contains : forall E t h data cap bs p,
  In (header_region h) (stored_blocks E t h data cap bs p) /\
  (forall b, In b bs -> In b (stored_blocks E t h data cap bs p)) /\
  (forall i, data = Some i -> In (array_region E t p cap) (stored_blocks E t h data cap bs p)).
Proof.
  intros *.
  destruct data;cbn [stored_blocks];split;[now right;left| |now left|].
  - split;[intros b I;right;right;exact I|intros;now left].
  - split;[intros b I;right;exact I|intros i H;discriminate H].
Qed.
