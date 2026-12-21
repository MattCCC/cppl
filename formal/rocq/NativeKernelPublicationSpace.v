(* Place both stack headers beyond every caller block. This is a
   sufficient space test. The negative case makes no assertion about
   other placements in gaps or the behavior of a host allocator. *)
From Stdlib Require Import List Bool ZArith Lia.
From CppL Require Import NativeCxxPlatform NativeCxxRepresentation NativeWideSubtract
  NativeX86Wide NativeX86Linear NativeKernelFrameBufferContext NativeKernelSubscriptAllocation
  NativeKernelImageStorage NativeKernelNodeSearch NativeKernelNodeCapacity
  NativeKernelBufferHeader NativeKernelBufferStackRoom NativeKernelBufferStacks
  NativeKernelBufferStackAccess NativeKernelBufferProjection NativeKernelBufferStackFrame
  NativeKernelTableLiveBlocks NativeKernelByteCoverage NativeKernelBackingBytes
  NativeKernelContainerProbe.
Import ListNotations.
Local Open Scope Z_scope.

Definition first_header bs := align_up (Z.max 1 (high_water bs)) 8.
Definition second_header bs := first_header bs + 32.
Definition upper_limit E bs cl ca :=
  stack_bound E (first_header bs) (second_header bs) bs cl ca.
Definition room_for_stacks E bs cl ca := upper_limit E bs cl ca <=? size_max.

Lemma header_suffix : forall bs h, disjoint bs -> header_fits h ->
  high_water bs <= h -> disjoint (header_region h :: bs).
Proof.
  intros bs h Good (Pos & Limit & Align) Bound. apply scan_exact.
  cbn [scan_blocks]. apply andb_true_iff. split;[|now apply scan_exact].
  unfold room_between. cbn [header_region NativeCxxRepresentation.base extent].
  rewrite !andb_true_iff, !Z.leb_le. split.
  - split;[|exact Limit]. split;[split;[exact (Z.lt_le_incl _ _ Pos)|discriminate]|].
    vm_compute. discriminate.
  - apply forallb_forall. intros b I. unfold separate. apply orb_true_iff. right.
    apply Z.leb_le. exact (Z.le_trans _ _ _ (proj2 (watermark_bounds bs) b I) Bound).
Qed.

Theorem headers_from_space : forall E bs cl ca, disjoint bs ->
  room_for_stacks E bs cl ca = true ->
  stack_site (first_header bs) (second_header bs) bs = true.
Proof.
  intros E bs cl ca Good Room.
  unfold room_for_stacks,upper_limit,stack_bound in Room. apply Z.leb_le in Room.
  set (h := first_header bs) in *.
  pose proof (Z.le_trans _ _ _ (floor_to_end E binders _ cl)
      (Z.le_trans _ _ _ (floor_to_end E hypotheses _ ca) Room)) as Last.
  change (Z.max (h + 32) (Z.max (h + 32 + 32) (high_water bs)) <= size_max) in Last.
  destruct (align_up_spec (Z.max 1 (high_water bs)) 8 ltac:(lia)) as [Floor Align].
  change (Z.max 1 (high_water bs) <= h) in Floor. change (8 | h) in Align.
  assert (Lo : header_fits h).
  { unfold header_fits. unfold size_max,size_bits,radix in *. repeat split;auto;lia. }
  assert (Hi : header_fits (h+32)).
  { unfold header_fits. unfold size_max,size_bits,radix in *.
    split;[lia|]. split;[lia|]. destruct Align as [k A]. exists (k+4). lia. }
  apply stack_site_exact. split;[exact Lo|]. split;[exact Hi|].
  apply scan_exact. cbn [scan_blocks]. apply andb_true_iff. split.
  - pose proof (proj2 (scan_exact _) (header_suffix bs h Good Lo ltac:(lia))) as Test.
    cbn [scan_blocks] in Test. apply andb_true_iff in Test as [Head _].
    unfold room_between in Head |- *. apply andb_true_iff in Head as [Bounds Rest].
    apply andb_true_iff. split;[exact Bounds|]. cbn [forallb]. apply andb_true_iff.
    split;[apply orb_true_iff;left;apply Z.leb_le;exact (Z.le_refl _)|exact Rest].
  - exact (proj2 (scan_exact _) (header_suffix bs (h+32) Good Hi ltac:(lia))).
Qed.

Definition installed E M G H cl ca bs m im :=
  let h := first_header bs in let g := second_header bs in
  project_stacks E M G H cl ca h g bs m = Some im /\
  high_water (stack_blocks im) <= upper_limit E bs cl ca /\
  disjoint (stack_blocks im) /\ incl bs (stack_blocks im) /\
  stacks_resident E M G H cl ca h g bs im /\
  captured_stacks G H cl ca h g im /\ stack_access E M G H cl ca h g bs im /\
  forall b, In b bs -> forall z, contains_byte b z ->
    stack_words im (containing_word z) = m (containing_word z).

Theorem install_after_caller : forall E M G H cl ca bs m,
  stack_capacity_result E M G H cl ca -> disjoint bs -> data_words m ->
  room_for_stacks E bs cl ca = true -> exists im, installed E M G H cl ca bs m im.
Proof.
  intros * Capacity Good Words Room.
  destruct (proj1 (stack_site_exact _ _ _) (headers_from_space _ _ _ _ Good Room))
    as (First & Second & Site).
  apply Z.leb_le in Room.
  destruct (Capacity _ _ _ _ First Second Site Words Room)
    as (im & Build & High & Live & Headers & Access).
  destruct (stack_members _ _ _ _ _ _ _ _ _ _ Live) as (_ & _ & Members & _).
  exists im. split;[exact Build|]. split;[exact High|].
  split;[exact (proj2 (proj2 (proj2 Live)))|]. split;[exact Members|].
  split;[exact Live|]. split;[exact Headers|]. split;[exact Access|].
  intros b I. apply (projected_edge _ _ _ _ _ _ _ _ _ _ _ Live Build b).
  unfold backing_blocks. destruct (premise_data im), (local_data im);cbn;auto.
Qed.
