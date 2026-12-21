(* The union of reservation lists from different times need not be
   disjoint. Reserve their enclosing interval instead, splitting it at
   ptrdiff_t boundaries so even the full address space is expressible. *)
From Stdlib Require Import List Bool ZArith Lia.
From CppL Require Import NativeCxxPlatform NativeCxxRepresentation NativeKernelImageStorage
  NativeKernelSubscriptAllocation NativeKernelNodeSearch NativeKernelNodeCapacity
  NativeKernelTableLiveBlocks NativeKernelByteCoverage NativeKernelBufferStacks
  NativeKernelPublicationSpace.
Import ListNotations.
Local Open Scope Z_scope.

Definition segments a b u : list block := [Block 0 a; Block a (b-a); Block b (u-b)].
Definition cover_end bs := Z.min (size_max+1) (high_water bs).
Definition cover bs :=
  let u := cover_end bs in
  segments (Z.min u difference_max) (Z.min u (2*difference_max)) u.

Lemma segments_valid : forall a b u,
  0 <= a <= difference_max -> 0 <= b-a <= difference_max ->
  0 <= u-b <= difference_max -> u <= size_max+1 ->
  disjoint (segments a b u).
Proof.
  intros * A B C End. apply scan_exact.
  cbn [segments scan_blocks]. unfold room_between. cbn [forallb].
  unfold separate. cbn [NativeCxxRepresentation.base extent].
  rewrite !andb_true_iff,!orb_true_iff,!Z.leb_le. repeat split;auto;lia.
Qed.

Theorem cover_valid : forall bs, disjoint (cover bs).
Proof.
  intro bs. pose proof (proj1 (watermark_bounds bs)) as Lo.
  assert (Range : 0 <= cover_end bs <= 18446744073709551616).
  { unfold cover_end. change (size_max+1) with 18446744073709551616. lia. }
  unfold cover. change difference_max with 9223372036854775807.
  apply segments_valid;change difference_max with 9223372036854775807;
    change (size_max+1) with 18446744073709551616;lia.
Qed.

Lemma live_address : forall bs b, disjoint bs -> In b bs ->
  0 <= NativeCxxRepresentation.base b /\ NativeKernelNodeSearch.block_end b <= size_max+1.
Proof.
  induction bs as [|a bs IH]; intros b Good I;[contradiction|].
  destruct I as [<-|I].
  - apply scan_exact in Good. cbn [scan_blocks] in Good.
    apply andb_true_iff in Good as [Room _]. unfold room_between in Room.
    rewrite !andb_true_iff,!Z.leb_le in Room. unfold NativeKernelNodeSearch.block_end. tauto.
  - exact (IH b (rest_live _ _ Good) I).
Qed.

Lemma cover_address : forall bs z, 0 <= z < cover_end bs ->
  exists b, In b (cover bs) /\ contains_byte b z.
Proof.
  intros bs z Z. unfold cover.
  set (a := Z.min (cover_end bs) difference_max).
  set (b := Z.min (cover_end bs) (2*difference_max)).
  destruct (Z_lt_ge_dec z a) as [First|Later].
  - exists (Block 0 a). split;[now left|].
    unfold contains_byte. cbn [NativeCxxRepresentation.base extent]. lia.
  - destruct (Z_lt_ge_dec z b) as [Second|Third].
    + exists (Block a (b-a)). split;[right;now left|].
      unfold contains_byte. cbn [NativeCxxRepresentation.base extent]. lia.
    + exists (Block b (cover_end bs-b)). split;[right;right;now left|].
      unfold contains_byte. cbn [NativeCxxRepresentation.base extent]. lia.
Qed.

Theorem cover_byte : forall all bs b z,
  incl bs all -> disjoint bs -> In b bs -> contains_byte b z ->
  exists c, In c (cover all) /\ contains_byte c z.
Proof.
  intros * Sub Good Member At.
  destruct (live_address _ _ Good Member) as [Lo Hi].
  pose proof (proj2 (watermark_bounds all) b (Sub b Member)) as Bound.
  apply cover_address. unfold contains_byte in At. unfold NativeKernelNodeSearch.block_end in *.
  unfold cover_end. lia.
Qed.

Theorem projection_preserves_all : forall E M G H cl ca all m im,
  installed E M G H cl ca (cover all) m im ->
  forall bs, incl bs all -> disjoint bs ->
    forall b, In b bs -> forall z, contains_byte b z ->
      stack_words im (containing_word z) = m (containing_word z).
Proof.
  intros * (_ & _ & _ & _ & _ & _ & _ & Keep) bs Sub Good b Member z At.
  destruct (cover_byte _ _ _ _ Sub Good Member At) as (c & InCover & Byte).
  exact (Keep c InCover z Byte).
Qed.
