From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage NativeKernelRowAssembly.
Import ListNotations.

Definition child_values (rows : list (value * value)) :=
  flat_map (fun r => [fst r; snd r]) rows.

Lemma child_scalars : forall under o k t entries,
  flat_map (scalar_fields under) (child_values entries) = scalar_fields under (VMap o k t entries).
Proof.
  intros *; induction entries as [|[x y] rest IH]; [reflexivity|].
  unfold child_values in *. cbn [scalar_fields flat_map fst snd app] in *. now rewrite IH.
Qed.

Lemma child_allocations : forall entries,
  flat_map stored (child_values entries) = flat_map row_children entries.
Proof.
  intros entries. induction entries as [|[x y] rest IH]; [reflexivity|].
  unfold child_values in *. cbn [row_children flat_map fst snd app] in *.
  rewrite IH. now rewrite app_assoc.
Qed.

Fixpoint slice_children under (entries : list (value * value)) im :=
  match entries with
  | [] => []
  | (x,y) :: rest => prefix_image under [x;y] im ::
                      slice_children under rest (suffix_image under [x;y] im)
  end.

Lemma slices_length : forall under entries im,
  length (slice_children under entries im) = length entries.
Proof.
  intros under entries. induction entries as [|[x y] rest IH]; intro im; [reflexivity|].
  cbn [slice_children length]. now rewrite IH.
Qed.

Lemma child_slices : forall E low under entries im,
  read_image E low under (child_values entries) im = true ->
  Forall2 (child_image E low under) entries (slice_children under entries im) /\
  flat_map integers (slice_children under entries im) = integers im /\
  flat_map allocations (slice_children under entries im) = allocations im.
Proof.
  intros E low under entries. induction entries as [|[x y] rest IH]; intros im Read.
  - destruct (image_lengths _ _ _ _ _ Read) as [I B]. split; [constructor|].
    split; symmetry; apply length_zero_iff_nil; symmetry; assumption.
  - change (read_image E low under ([x;y] ++ child_values rest) im = true) in Read.
    apply image_cut in Read as [_ [Head Tail]].
    destruct (IH _ Tail) as [Children [Data Alloc]].
    cbn [slice_children flat_map]. split; [constructor; assumption|].
    rewrite Data, Alloc. unfold prefix_image, suffix_image. cbn [integers allocations].
    split; apply firstn_skipn.
Qed.

Definition child_room E entries bs live :=
  scan_blocks (bs ++ live) && matches (houses_test E) (flat_map row_children entries) bs.

Theorem checked_copy_payload : forall E low under o k t entries src bs live,
  read_image E low under [VMap o k t entries] src = true ->
  child_room E entries bs live = true ->
  let payloads := slice_children under entries (Image (integers src) bs) in
  Forall2 (child_image E low under) entries payloads /\
  flat_map integers payloads = integers src /\
  flat_map allocations payloads = bs /\ disjoint (bs ++ live).
Proof.
  cbv zeta. intros * Src Room. unfold child_room in Room.
  rewrite andb_true_iff, scan_exact in Room. destruct Room as [D Fit].
  assert (R : read_image E low under (child_values entries) (Image (integers src) bs) = true).
  { unfold read_image in *. rewrite !andb_true_iff in Src |- *.
    destruct Src as [[Data _] _]. cbn [flat_map] in Data. rewrite app_nil_r in Data.
    cbn [integers allocations]. rewrite (child_scalars under o k t), child_allocations.
    split; [split; [exact Data|]|exact Fit]. apply scan_exact.
    exact (live_prefix (Image (integers src) bs) live D). }
  destruct (child_slices _ _ _ _ _ R) as [Cs [Data Blocks]].
  exact (conj Cs (conj Data (conj Blocks D))).
Qed.
