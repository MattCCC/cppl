From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxPlatform NativeCxxHeapLogic NativeCxxLogic NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage NativeKernelRowAssembly
  NativeKernelAssemblyShape NativeKernelPayloadSplit NativeKernelRowCopy
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelStackOwners
  NativeKernelInteriorImage NativeKernelInteriorLayout NativeKernelOwnerPush.
Import ListNotations.

Lemma root_image_exact : forall E low under v added,
  read_image E low under [v] added = true -> path_image under [] v v added = added.
Proof.
  intros * R. apply single_image in R as [F [_ A]].
  apply matches_length in F, A. unfold path_image, view_at, segment.
  cbn [path_prefix empty_layout fields_at needs_at length skipn].
  rewrite F, A, !firstn_all. destruct added. reflexivity.
Qed.

Lemma fresh_cell_view : forall E low under V n im v added,
  read_image E low under [v] added = true ->
  borrowed_image under ((n,Cell 0 v)::V) (at_cell n) (join_image added im) = Some (v,added).
Proof.
  intros * New. unfold borrowed_image. cbn [lookup at_cell root]. rewrite Nat.eqb_refl.
  cbn [current at_cell version contents path path_get option_map before_cell].
  rewrite Nat.eqb_refl. unfold subimage. assert (Empty : forall z, suffix_image under [] z = z) by (intros [fs ds]; reflexivity).
  rewrite Empty.
  rewrite (proj1 (image_boundaries _ _ _ _ _ im New)).
  now rewrite (root_image_exact _ _ _ _ _ New).
Qed.

Definition duplicate_borrow E low under V p im bs :=
  match borrowed_image under V p im with
  | Some (VMap o k t entries,src) =>
      build_copy E low under o k t entries src bs (allocations im)
  | _ => None
  end.

Theorem borrow_copy_exact : forall E low under V args p im o k t entries src bs,
  read_image E low under (owners_of V args) im = true ->
  borrowed_image under V p im = Some (VMap o k t entries,src) ->
  ((exists dst, duplicate_borrow E low under V p im bs = Some dst) <->
    child_room E entries bs (allocations im) = true /\
    row_space E k t (bs ++ allocations im) (length entries)).
Proof.
  intros * R Get. unfold duplicate_borrow. rewrite Get, <- copy_possible.
  pose proof (borrowed_image_valid _ _ _ _ _ _ _ _ _ R Get).
  unfold copy_room. tauto.
Qed.

Theorem borrowed_copy_entry : forall E low under V args p im o k t entries src bs dst n,
  below n V ->
  read_image E low under (owners_of V args) im = true ->
  borrowed_image under V p im = Some (VMap o k t entries,src) ->
  duplicate_borrow E low under V p im bs = Some dst ->
  let v := VMap o k t entries in let W := (n,Cell 0 v)::V in
  let extended := join_image dst im in
  read_image E low under (owners_of W args) extended = true /\
  borrowed_image under W p extended = Some (v,src) /\
  borrowed_image under W (at_cell n) extended = Some (v,dst) /\
  integers dst = integers src /\
  suffix_image under [v] extended = im /\
  forall q, root q < n -> borrowed_image under W q extended = borrowed_image under V q im.
Proof.
  cbv zeta. intros * B Old Get Copy. unfold duplicate_borrow in Copy. rewrite Get in Copy.
  destruct (copy_checked _ _ _ _ _ _ _ _ _ _ _ Copy) as [New [Bytes [D _]]].
  pose proof (borrow_below _ _ _ _ _ _ _ B Get) as Lt.
  split; [eapply push_owner_image; eassumption|].
  split; [rewrite (prior_borrow _ _ _ _ _ _ _ _ _ B Lt New); exact Get|].
  split; [eapply fresh_cell_view; exact New|]. split; [exact Bytes|].
  split; [exact (proj2 (image_boundaries _ _ _ _ _ im New))|].
  intros q Small. eapply prior_borrow; eassumption.
Qed.

Lemma invalid_borrow_copy : forall E low under V p im bs,
  fetch V p = None -> duplicate_borrow E low under V p im bs = None.
Proof.
  intros * NoneRead. unfold duplicate_borrow, borrowed_image. unfold fetch in NoneRead.
  destruct (lookup _ V); [|reflexivity]. destruct (current _ _); [|reflexivity].
  now rewrite NoneRead.
Qed.
