(* Project a physical copy plan onto any contiguous slice of owners.
   Dropping reservations may create room. Adding the missing owners
   cannot rescue a plan when even the smaller image has no room. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelLinearState NativeKernelOwnerStorage NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelImageNodes NativeKernelStackOwners NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeKernelImagePacking.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma slice_disjoint : forall bs xs ys zs,
  disjoint (bs ++ xs ++ ys ++ zs) -> disjoint (bs ++ ys).
Proof.
  intros bs xs ys zs [layout [Order Valid]].
  apply (middle_blocks xs (bs ++ ys) zs). exists layout. split; [|exact Valid].
  eapply Permutation_trans; [|exact Order]. rewrite <- app_assoc.
  rewrite (app_assoc xs bs), (app_assoc bs xs). apply Permutation_app_tail, Permutation_app_comm.
Qed.

Lemma slice_physical : forall E xs ys zs ps,
  physical E (xs ++ ys ++ zs) ps -> physical E ys ps.
Proof.
  intros E xs ys zs ps [All Fit]. split; [exact (slice_disjoint _ _ _ _ All)|exact Fit].
Qed.

Lemma smaller_exhausted : forall E xs ys zs count,
  disjoint (xs ++ ys ++ zs) -> place_nodes E ys count = None ->
  place_nodes E (xs ++ ys ++ zs) count = None.
Proof.
  intros E xs ys zs count All Empty. apply (proj2 (packing_exact _ _ _ All)).
  intros (ps & Len & Storage).
  apply (proj1 (packing_exact _ _ _ (middle_blocks _ _ _ All)) Empty).
  exists ps. exact (conj Len (slice_physical _ _ _ _ _ Storage)).
Qed.

Definition cell_blocks a V im c :=
  window (allocations im) (preceding (before_cell a V)) (length (stored (contents c))).

Theorem cell_storage : forall E low under V im a c,
  read_image E low under (cell_values V) im = true -> lookup a V = Some c ->
  let bs := cell_blocks a V im c in
  Forall2 (houses E) (stored (contents c)) bs /\
  exists xs ys, allocations im = xs ++ bs ++ ys /\
    Forall2 (houses E) (flat_map stored (before_cell a V)) xs /\
    Forall2 (houses E) (flat_map stored (after_cell a V)) ys.
Proof.
  intros E low under V im a c Read L bs.
  destruct (image_storage _ _ _ _ _ Read) as [_ [_ Houses]].
  rewrite (split_cells _ _ _ L), flat_map_app in Houses. cbn [flat_map] in Houses.
  destruct (housed_split _ _ _ _ Houses) as (xs & tail & Layout & Prefix & Tail).
  destruct (housed_split _ _ _ _ Tail) as (mid & ys & -> & Rows & Suffix).
  assert (Eq : bs = mid).
  { unfold bs, cell_blocks, preceding.
    rewrite Layout, (Forall2_length Prefix), (Forall2_length Rows).
    exact (proj1 (window_split _ _ _)). }
  rewrite Eq. split; [exact Rows|]. now exists xs,ys.
Qed.

Theorem copy_avoids_cell : forall E low under V im a c count ps,
  read_image E low under (cell_values V) im = true -> lookup a V = Some c ->
  place_nodes E (allocations im) count = Some ps ->
  length ps = count /\ physical E (cell_blocks a V im c) ps.
Proof.
  intros E low under V im a c count ps Read Lookup Plan.
  destruct (image_storage _ _ _ _ _ Read) as [_ [Dis _]].
  destruct (place_nodes_sound _ _ _ _ Plan) as [Len Places].
  pose proof (proj1 (layout_placement _ _ _ Dis) Places) as Whole.
  destruct (cell_storage _ _ _ _ _ _ _ Read Lookup) as [_ [xs [ys [Layout _]]]].
  rewrite Layout in Whole. exact (conj Len (slice_physical _ _ _ _ _ Whole)).
Qed.

Theorem cell_exhausted : forall E low under V im a c count,
  read_image E low under (cell_values V) im = true -> lookup a V = Some c ->
  place_nodes E (cell_blocks a V im c) count = None ->
  place_nodes E (allocations im) count = None.
Proof.
  intros E low under V im a c count Read L NoneLeft.
  destruct (image_storage _ _ _ _ _ Read) as [_ [Dis _]].
  destruct (cell_storage _ _ _ _ _ _ _ Read L) as [_ [xs [ys [Layout _]]]].
  rewrite Layout in Dis |- *. exact (smaller_exhausted _ _ _ _ _ Dis NoneLeft).
Qed.

Lemma expression_blocks : forall a V im c D y, contents c = enc_expression D y ->
  cell_blocks a V im c = donor_blocks (before_cell a V) im D.
Proof.
  intros. unfold cell_blocks. rewrite H, expression_needs, repeat_length. reflexivity.
Qed.
