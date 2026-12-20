From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage NativeKernelRowAssembly
  NativeKernelAssemblyShape NativeKernelPayloadSplit.
Import ListNotations.

(* To keep a source alive, pass the source blocks or all blocks of the
   enclosing caller as the live list. *)
Definition build_copy E low under o k t entries src bs live :=
  if read_image E low under [VMap o k t entries] src && child_room E entries bs live
  then match allocate_rows E k t (bs ++ live) (length entries) with
       | Some ps =>
           assemble_rows E ps (slice_children under entries (Image (integers src) bs))
       | None => None
       end
  else None.

Definition copy_room E low under o k t entries src bs live :=
  read_image E low under [VMap o k t entries] src = true /\
  child_room E entries bs live = true /\
  row_space E k t (bs ++ live) (length entries).

Theorem copy_possible : forall E low under o k t entries src bs live,
  copy_room E low under o k t entries src bs live <->
  exists dst, build_copy E low under o k t entries src bs live = Some dst.
Proof.
  intros. unfold copy_room, build_copy. split.
  - intros [R [C Space]]. rewrite R, C.
    apply row_capacity_exact in Space as [ps Plan]. rewrite Plan.
    destruct (checked_copy_payload _ _ _ _ _ _ _ _ _ _ R C) as [Children [_ [B D]]].
    apply row_plan_exact in Plan as [Len Places].
    rewrite <- B in D, Places. rewrite <- (slices_length under entries (Image (integers src) bs)) in Len.
    destruct (assemble_checked _ _ _ o _ _ _ _ _ _ Children D Places Len) as [im [Out _]].
    now exists im.
  - intros [im Run]. destruct (_ && _) eqn:OK; [|discriminate].
    apply andb_true_iff in OK. destruct (allocate_rows _ _ _ _ _) as [ps|] eqn:Plan; [|discriminate].
    split; [tauto|]. split; [tauto|]. apply row_capacity_exact. now exists ps.
Qed.

Theorem copy_refused : forall E low under o k t entries src bs live,
  build_copy E low under o k t entries src bs live = None <->
  ~ copy_room E low under o k t entries src bs live.
Proof.
  intros. rewrite copy_possible. destruct (build_copy _ _ _ _ _ _ _ _ _ _) as [dst|].
  - split; [discriminate|intro H; exfalso; apply H; now exists dst].
  - split; [intros _ [? H]; discriminate|reflexivity].
Qed.

Theorem copy_checked : forall E low under o k t entries src bs live dst,
  build_copy E low under o k t entries src bs live = Some dst ->
  read_image E low under [VMap o k t entries] dst = true /\
  integers dst = integers src /\
  disjoint (allocations dst ++ live) /\
  inside_rows entries (allocations dst) = bs /\
  forallb (fits_row E k t) (row_nodes entries (allocations dst)) = true /\
  exists ps, allocate_rows E k t (bs ++ live) (length entries) = Some ps /\
    row_nodes entries (allocations dst) = map (node_at E) ps.
Proof.
  intros * Run. unfold build_copy in Run. destruct (_ && _) eqn:OK; [|discriminate].
  apply andb_true_iff in OK as [R C].
  destruct (allocate_rows _ _ _ _ _) as [ps|] eqn:Plan; [|discriminate].
  destruct (checked_copy_payload _ _ _ _ _ _ _ _ _ _ R C) as [Children [Data [B D]]].
  destruct (assemble_lengths _ _ _ _ Run) as [Len [Ints _]].
  destruct (assemble_shape _ _ _ _ _ _ _ Children Run) as [Nodes Inside].
  pose proof (proj2 (proj1 (row_plan_exact _ _ _ _ _ _) Plan)) as Places.
  rewrite <- B in D, Places.
  destruct (assemble_checked _ _ _ o _ _ _ _ _ _ Children D Places Len) as [im [Out [Read Free]]].
  rewrite Run in Out. injection Out as ->.
  split; [exact Read|]. split; [now rewrite Ints|]. split; [exact Free|].
  split; [now rewrite Inside|]. rewrite Nodes. split.
  - eapply allocate_member_fit. exact Plan.
  - now exists ps.
Qed.

Theorem source_and_copy : forall E low under o k t entries src bs dst,
  build_copy E low under o k t entries src bs (allocations src) = Some dst ->
  read_image E low under [VMap o k t entries; VMap o k t entries] (join_image dst src) = true /\
  integers dst = integers src.
Proof.
  intros * Run.
  destruct (copy_checked _ _ _ _ _ _ _ _ _ _ _ Run) as [New [Data [D _]]].
  assert (Room : copy_room E low under o k t entries src bs (allocations src))
    by (apply copy_possible; now exists dst).
  split; [|exact Data].
  exact (proj2 (read_join _ _ _ _ _ _ _ New (proj1 Room)) D).
Qed.
