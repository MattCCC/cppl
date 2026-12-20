From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage NativeKernelRowAssembly.
Import ListNotations.

Lemma assemble_lengths : forall E payloads ps im, assemble_rows E ps payloads = Some im ->
  length ps = length payloads /\
  integers im = flat_map integers payloads /\
  length (allocations im) = length ps + length (flat_map allocations payloads).
Proof.
  intros E payloads. induction payloads as [|c rest IH]; intros [|p ps] im Run; try discriminate.
  - injection Run as <-. repeat split.
  - cbn [assemble_rows] in Run. destruct (assemble_rows E ps rest) as [out|] eqn:R; [|discriminate].
    injection Run as <-. destruct (IH _ _ R) as [Len [Data Count]].
    cbn [join_image reserved_payload node_payload integers allocations flat_map app length].
    rewrite Data, !length_app. split; [now rewrite Len|]. split; [reflexivity|lia].
Qed.

Lemma assemble_shape : forall E low under entries payloads ps im,
  Forall2 (child_image E low under) entries payloads ->
  assemble_rows E ps payloads = Some im ->
  row_nodes entries (allocations im) = map (node_at E) ps /\
  inside_rows entries (allocations im) = flat_map allocations payloads.
Proof.
  intros * Children. revert ps im. induction Children as [|[x y] c entries rest C Cs IH];
    intros [|p ps] im Run; try discriminate.
  - injection Run as <-. split; reflexivity.
  - cbn [assemble_rows] in Run. destruct (assemble_rows E ps rest) as [out|] eqn:R; [|discriminate].
    injection Run as <-. destruct (IH _ _ R) as [Nodes Inside].
    unfold child_image in C. destruct (image_storage _ _ _ _ _ C) as [_ [_ B]].
    cbn [flat_map fst snd] in B. rewrite app_nil_r in B.
    destruct (row_prefix _ _ _ (allocations out) B) as [Take Drop].
    cbn [join_image reserved_payload node_payload allocations app row_nodes inside_rows
      row_children fst snd map flat_map].
    unfold row_children. cbn [fst snd]. rewrite Drop, Take, Nodes, Inside.
    split; reflexivity.
Qed.

Lemma allocate_aligned : forall E k t bs n ps, allocate_rows E k t bs n = Some ps ->
  Forall (fun p => (aligned (node_request E) | p)%Z /\ (row_alignment E k t | p)%Z) ps.
Proof.
  intros * Run. apply row_plan_exact in Run as [_ Plan]. clear n. revert bs Plan.
  induction ps as [|p ps IH]; intros bs Plan; [constructor|].
  destruct Plan as [[Av _] Rest]. constructor; [|eapply IH; exact Rest].
  apply row_placement in Av. apply joint_divides. tauto.
Qed.

Lemma allocate_member_fit : forall E k t bs n ps, allocate_rows E k t bs n = Some ps ->
  forallb (fits_row E k t) (map (node_at E) ps) = true.
Proof.
  intros * Run. apply row_plan_exact in Run as [_ Plan]. clear n. revert bs Plan.
  induction ps as [|p ps IH]; intros bs Plan; [reflexivity|].
  destruct Plan as [[Av _] Rest]. cbn [map forallb]. apply andb_true_iff. split.
  - apply row_placement in Av. apply Z.leb_le. exact (proj1 Av).
  - eapply IH. exact Rest.
Qed.
