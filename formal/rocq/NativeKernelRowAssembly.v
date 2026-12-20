From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage.
Import ListNotations.

(* All payload blocks are reserved before selecting addresses.  At each
   step move the current child and the new node into the live prefix. *)
Definition child_image E low under (r : value * value) im :=
  read_image E low under [fst r; snd r] im = true.

Fixpoint assemble_rows E (ps : list Z) (payloads : list image) : option image :=
  match ps, payloads with
  | [], [] => Some (Image [] [])
  | p :: tail, child :: rest =>
      option_map (join_image (reserved_payload E p child)) (assemble_rows E tail rest)
  | _, _ => None
  end.

Lemma plan_order : forall E k t xs ys ps, Permutation xs ys ->
  row_plan E k t xs ps -> row_plan E k t ys ps.
Proof.
  intros * P Plan. apply (proj1 (row_plan_exact _ _ _ (length ps) _ _)).
  rewrite <- (row_plan_permutation _ _ _ _ _ _ P).
  apply row_plan_exact. auto.
Qed.

Lemma plan_split : forall E k t p ps child rest live,
  row_plan E k t ((child ++ rest) ++ live) (p::ps) ->
  row_available E k t (child ++ rest ++ live) p = true /\
  row_plan E k t (rest ++ (node_at E p :: child) ++ live) ps.
Proof.
  intros * Plan. rewrite <- app_assoc in Plan. destruct Plan as [[A _] Tail].
  split; [exact A|]. eapply plan_order; [|exact Tail].
  exact (Permutation_app_swap_app (node_at E p :: child) rest live).
Qed.

Lemma checked_head : forall E low under o k t x y child rest p,
  child_image E low under (x,y) child ->
  row_available E k t (allocations child ++ rest) p = true ->
  read_image E low under [VMap o k t [(x,y)]] (reserved_payload E p child) = true.
Proof.
  intros * C Av. unfold row_available in Av.
  rewrite andb_true_iff, available_splits, andb_true_iff, houses_exact in Av.
  destruct Av as [[A _] H]. apply row_payload_exact.
  exact (conj C (conj (available_room _ _ _ _ _ A) H)).
Qed.

Lemma assembled_scan : forall E k t child rest live p,
  disjoint ((child ++ rest) ++ live) ->
  row_available E k t (child ++ rest ++ live) p = true ->
  disjoint (rest ++ (node_at E p :: child) ++ live).
Proof.
  intros * D A. rewrite <- app_assoc in D.
  apply (proj1 (permute_scan _ _ (Permutation_app_swap_app (node_at E p :: child) rest live))).
  rewrite <- scan_exact in *. cbn [app scan_blocks]. apply andb_true_iff. split; [|exact D].
  apply andb_true_iff in A as [V _]. exact (available_room _ _ _ _ _ V).
Qed.

Lemma join_live_disjoint : forall x y live,
  disjoint (allocations y ++ allocations x ++ live) ->
  disjoint (allocations (join_image x y) ++ live).
Proof.
  intros * D. cbn [join_image allocations]. rewrite <- app_assoc.
  exact (proj1 (permute_scan _ _ (Permutation_app_swap_app _ _ _)) D).
Qed.

Lemma live_prefix : forall im live, disjoint (allocations im ++ live) -> disjoint (allocations im).
Proof.
  intros * D. apply (drop_blocks live).
  exact (proj1 (permute_scan _ _ (Permutation_app_comm _ _)) D).
Qed.

Theorem assemble_checked : forall E low under o k t entries payloads live ps,
  Forall2 (child_image E low under) entries payloads ->
  disjoint (flat_map allocations payloads ++ live) ->
  row_plan E k t (flat_map allocations payloads ++ live) ps ->
  length ps = length payloads ->
  exists im, assemble_rows E ps payloads = Some im /\
    read_image E low under [VMap o k t entries] im = true /\
    disjoint (allocations im ++ live).
Proof.
  intros * Children. revert live ps. induction Children as [|[x y] child entries rest C Cs IH];
    intros live [|p ps] D Plan Len; try discriminate.
  - exists (Image [] []). split; [reflexivity|]. split; [reflexivity|exact D].
  - cbn [flat_map] in D, Plan. injection Len as Len.
    destruct (plan_split _ _ _ _ _ _ _ _ Plan) as [A Tail].
    pose proof (assembled_scan _ _ _ _ _ _ _ D A) as Clear.
    destruct (IH _ _ Clear Tail Len) as [out [Run [Read Free]]].
    pose proof (checked_head _ _ _ o _ _ _ _ _ _ _ C A) as Head.
    pose proof (join_live_disjoint (reserved_payload E p child) out live Free) as All.
    exists (join_image (reserved_payload E p child) out).
    split; [cbn [assemble_rows]; now rewrite Run|]. split; [|exact All].
    exact (proj2 (row_image_join _ _ _ _ _ _ _ _ _ _ Head Read) (live_prefix _ _ All)).
Qed.
