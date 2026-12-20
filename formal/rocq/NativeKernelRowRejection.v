From Stdlib Require Import List Bool Arith ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxPlatform NativeCxxHeapLogic NativeCxxLogic NativeCxxMaps NativeCxxValue NativeCxxMachine NativeCxxRepresentation
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelOwnerStorage
  NativeKernelImageSlices NativeKernelRowSplice NativeKernelImageSplice
  NativeKernelRowFrame NativeKernelSubscriptAllocation NativeKernelImageClearance
  NativeKernelSubscriptReplay NativeKernelOrderedTableStorage NativeKernelNodeSearch
  NativeKernelRowAllocation NativeKernelRowSearch NativeKernelNodePacking NativeKernelFirstRow NativeKernelRowPacking
  NativeKernelRowStorage NativeKernelRowAssembly
  NativeKernelAssemblyShape NativeKernelPayloadSplit NativeKernelRowCopy
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelStackOwners
  NativeKernelInteriorImage NativeKernelInteriorLayout NativeKernelOwnerPush NativeKernelBorrowedCopy
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests NativeKernelCopyOperation NativeKernelMapDeclaration NativeKernelScopedCopy NativeKernelRowOnlyCapacity NativeKernelRowService NativeKernelRowOnlyDeclaration NativeKernelRowAccess NativeKernelRowSites.
Import ListNotations.

Definition row_rejection E op k t n bs j b :=
  rejected_at E op 0 (List.repeat (Row k t) n) bs
    (List.repeat (Row k t) j) (Row k t) b (row_request E k t).

Theorem row_rejection_exact : forall E op k t n bs j b,
  request_image E op (List.repeat (Row k t) n) bs = true ->
  (row_rejection E op k t n bs j b <->
    first_denial E op k t 0 n j /\ nth_error bs j = Some b).
Proof.
  intros * Image.
  change ((row_site E op k t n bs j b /\
    serve E op 0 (List.repeat (Row k t) j) = None /\
    row_denied E op k t (final_ask E op 0 (List.repeat (Row k t) j)) = true) <->
    first_denial E op k t 0 n j /\ nth_error bs j = Some b).
  rewrite (row_site_exact _ _ _ _ _ _ _ _ Image), row_service_grants, row_ask_count.
  unfold first_denial. rewrite Nat.sub_0_r. cbn [Nat.add]. intuition lia.
Qed.

Lemma rejection_index : forall E op k t n bs j b,
  row_rejection E op k t n bs j b ->
  first_denial E op k t 0 n j /\ nth_error bs j = Some b.
Proof.
  intros * [Site [Served Denied]].
  pose proof (proj1 (row_site_bounds _ _ _ _ _ _ _ _ Site)) as Bound.
  rewrite row_ask_count in Denied. split; [|exact (row_site_position _ _ _ _ _ _ _ _ Site)].
  split; [lia|]. split; [rewrite Nat.sub_0_r; now apply row_service_grants|exact Denied].
Qed.

Theorem row_rejection_unique : forall E op k t n bs j b h c,
  row_rejection E op k t n bs j b -> row_rejection E op k t n bs h c ->
  j = h /\ b = c.
Proof.
  intros * A B.
  destruct (rejection_index _ _ _ _ _ _ _ _ A) as [J X].
  destruct (rejection_index _ _ _ _ _ _ _ _ B) as [H Y].
  pose proof (first_denial_unique _ _ _ _ _ _ _ _ J H) as Eq. subst h. split; congruence.
Qed.

Theorem denied_row_exists : forall E op k t n bs j,
  request_image E op (List.repeat (Row k t) n) bs = true ->
  first_denial E op k t 0 n j ->
  exists! b, row_rejection E op k t n bs j b.
Proof.
  intros * Image Denied. pose proof (proj1 Denied) as J.
  destruct (row_block_unique _ _ _ _ _ _ j Image ltac:(lia)) as [b [Site _]].
  exists b. split.
  - apply (proj2 (row_rejection_exact _ _ _ _ _ _ _ _ Image)).
    exact (conj Denied (row_site_position _ _ _ _ _ _ _ _ Site)).
  - intros c Hit. destruct Hit as [Other _].
    pose proof (row_site_position _ _ _ _ _ _ _ _ Other).
    pose proof (row_site_position _ _ _ _ _ _ _ _ Site). congruence.
Qed.

Theorem service_rejected_block : forall E op k t n bs e,
  request_image E op (List.repeat (Row k t) n) bs = true ->
  (serve E op 0 (List.repeat (Row k t) n) = Some e <->
    e = AllocationFailure /\ exists! hit : nat * block,
      row_rejection E op k t n bs (fst hit) (snd hit)).
Proof.
  intros * Image. rewrite row_service_denial. split.
  - intros [-> [j Bad]]. split; [reflexivity|].
    destruct (denied_row_exists _ _ _ _ _ _ _ Image Bad) as [b [Hit _]].
    exists (j,b). split; [exact Hit|]. intros [h c] Other.
    destruct (row_rejection_unique E op k t n bs j b h c Hit Other) as [-> ->]. reflexivity.
  - intros [-> [[j b] [Hit _]]]. split; [reflexivity|]. exists j.
    exact (proj1 (rejection_index E op k t n bs j b Hit)).
Qed.
