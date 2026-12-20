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
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests NativeKernelCopyOperation NativeKernelMapDeclaration NativeKernelScopedCopy NativeKernelRowOnlyCapacity NativeKernelRowService NativeKernelRowOnlyDeclaration NativeKernelRowAccess.
Import ListNotations.

(* The candidate block is identified by its position, even on a policy
   refusal where no new object or allocation is installed. *)
Definition row_request E k t := Request (row_size E k t) (row_alignment E k t).
Definition row_site E op k t count bs j b :=
  request_site E op (List.repeat (Row k t) count) bs
    (List.repeat (Row k t) j) (Row k t) b (row_request E k t).

Lemma repeat_cut : forall A (x : A) n j, j < n ->
  List.repeat x n = List.repeat x j ++ x :: List.repeat x (n - S j).
Proof.
  intros A x n j H. replace n with (j + S (n - S j)) at 1 by lia.
  rewrite repeat_app. reflexivity.
Qed.

Lemma site_position : forall E op ds bs pre d b r,
  request_site E op ds bs pre d b r -> nth_error bs (length pre) = Some b.
Proof.
  intros * (tail & earlier & later & _ & -> & Len & _).
  rewrite <- Len, nth_error_app2 by lia. now rewrite Nat.sub_diag.
Qed.

Lemma row_site_position : forall E op k t n bs j b,
  row_site E op k t n bs j b -> nth_error bs j = Some b.
Proof.
  intros * At. pose proof (site_position _ _ _ _ _ _ _ _ At) as I.
  now rewrite repeat_length in I.
Qed.

Lemma row_site_bounds : forall E op k t n bs j b, row_site E op k t n bs j b ->
  j < n /\ (row_size E k t <= extent b <= difference_max)%Z /\
  (row_alignment E k t | base b)%Z.
Proof.
  intros * (tail & earlier & later & Split & _ & _ & _ & Size & Align).
  split; [|exact (conj Size Align)].
  apply (f_equal (@length need)) in Split.
  rewrite length_app, !repeat_length in Split. cbn in Split. lia.
Qed.

Theorem row_site_exact : forall E op k t n bs j b,
  request_image E op (List.repeat (Row k t) n) bs = true ->
  (row_site E op k t n bs j b <-> j < n /\ nth_error bs j = Some b).
Proof.
  intros * Image. split.
  - intros Site. exact (conj (proj1 (row_site_bounds _ _ _ _ _ _ _ _ Site))
      (row_site_position _ _ _ _ _ _ _ _ Site)).
  - intros [J Index].
    destruct (request_site_covered E op _ bs _ _ _ (row_request E k t) Image
      (repeat_cut _ (Row k t) n j J) eq_refl) as [block Hit].
    pose proof (row_site_position _ _ _ _ _ _ _ _ Hit) as Read.
    rewrite Index in Read. injection Read as ->. exact Hit.
Qed.

Theorem row_block_unique : forall E op k t n bs j,
  request_image E op (List.repeat (Row k t) n) bs = true -> j < n ->
  exists! b, row_site E op k t n bs j b.
Proof.
  intros * Image J.
  destruct (request_site_covered E op _ bs _ _ _ (row_request E k t) Image
    (repeat_cut _ (Row k t) n j J) eq_refl) as [b Hit].
  exists b. split; [exact Hit|]. intros other Site.
  pose proof (row_site_position _ _ _ _ _ _ _ _ Hit) as First.
  pose proof (row_site_position _ _ _ _ _ _ _ _ Site) as Last. congruence.
Qed.
