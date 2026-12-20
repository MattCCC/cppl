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
  NativeKernelCopyDemands NativeKernelRequestService NativeKernelRequestTrace NativeKernelRowRequests NativeKernelCopyOperation NativeKernelMapDeclaration NativeKernelScopedCopy NativeKernelRowOnlyCapacity.
Import ListNotations.

(* The platform is consulted once per row when neither field owns
   additional blocks. The positions here count actual allocation asks. *)
Lemma row_only_stored : forall o k t rows, flat_map row_children rows = [] ->
  stored (VMap o k t rows) = List.repeat (Row k t) (length rows).
Proof.
  intros o k t rows. induction rows as [|[x y] rows IH]; intros Inline; [reflexivity|].
  cbn [flat_map] in Inline. apply app_eq_nil in Inline as [Head Tail].
  rewrite stored_row, Head, (IH Tail). reflexivity.
Qed.

Lemma row_only_needs : forall o k t rows, copying (VMap o k t rows) = CopyOk ->
  flat_map row_children rows = [] ->
  copy_needs (VMap o k t rows) = List.repeat (Row k t) (length rows).
Proof.
  intros * Ok Inline. rewrite (successful_needs _ Ok). now apply row_only_stored.
Qed.

Definition row_denied E op k t i :=
  refuses E op i (Request (row_size E k t) (row_alignment E k t)).

Lemma row_service_step : forall E op k t i ds,
  serve E op i (Row k t :: ds) =
  if row_denied E op k t i then Some AllocationFailure else serve E op (S i) ds.
Proof.
  intros. cbn [serve demand_of bytes]. unfold row_denied.
  rewrite (proj2 (Z.ltb_ge _ _) (proj2 (row_positive E k t))). reflexivity.
Qed.

Lemma row_ask_count : forall E op k t count i,
  final_ask E op i (List.repeat (Row k t) count) = i + count.
Proof.
  intros E op k t count. induction count; intros i; cbn [List.repeat final_ask next_ask demand_of];
    [lia|rewrite IHcount; lia].
Qed.

Definition row_grants E op k t i count :=
  forall j, i <= j < i + count -> row_denied E op k t j = false.

Definition first_denial E op k t i count j :=
  i <= j < i + count /\ row_grants E op k t i (j - i) /\ row_denied E op k t j = true.

Theorem row_service_grants : forall E op k t count i,
  serve E op i (List.repeat (Row k t) count) = None <-> row_grants E op k t i count.
Proof.
  intros E op k t count. induction count as [|count IH]; intros i.
  - split; [intros _ j B; lia|reflexivity].
  - cbn [List.repeat]. rewrite row_service_step. destruct (row_denied E op k t i) eqn:Denied.
    + split; [discriminate|]. intros All. specialize (All i ltac:(lia)). congruence.
    + rewrite IH. unfold row_grants. split; intros All j B.
      * destruct (Nat.eq_dec j i) as [->|Other]; [exact Denied|apply All; lia].
      * apply All. lia.
Qed.

Theorem row_service_denial : forall E op k t count i e,
  serve E op i (List.repeat (Row k t) count) = Some e <->
    e = AllocationFailure /\ exists j, first_denial E op k t i count j.
Proof.
  intros E op k t count. induction count as [|count IH]; intros i e.
  - split; [discriminate|]. intros [_ [j [Bounds _]]]. lia.
  - cbn [List.repeat]. rewrite row_service_step. destruct (row_denied E op k t i) eqn:Denied.
    + split.
      * intros H. injection H as <-. split; [reflexivity|].
        exists i. split; [lia|]. split; [intros j B; lia|exact Denied].
      * intros [-> _]. reflexivity.
    + rewrite IH. split; intros [-> [j [Bounds [Earlier Last]]]]; split; [reflexivity| |reflexivity|].
      * exists j. split; [lia|]. split; [|exact Last].
        intros h B. destruct (Nat.eq_dec h i) as [->|Other]; [exact Denied|apply Earlier; lia].
      * assert (j <> i) by (intros ->; congruence).
        exists j. split; [lia|]. split; [|exact Last]. intros h B. apply Earlier. lia.
Qed.

Lemma first_denial_unique : forall E op k t i count j h,
  first_denial E op k t i count j -> first_denial E op k t i count h -> j = h.
Proof.
  intros * [J [A D]] [H [B F]]. destruct (Nat.lt_trichotomy j h) as [L|[Eq|G]].
  - specialize (B j ltac:(lia)). congruence.
  - exact Eq.
  - specialize (A h ltac:(lia)). congruence.
Qed.
