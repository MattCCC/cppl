From Stdlib Require Import Sorting.Sorted List ZArith Bool Lia Permutation.
From CppL Require Import LinearCanonical NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelOrderedTableStorage
  NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking
  NativeKernelPhysicalNodes NativeWideMemory NativeX86Copy NativeWideFrame NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeKernelSysvFrames NativeKernelWalkLinks NativeKernelWalkFrame NativeKernelWalkRowFrame.
From CppL Require Import NativeKernelTableRegion.
From CppL Require Import NativeKernelTableLayout.
From CppL Require Import NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkDispatch NativeKernelTableWords.
From CppL Require Import NativeKernelTableInstall NativeKernelTablePlan.
From CppL Require Import NativeKernelTableBuild NativeKernelTableLinked.
From CppL Require Import NativeKernelTableDeploy.
From CppL Require Import NativeKernelTableBind NativeKernelSysvInputs NativeKernelSysvOperands NativeKernelSysvLayout NativeKernelSysvInstalled NativeKernelSysvSetup.
From CppL Require Import NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTableHistory NativeKernelTableRead.
From CppL Require Import NativeKernelExpressionScan.
From CppL Require Import NativeKernelTableCaller NativeKernelImageStorage NativeKernelTableExtract NativeKernelWalkMachineTotal.
From CppL Require Import NativeKernelTablePrepared.
Import ListNotations.
Local Open Scope Z_scope.

Definition contains_byte b a := NativeCxxRepresentation.base b <= a <
  NativeCxxRepresentation.base b + extent b.

Theorem rest_avoids : forall b bs c a, disjoint (b :: bs) -> In c bs ->
  contains_byte c a -> ~contains_byte b a.
Proof.
  intros * D I C. apply scan_exact in D. cbn [scan_blocks] in D.
  destruct (proj1 (andb_true_iff _ _) D) as [Room Good].
  unfold room_between in Room. apply andb_true_iff in Room as [_ All].
  pose proof (proj1 (forallb_forall _ _) All c I) as G.
  unfold separate in G. rewrite orb_true_iff, !Z.leb_le in G. unfold contains_byte in *. lia.
Qed.

Theorem rest_live : forall b bs, disjoint (b :: bs) -> disjoint bs.
Proof.
  intros * D. apply scan_exact in D. cbn [scan_blocks] in D.
  apply andb_true_iff in D as [_ T]. now apply scan_exact.
Qed.

Theorem caller_avoids : forall s bs p q b a,
  disjoint (caller_reserve s bs p q) -> In b bs -> contains_byte b a ->
  a <> frame_location s 136 /\ ~contains_byte (owner_region p) a /\
  ~contains_byte (owner_region q) a.
Proof.
  intros * D I C. unfold caller_reserve, table_reserve in D.
  apply rest_live in D.
  pose proof (rest_avoids _ _ b a D (or_intror (or_intror I)) C) as S.
  apply rest_live in D.
  pose proof (rest_avoids _ _ b a D (or_intror I) C) as Q.
  apply rest_live in D. pose proof (rest_avoids _ _ b a D I C) as P.
  split;[|exact (conj P Q)]. unfold frame_location, contains_byte, occupied_stack in *.
  cbn [NativeCxxRepresentation.base extent] in S. lia.
Qed.

Theorem input_frame : forall E s bs p q t m pc x y place n,
  table_abi E -> NoDup (cells t) -> field_fits p -> field_fits q ->
  disjoint (caller_reserve s bs p q) ->
  table_input E s bs p q t m pc x y = Some (place,n) ->
  forall b, In b bs -> forall a, contains_byte b a -> n a = m a.
Proof.
  intros * Abi N P Q D Load b I a C.
  destruct (caller_avoids _ _ _ _ _ _ D I C) as (Stack & Left & Right).
  unfold contains_byte, owner_region in Left,Right.
  cbn [NativeCxxRepresentation.base extent] in Left,Right.
  assert (Member : In b (table_reserve s (owner_region p :: bs)))
    by (right;right;right;exact I).
  unfold table_input, table_caller in Load.
  rewrite (bound_reserve E s _ q t _ place n b a Abi N Member C ltac:(lia) Load).
  unfold build_input. rewrite installed_other.
  - unfold put. destruct (Z.eqb_spec a (frame_location s 136)); [contradiction|reflexivity].
  - intros Hit. exact (Left (proj1 (operand_footprint _ _ P Hit))).
  - intros Hit. exact (Right (proj1 (operand_footprint _ _ Q Hit))).
Qed.
