From Stdlib Require Import Sorting.Sorted List ZArith Bool Lia Permutation.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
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
Import ListNotations.
Local Open Scope Z_scope.

Definition table_caller E s bs p q t m := bind_table E s (owner_region p :: bs) q t m.

Theorem table_left_preserved : forall E s bs p q t m place n x,
  table_abi E -> NoDup (cells t) -> field_fits p -> separated p q ->
  table_caller E s bs p q t m = Some (place,n) ->
  empty_operand m p x -> empty_operand n p x.
Proof.
  intros * Abi D Fit Apart H L. refine (operand_preserved m p n _ x L).
  intros a T. destruct (operand_footprint p a Fit T) as [B _].
  assert (I : In (owner_region p) (table_reserve s (owner_region p :: bs)))
    by (right;right;left;reflexivity).
  assert (Ne : a <> q) by (unfold separated in Apart;lia).
  exact (bound_reserve E s _ q t m place n _ a Abi D I B Ne H).
Qed.

Theorem table_constant_preserved : forall E s bs p q t m place n,
  table_abi E -> NoDup (cells t) -> field_fits q ->
  table_caller E s bs p q t m = Some (place,n) ->
  n q = tree_root place t /\ read_wide n q = read_wide m q.
Proof.
  intros * Abi D Fit H. unfold table_caller in H.
  destruct (bound_owner _ _ _ _ _ _ _ _ Abi D H) as [Root Same].
  destruct (field_offsets _ Fit) as [L [U _]].
  split;[exact Root|]. unfold read_wide, low, high. rewrite L, U.
  rewrite (Same (q+16) ltac:(lia)), (Same (q+24) ltac:(lia)). reflexivity.
Qed.

Theorem table_return_preserved : forall E s bs p q t m place n,
  table_abi E -> NoDup (cells t) -> outside_frames s q 32 ->
  table_caller E s bs p q t m = Some (place,n) ->
  n (frame_location s 136) = m (frame_location s 136).
Proof.
  intros * Abi D Far H.
  assert (I : In (occupied_stack s) (table_reserve s (owner_region p :: bs)))
    by (right;left;reflexivity).
  refine (bound_reserve E s _ q t m place n _ _ Abi D I _ _ H).
  - unfold frame_location, occupied_stack. cbn [NativeCxxRepresentation.base extent]. lia.
  - unfold outside_frames in Far. unfold frame_location. lia.
Qed.

Definition table_input E s bs p q t m pc x y :=
  table_caller E s bs p q t (build_input s p q m pc x y).

Theorem table_arguments : forall E s bs p q dst t m pc x y place n,
  table_abi E -> NoDup (cells t) -> valid_setup s p q dst pc x y = true ->
  separated p q -> data_words m ->
  table_input E s bs p q t m pc x y = Some (place,n) ->
  n (frame_location s 136) = pc /\ empty_operand n p x /\
  n q = tree_root place t /\ read_wide n q = y.
Proof.
  intros * Abi D Valid Apart W H.
  destruct (prepared_setup _ _ _ _ _ _ _ Valid _ W) as [W' [Pc [L [_ Y]]]].
  destruct (proj1 (valid_setup_exact _ _ _ _ _ _ _) Valid)
    as [[Stack P Q Out Left Right Output] _].
  unfold table_input in H.
  destruct (table_constant_preserved _ _ _ _ _ _ _ _ _ Abi D Q H) as [Root Constant].
  exact (conj (eq_trans (table_return_preserved _ _ _ _ _ _ _ _ _ Abi D Right H) Pc)
    (conj (table_left_preserved _ _ _ _ _ _ _ _ _ _ Abi D P Apart H L)
      (conj Root (eq_trans Constant Y)))).
Qed.
