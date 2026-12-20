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
Import ListNotations.
Local Open Scope Z_scope.

(* Both the topology and the initial coefficients come from the placed
   representation.  The caller does not supply a linked-tree witness. *)
Definition input_rep s p q dst tls n r place t pc x y :=
  entry_tree s p q dst tls n r place t /\ placed_tree n place 0 t /\
  n (frame_location s 136) = pc /\ empty_operand n p x /\ read_wide n q = y /\
  map (read_pair_at n) (tree_order place t) = rows t.

Theorem input_representation : forall E s bs p q dst t m pc x y place n (tls : bank) r,
  table_abi E -> tree_ready t -> valid_setup s p q dst pc x y = true ->
  separated p q -> data_words m -> data_words r -> word (tls 40) ->
  table_input E s bs p q t m pc x y = Some (place,n) ->
  input_rep s p q dst tls n r place t pc x y.
Proof.
  intros * Abi (D & B & Types) Valid Apart W Reg Guard Input.
  destruct (table_arguments _ _ _ _ _ _ _ _ _ _ _ _ _ Abi D Valid Apart W Input)
    as (Return & Left & Root & Const).
  destruct (prepared_setup _ _ _ _ _ _ _ Valid _ W) as [W' _].
  unfold table_input, table_caller in Input.
  destruct (bound_representation _ _ _ _ _ _ _ _ Abi D B Types W' Input)
    as (Words & Tree & Clear & _).
  pose proof (proj1 (proj1 (valid_setup_exact _ _ _ _ _ _ _) Valid)) as Args.
  split.
  - exact (conj Args (conj Words (conj Reg (conj Guard
      (conj Root (conj (placed_links _ _ _ _ Tree) Clear)))))).
  - exact (conj Tree (conj Return (conj Left (conj Const (placed_rows_exact _ _ _ _ Tree Types))))).
Qed.

Definition caller_reserve s bs p q := table_reserve s (owner_region q :: owner_region p :: bs).

Theorem input_exhaustion : forall E s bs p q t m pc x y,
  disjoint (caller_reserve s bs p q) ->
  (table_input E s bs p q t m pc x y = None <->
   ~exists ps, length ps = length (cells t) /\ physical E (caller_reserve s bs p q) ps).
Proof.
  intros * Disjoint.
  rewrite <- (table_exhaustion E s (owner_region q :: owner_region p :: bs) t Disjoint).
  unfold table_input, table_caller, bind_table. destruct (table_space _ _ _ _);
    split;try reflexivity;discriminate.
Qed.

Theorem input_exists : forall E s bs p q t m pc x y,
  disjoint (caller_reserve s bs p q) ->
  (exists ps, length ps = length (cells t) /\ physical E (caller_reserve s bs p q) ps) ->
  exists place n, table_input E s bs p q t m pc x y = Some (place,n).
Proof.
  intros * D Space. destruct (table_input E s bs p q t m pc x y) as [[place n]|] eqn:H.
  - exists place,n. reflexivity.
  - exact (False_rect _ (proj1 (input_exhaustion _ _ _ _ _ _ _ _ _ _ D) H Space)).
Qed.
