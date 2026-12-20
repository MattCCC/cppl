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
From CppL Require Import NativeKernelTablePrepared NativeKernelSysvReplayEntry NativeKernelWalkInorder NativeKernelWalkMachine NativeKernelWalkSummary NativeKernelWalkOffers NativeKernelWalkGuarded.
From CppL Require Import NativeKernelTableBoot NativeKernelWalkReplies NativeKernelWalkCyclePost NativeKernelWalkLoopPost NativeKernelSysvSimulator.
From CppL Require Import NativeKernelTableStarted.
Import ListNotations.
Local Open Scope Z_scope.

Definition replay_reserve im dst :=
  NativeCxxRepresentation.Block dst 64 :: allocations im.

(* Scan the caller heap and a concrete OrderedTable implementation of
   its right rows.  The two heaps can assign different object numbers.
   This path requires the left table to be empty. *)
Definition load_call E low under im M a b N owner s p q dst m pc :=
  match scan_operands E low under im M a b with
  | Some (([],x),(D,y)) =>
    Some (boot E s (replay_reserve im dst) p q dst N owner D m pc x y)
  | _ => None
  end.

Local Opaque boot scan_operands machine_at.

Theorem loaded_call : forall E low under im M a b N owner s p q dst m pc result,
  load_call E low under im M a b N owner s p q dst m pc = Some result <->
  exists x D y, scan_operands E low under im M a b = Some (([],x),(D,y)) /\
    boot E s (replay_reserve im dst) p q dst N owner D m pc x y = result.
Proof.
  intros. unfold load_call. split.
  - destruct (scan_operands _ _ _ _ _ _ _) as [[[R x] [D y]]|];[|discriminate].
    destruct R;[|discriminate]. intros Eq. injection Eq as <-.
    exists x,D,y. split; reflexivity.
  - intros (x & D & y & Scan & H). rewrite Scan, H. reflexivity.
Qed.

Theorem loaded_execution : forall E low under im M a b N owner s p q dst m pc t place n
  (tls r : bank) offer, table_abi E -> data_words m -> data_words r -> word (tls 40) ->
  load_call E low under im M a b N owner s p q dst m pc = Some (Started t place n) ->
  exists x D y visits last,
    scan_operands E low under im M a b = Some (([],x),(D,y)) /\
    input_rep s p q dst tls n r place t pc x y /\
    nodes_in N None t /\ rows t = enc_terms D /\
    machine_at s p q dst tls r offer t place n = Some (visits,last) /\
    subtraction_summary (checked_services place t offer) n s p place t visits last /\
    (forall ip c, last <> AwaitClone ip c) /\
    map (read_pair_at n) (tree_order place t) = enc_terms D.
Proof.
  intros * Abi W R Guard H. apply loaded_call in H as (x & D & y & Scan & Start).
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
    as [_ [(_ & Fit & Ord & _) _]].
  destruct (started_rep _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r Abi Fit Ord W R Guard Start)
    as (Input & Nodes & Rows).
  destruct (started_machine _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r offer Abi Fit Ord W R Guard Start)
    as (vs & last & Run).
  exists x,D,y,vs,last. exact (conj Scan (conj Input (conj Nodes (conj Rows Run)))).
Qed.

Theorem loaded_full_visit : forall E low under im M a b N owner s p q dst m pc t place n
  (tls r : bank) offer visits e, table_abi E -> data_words m -> data_words r -> word (tls 40) ->
  load_call E low under im M a b N owner s p q dst m pc = Some (Started t place n) ->
  machine_at s p q dst tls r offer t place n = Some (visits,ConstantStop e) ->
  exists x D y, scan_operands E low under im M a b = Some (([],x),(D,y)) /\
    NoDup visits /\ map (read_pair_at n) visits = enc_terms D /\
    (forall i row, nth_error (enc_terms D) i = Some row ->
      exists cell, nth_error visits i = Some (place cell) /\
        nth_error (cells t) i = Some cell /\
        fetch N (member (at_cell cell) s_row) = Some (VPair (fst row) (snd row))).
Proof.
  intros * Abi W R Guard H Run. apply loaded_call in H as (x & D & y & Scan & Start).
  destruct (scan_operands_sound _ _ _ _ _ _ _ _ _ _ _ Scan)
    as [_ [(_ & Fit & Ord & _) _]].
  exists x,D,y. split;[exact Scan|].
  exact (started_complete _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tls r offer visits e
    Abi Fit Ord W R Guard Start Run).
Qed.
