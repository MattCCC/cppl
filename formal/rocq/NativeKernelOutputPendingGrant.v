From Stdlib Require Import List ZArith Bool Lia Permutation Sorting.Sorted.
From CppL Require Import NativeCxxPlatform NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxHeap NativeCxxRepresentation NativeKernelOrderedTable NativeKernelNodeFields
  NativeKernelTreeRead NativeKernelOutputAddresses NativeWideSubtract NativeX86Wide
  NativeX86Linear NativeWideMemory NativeWideInputs NativeX86Copy NativeX86Result
  NativeKernelSysvEncoding NativeKernelWalkFirst NativeKernelWalkLinks NativeKernelWalkDispatch
  NativeKernelWalkRowFrame NativeKernelTableWords NativeKernelTablePlan NativeKernelTableLinked.
From CppL Require Import NativeKernelOutputHeap NativeKernelOutputPool.
From CppL Require Import NativeKernelOutputInventory NativeKernelOutputLinks NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTableHistory NativeKernelTableRead NativeKernelTableExtract.
From CppL Require Import LinearCanonical NativeCxxLogic.
From CppL Require Import NativeKernelSubscriptReplay NativeKernelSubscriptAllocation NativeKernelNodePacking NativeKernelPhysicalNodes NativeKernelSysvFrames NativeKernelWalkFrame NativeKernelTableRegion NativeKernelTableLayout NativeKernelContainerOffsets NativeKernelTableCaptured NativeKernelOutputRead NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog NativeKernelOutputScope NativeKernelOutputLifetimes.
From CppL Require Import NativeX86Containers.
From CppL Require Import NativeKernelOutputResult NativeKernelOutputZeros NativeKernelLinear NativeKernelGrantOwnership NativeKernelScopedRecovery.
From CppL Require Import NativeKernelOutputFacts NativeKernelOutputWrites NativeKernelOutputWriteLog NativeKernelOutputActions NativeKernelImageStorage.
From CppL Require Import NativeKernelOutputWriteCheck NativeKernelAllocationCoverage NativeKernelSubscriptAllocation NativeKernelOrderedTableSteps.
From CppL Require Import NativeKernelOutputCoefficients NativeKernelOutputDifference NativeKernelOutputWriteCheck NativeKernelAllocationTickets NativeKernelAllocationLog NativeKernelOutputWriteSafety.
From CppL Require Import NativeKernelOutputTransient.
From CppL Require Import NativeKernelOutputWriteLayout NativeKernelOutputWriteSpace NativeKernelOutputMachineWrites NativeKernelOutputWritePath.
From CppL Require Import NativeKernelOutputPartialRows NativeKernelOutputPartialDifference NativeKernelOutputInterruption NativeKernelOutputPlacedStores NativeKernelWalkReplies NativeKernelWalkRowExit NativeKernelWalkStep NativeKernelAllocationState NativeKernelGrantOwnership.
Import ListNotations.
Local Open Scope Z_scope.

(* The interrupted row is charged only if its insert response was
   observed. No release is inferred from a pending erase request. *)
Definition pending_site (answer : replies) m r :=
  option_map (fun s => regs s 0) (answer (insert_request m r)).

Definition open_grant E next site : grants :=
  match site with
  | None => []
  | Some p => [(next,node_at E p)]
  end.

Definition open_events E next site :=
  match site with
  | None => []
  | Some p => [GrantBlock next (node_at E p)]
  end.

Definition site_room E bs h site :=
  match site with
  | None => true
  | Some p => room_for E bs p && room_between (node_at E p) (inventory h)
  end.

Definition open_inventory E final site :=
  Arena (serial final + length (open_grant E (serial final) site))%nat
    (open_grant E (serial final) site ++ active final).

Lemma pending_shape : forall answer m r stop, halted_at answer m r stop ->
  match stop with
  | MissingService req =>
    match callee req with
    | InsertSymbol => pending_site answer m r = None
    | RemoveSymbol => exists p, pending_site answer m r = Some p
    end
  | OverflowEdge _ _ => exists p, pending_site answer m r = Some p
  end.
Proof.
  intros * Halt. unfold pending_site.
  destruct stop as [req|pc u].
  - destruct Halt as [Missing [->|(s & args & u & Reply & _ & -> & _)]].
    + now rewrite Missing.
    + rewrite Reply. exists (regs s 0). reflexivity.
  - destruct Halt as (_ & _ & s & Reply & _). rewrite Reply. exists (regs s 0). reflexivity.
Qed.

Theorem charge_open : forall E bs log actions initial final own site,
  output_scope log actions = Some (initial,final,own) ->
  site_room E bs final site = true ->
  output_scope log (actions ++ open_events E (serial final) site) =
    Some (initial, open_inventory E final site, open_grant E (serial final) site ++ own).
Proof.
  intros * Scope Room. destruct (proj1 (output_scope_exact _ _ _ _ _) Scope) as (Start & Done & Active).
  apply output_scope_exact. split;[exact Start|]. split.
  - rewrite replay_append,Done. destruct site as [p|].
    + apply andb_true_iff in Room as [_ Free].
      cbn [open_events replay_events arena_step]. rewrite Nat.eqb_refl,Free.
      unfold open_inventory. cbn [open_grant length app andb]. now rewrite Nat.add_1_r.
    + unfold open_inventory. cbn [open_events replay_events open_grant length app].
      rewrite Nat.add_0_r. now destruct final.
  - cbn [open_inventory active]. rewrite Active,app_assoc. reflexivity.
Qed.

Theorem open_events_fit : forall E bs final site, site_room E bs final site = true ->
  Forall (event_fits E bs) (open_events E (serial final) site).
Proof.
  intros * Room. destruct site as [p|];[|constructor].
  apply andb_true_iff in Room as [Fit _]. constructor;[exact (conj eq_refl Fit)|constructor].
Qed.
