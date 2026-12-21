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
Import ListNotations.
Local Open Scope Z_scope.

Definition fits_caller E bs ws :=
  forallb (fun w => room_for E bs (write_site w)) ws.

(* Once each erase has been derived from the instruction results, the
   per-row checks reduce to placement against the caller's footprint. *)
Theorem row_guard_reduces : forall E bs D ws id, Forall2 wrote_row D ws ->
  follows_rows E bs D (write_actions E id ws) = fits_caller E bs ws.
Proof.
  intros * Writes. revert id. induction Writes as [|[k v] w D ws Row Rest IH];
    intro id;[reflexivity|].
  destruct Row as (_ & _ & _ & _ & Drop). cbn [snd] in Drop.
  cbn [write_actions follows_rows].
  destruct (block_same (write_block E w) (node_at E (NativeCxxRepresentation.base (write_block E w)))) as [_|Neq];
    [|exfalso;apply Neq;reflexivity].
  change (NativeCxxRepresentation.base (write_block E w)) with (write_site w).
  unfold after_grant. rewrite Drop. destruct (v =? 0).
  - rewrite Nat.eqb_refl. change (NativeCxxRepresentation.base (write_block E w)) with (write_site w).
    rewrite Z.eqb_refl. cbn [andb]. rewrite IH. reflexivity.
  - rewrite IH. reflexivity.
Qed.

Definition layout_check E bs (saved : grants) ws :=
  output_space E bs [] && write_room E (map snd saved) ws && fits_caller E bs ws.

Definition placed_writes E bs log id saved D ws :=
  let actions := write_actions E id ws in
  let final := after_writes E id saved ws in
  let own := live_writes E id ws in
  let sites := rev (retained_sites ws) in
  follows_rows E bs D actions = true /\
  output_scope log actions = Some (Arena id saved,final,own) /\
  lifetime_result log actions (Arena id saved) final own /\
  accounted_steps E bs D log actions /\
  all_nodes E own = true /\ output_space E bs sites = true.

Theorem place_writes : forall E bs log id saved D ws,
  audit_events log = Some (Arena id saved) -> Forall2 wrote_row D ws ->
  layout_check E bs saved ws = true -> placed_writes E bs log id saved D ws.
Proof.
  intros * Start Rows Guard. unfold layout_check in Guard.
  apply andb_true_iff in Guard as [[Abi Room]%andb_true_iff Fits].
  apply output_space_exact in Abi as (Record & Dis & _).
  assert (Check : follows_rows E bs D (write_actions E id ws) = true)
    by (rewrite (row_guard_reduces _ _ _ _ _ Rows);exact Fits).
  pose proof (write_scope E _ _ _ ws Start) as Scope. rewrite Room in Scope.
  pose proof (proj2 (output_scope_sound _ _ _ _ _ Scope)) as Run.
  destruct (row_accounting _ _ _ _ Check) as [Events _].
  destruct (prefix_physical _ _ _ _ _ _ Dis Events Run) as [Sized Physical].
  split;[exact Check|]. split;[exact Scope|].
  split;[exact (output_lifetimes _ _ _ _ _ Scope)|].
  split;[exact (checked_steps _ _ _ _ _ _ _ _ Scope Dis Check)|].
  split;[now apply all_nodes_exact|]. apply output_space_exact.
  rewrite live_addresses in Physical. exact (conj Record (conj Dis Physical)).
Qed.
