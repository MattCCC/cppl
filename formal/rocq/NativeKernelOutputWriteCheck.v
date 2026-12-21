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
Import ListNotations.
Local Open Scope Z_scope.

Definition retained_sites ws := map write_site (filter (fun w => negb (calls_erase w)) ws).

(* Insertion of increasing keys visits the retained nodes in key order.
   Checking the final tree alone would also accept exchanged payloads
   at two distinct insert responses. *)
Definition read_writes E bs log ws out dst D :=
  match audit_events log with
  | None => None
  | Some initial =>
    let actions := write_actions E (serial initial) ws in
    if follows_rows E bs D actions then
      match read_result E bs log actions out dst (negated_terms D) with
      | None => None
      | Some tree =>
        let sites := retained_sites ws in
        if list_eq_dec Z.eq_dec (tree_order (output_address (rev sites)) tree) sites
        then Some tree else None
      end
    else None
  end.

Definition writes_verified E bs log ws out dst D s tree :=
  exists id saved,
    let actions := write_actions E id ws in
    let sites := retained_sites ws in
    audit_events log = Some (Arena id saved) /\
    write_room E (map snd saved) ws = true /\
    lifetime_result log actions (Arena id saved)
      (after_writes E id saved ws) (live_writes E id ws) /\
    accounted_steps E bs D log actions /\
    output_contract E bs log actions s out dst D tree /\
    output_tree (rev sites) (pack out) (pack out dst) (subtract_rows D []) tree /\
    tree_order (output_address (rev sites)) tree = sites /\
    map (read_pair_at (pack out)) sites = enc_terms (subtract_rows D []).

Theorem checked_writes : forall E bs log ws out dst D tree s,
  In null_block bs -> In (occupied_stack s) bs -> increasing D ->
  rows_fit (subtract_rows D []) ->
  read_writes E bs log ws out dst D = Some tree ->
  writes_verified E bs log ws out dst D s tree.
Proof.
  intros * Null Stack Sorted Fit Read. unfold read_writes in Read.
  destruct (audit_events log) as [[id saved]|] eqn:Start;[|discriminate].
  cbn [serial] in Read.
  destruct (follows_rows _ _ _ _) eqn:Steps;[|discriminate].
  destruct (read_result _ _ _ _ _ _ _) as [t|] eqn:Result;[|discriminate].
  destruct (list_eq_dec _ _ _) as [Order|];[|discriminate]. injection Read as ->.
  pose proof (verified_output _ _ _ _ _ _ _ _ _ Null Stack Sorted Fit Result) as Output.
  assert (Inc : increasing (subtract_rows D [])) by (apply increasing_subtract_rows;constructor).
  rewrite (negated_terms_exact _ Sorted) in Result.
  destruct (proj1 (read_result_exact _ _ _ _ _ _ _ _ _ Null Stack Fit Inc) Result)
    as (initial & final & own & Scope & Sizes & Abi & Dis & Alloc & Tree).
  pose proof (checked_steps _ _ _ _ _ _ _ _ Scope Dis Steps) as Account.
  pose proof (output_lifetimes _ _ _ _ _ Scope) as Life.
  rewrite (write_scope E _ _ _ _ Start) in Scope.
  destruct (write_room _ _ _) eqn:Room;[|discriminate]. injection Scope as <- <- <-.
  pose proof (proj2 (output_space_exact _ _ _) (conj Abi (conj Dis Alloc))) as Space.
  pose proof (proj1 (output_addresses _ _ _ _ Space Null Stack)) as Book.
  destruct (delivered_table _ _ _ _ _ Book Fit Inc Tree) as [_ [_ [_ Pairs]]].
  rewrite live_addresses in Tree,Pairs.
  exists id,saved. split;[exact Start|]. split;[exact Room|]. split;[exact Life|].
  split;[exact Account|]. split;[exact Output|]. split;[exact Tree|].
  split;[exact Order|]. unfold retained_sites in *. now rewrite Order in Pairs.
Qed.
