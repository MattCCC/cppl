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
From CppL Require Import NativeKernelOutputPendingGrant NativeKernelWalkRowBlock NativeKernelByteCoverage NativeKernelWalkCyclePost NativeKernelWalkRowSource NativeKernelWalkFresh.
From CppL Require Import NativeKernelOutputPendingBytes NativeKernelSysvWrap NativeKernelOutputDifference NativeKernelLinear.
Import ListNotations.
Local Open Scope Z_scope.

Definition cut_inventory E bs log id saved ws site :=
  let before := after_writes E id saved ws in
  let next := serial before in
  let actions := write_actions E id ws ++ open_events E next site in
  let owned := open_grant E next site ++ live_writes E id ws in
  lifetime_result log actions (Arena id saved) (open_inventory E before site) owned /\
  forall pre post, actions = pre ++ post ->
    exists mid held, scoped_run (Arena id saved) pre mid held /\
      map snd held = map (node_at E) (node_bases held) /\ physical E bs (node_bases held).

Theorem restore_cut : forall E bs log id saved D ws site,
  placed_writes E bs log id saved D ws ->
  site_room E bs (after_writes E id saved ws) site = true ->
  cut_inventory E bs log id saved ws site.
Proof.
  intros * (Guard & Scope & _ & _ & _ & Space) Room.
  pose proof (charge_open _ _ _ _ _ _ _ _ Scope Room) as Open.
  pose proof (output_lifetimes _ _ _ _ _ Open) as Life.
  apply output_space_exact in Space as [_ [Dis _]].
  split;[exact Life|]. intros pre post Cut.
  destruct Life as [_ [_ [_ [Prefixes _]]]].
  destruct (Prefixes _ _ Cut) as (mid & held & Run & _).
  exists mid,held. split;[exact Run|].
  pose proof (proj1 (row_accounting _ _ _ _ Guard)) as Good.
  pose proof (open_events_fit _ _ _ _ Room) as Last.
  refine (prefix_physical _ _ _ _ _ _ Dis _ Run).
  pose proof (proj2 (Forall_app _ _ _) (conj Good Last)) as All.
  rewrite Cut in All. exact (proj1 (proj1 (Forall_app _ _ _) All)).
Qed.

Definition cut_safe E bs answer D (visits : list Z) stop (ws : list row_write) :=
  let done := length ws in
  length visits = S done /\
  emitted_pairs ws = enc_terms (subtract_rows (firstn done D) []) /\
  (forall w, In w ws -> table_abi E -> room_for E bs (write_site w) = true ->
    safe_store bs w) /\
  stores_placed E bs (firstn done D) ws /\
  exists k v (m r : bank),
    nth_error D done = Some (k,v) /\
    visits = map read_site ws ++ [r 15] /\
    read_pair_at m (r 15) = (VInt (KU 32) (Z.of_nat k), VInt (KI 128) v) /\
    halted_at answer m r stop /\
    (table_abi E -> pending_fits E bs (pending_site answer m r) = true ->
      final_update bs answer m r stop) /\
    forall log id saved,
      let site := pending_site answer m r in
      audit_events log = Some (Arena id saved) ->
      layout_check E bs saved ws = true ->
      site_room E bs (after_writes E id saved ws) site = true ->
      Forall (safe_store bs) ws /\ final_update bs answer m r stop /\
      cut_inventory E bs log id saved ws site.

Theorem protect_cut : forall E bs answer D visits stop ws, In null_block bs ->
  inserts_zero answer -> interrupted_rows answer D visits stop ws ->
  cut_safe E bs answer D visits stop ws.
Proof.
  intros * Null Fresh ([initial Earlier] & Size & Rows & Difference & k & v & m & r &
    Nth & Sites & Pair & Halt).
  (* Byte bounds for one store need neither an arena history nor the
     placement of later writes. Ownership still requires the full log. *)
  assert (Bytes : forall w, In w ws -> table_abi E ->
    room_for E bs (write_site w) = true -> safe_store bs w).
  { intros w Member Record Room.
    destruct (proj1 (Forall_forall _ _) Earlier _ Member) as (before & regs & n & next & Step & _).
    exact (store_bytes _ _ _ _ _ _ _ _ Record Null Room Step). }
  assert (Prefix : stores_placed E bs (firstn (length ws) D) ws).
  { intros log id saved Start Fit.
    pose proof (place_writes _ _ _ _ _ _ _ Start Rows Fit) as Placed.
    split;[exact Placed|].
    destruct Placed as (_ & _ & _ & Steps & _ & Space).
    apply output_space_exact in Space as [Record _]. apply node_abi_match in Record.
    apply Forall_forall. intros w Member.
    destruct (write_issued E ws id w Member) as [key Issued].
    exact (Bytes w Member Record (grant_address _ _ _ _ _ _ _ Steps Issued)). }
  split;[exact Size|]. split;[exact Difference|]. split;[exact Bytes|].
  split;[exact Prefix|]. exists k,v,m,r.
  split;[exact Nth|]. split;[exact Sites|]. split;[exact Pair|]. split;[exact Halt|].
  split;[intros Abi Fit;exact (last_update_bytes _ _ _ _ _ _ Abi Null Fresh Halt Fit)|].
  intros log id saved site Start Fit Room.
  destruct (Prefix log id saved Start Fit) as [Placed Safe].
  pose proof (restore_cut _ _ _ _ _ _ _ _ Placed Room) as Inventory.
  destruct Placed as (_ & _ & _ & _ & _ & Space).
  apply output_space_exact in Space as [Record _]. apply node_abi_match in Record.
  exact (conj Safe (conj (last_update_safe _ _ _ _ _ _ _ Record Null Fresh Halt Room) Inventory)).
Qed.
