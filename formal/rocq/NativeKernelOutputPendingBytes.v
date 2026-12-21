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
From CppL Require Import NativeKernelSysvWrap.
Import ListNotations.
Local Open Scope Z_scope.

(* The payload at an overflow branch contains the wrapped machine
   value. It is not a successful mathematical subtraction. *)
Definition intermediate_store bs s e :=
  let p := regs s 0 in
  let out := mem (row_cpu e) in
  node_extent p /\ field_fits p /\
  spells true (KI 128) (octets 16 (view out) (p+16))
    (convert (KI 128) (coefficient_delta s)) /\
  forall b, In b bs -> forall a, block_start b <= a < block_end b ->
    view out a = view (mem s) a.

Lemma pending_bytes : forall E bs s e,
  table_abi E -> In null_block bs -> room_for E bs (regs s 0) = true ->
  data_words (mem s) -> replay_row s = Some e -> intermediate_store bs s e.
Proof.
  intros * Abi Null Room Words Row.
  destruct (proj2 (row_output _ _ Words Row)) as (_ & _ & Value & Data & Frame).
  destruct (table_available _ _ _ Abi Room) as (Lo & Hi & Align & Outside).
  assert (Field : field_fits (regs s 0)) by (unfold field_fits;split;[lia|];split;[lia|exact Align]).
  split;[exact (NativeKernelTableRegion.allocated_node _ _ _ Abi Null Room)|].
  split;[exact Field|]. split.
  - rewrite <- Value. exact (field_representation _ _ Data Field).
  - intros b I a Range. pose proof (proj1 (Forall_forall _ _) Outside b I) as Gap.
    destruct (field_offsets _ Field) as (L & H & _).
    pose proof (proj2 (containing_word_bounds a)) as Word.
    unfold block_end,block_start in Range. unfold excludes in Gap.
    unfold view. change (a - a mod 8) with (containing_word a).
    rewrite Frame;[reflexivity|lia|lia].
Qed.

Definition final_update bs (answer : replies) m r stop :=
  match stop with
  | MissingService req =>
    match callee req with
    | InsertSymbol => pending_site answer m r = None
    | RemoveSymbol =>
      exists s args u, answer (insert_request m r) = Some s /\
        req = erase_request u args /\ answer req = None /\
        intermediate_store bs s (RowRemove 163 args u) /\ read_wide (mem u) (regs s 0) = 0
    end
  | OverflowEdge pc u =>
    exists s, answer (insert_request m r) = Some s /\
      intermediate_store bs s (RowOverflow pc u) /\ ~ fits_i128 (coefficient_delta s)
  end.

Definition pending_fits E bs site :=
  match site with
  | None => true
  | Some p => room_for E bs p
  end.

Lemma last_update_bytes : forall E bs answer m r stop,
  table_abi E -> In null_block bs -> inserts_zero answer ->
  halted_at answer m r stop -> pending_fits E bs (pending_site answer m r) = true ->
  final_update bs answer m r stop.
Proof.
  intros * Abi Null Fresh Halt Room. unfold pending_site in Room.
  destruct stop as [req|pc u].
  - destruct Halt as [Absent [->|(s & args & u & Reply & Row & -> & _ & Zero)]].
    + change (pending_site answer m r = None). unfold pending_site. now rewrite Absent.
    + rewrite Reply in Room. rename Room into Fit.
      exists s,args,u. split;[exact Reply|]. split;[reflexivity|]. split;[exact Absent|].
      split;[exact (pending_bytes _ _ _ _ Abi Null Fit (proj1 (Fresh _ _ _ Reply)) Row)|exact Zero].
  - destruct Halt as (_ & Bad & s & Reply & Row & _).
    rewrite Reply in Room. rename Room into Fit.
    exists s. split;[exact Reply|]. split.
    + exact (pending_bytes _ _ _ _ Abi Null Fit (proj1 (Fresh _ _ _ Reply)) Row).
    + rewrite (fresh_delta _ _ _ _ Fresh Reply). exact Bad.
Qed.

Theorem last_update_safe : forall E bs final answer m r stop,
  table_abi E -> In null_block bs -> inserts_zero answer ->
  halted_at answer m r stop -> site_room E bs final (pending_site answer m r) = true ->
  final_update bs answer m r stop.
Proof.
  intros * Abi Null Fresh Halt Room.
  apply (last_update_bytes E bs answer m r stop Abi Null Fresh Halt).
  destruct (pending_site answer m r);[|reflexivity].
  now apply andb_true_iff in Room as [Fit _].
Qed.
