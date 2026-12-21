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
From CppL Require Import NativeKernelOutputWriteSpace NativeKernelWalkRowBlock NativeKernelWalkRowExit NativeKernelWalkCycle NativeKernelOutputWritePath NativeKernelOutputMachineWrites NativeKernelByteCoverage NativeKernelWalkReplies.
Import ListNotations.
Local Open Scope Z_scope.

Definition safe_store bs w :=
  let p := write_site w in
  let before := insert_state w in
  let after := row_cpu (write_exit w) in
  node_extent p /\ field_fits p /\
  offset p 16 = p+16 /\ offset p 24 = p+24 /\ (8 | p+16) /\ (8 | p+24) /\
  in_kind (KI 128) (coefficient_delta before) = true /\
  spells true (KI 128) (octets 16 (view (mem after)) (p+16))
    (convert (KI 128) (coefficient_delta before)) /\
  forall b, In b bs -> forall a, block_start b <= a < block_end b ->
    view (mem after) a = view (mem before) a.

Lemma path_writes : forall answer limit m st ws last ret,
  write_path answer limit m st ws last ret ->
  forall w, In w ws -> exists before r n next, completed_write answer before r w n next.
Proof.
  intros * Path. induction Path as [|m r zf x n next u xs last ret Completed Cursor Path IH];
    intros w I;[contradiction|].
  destruct I as [<-|InTail];[exists m,r,n,next;exact Completed|exact (IH _ InTail)].
Qed.

Lemma store_bytes : forall E bs w answer m r n next,
  table_abi E -> In null_block bs -> room_for E bs (write_site w) = true ->
  completed_write answer m r w n next -> safe_store bs w.
Proof.
  intros * Abi Null Room (_ & _ & _ & _ & _ & Post & Fit & _).
  pose proof (NativeKernelTableRegion.allocated_node _ _ _ Abi Null Room) as Node.
  destruct (table_available _ _ _ Abi Room) as (Lo & Hi & Align & Outside).
  assert (Field : field_fits (write_site w)) by (unfold field_fits;split;[lia|];split;[lia|exact Align]).
  destruct (field_offsets _ Field) as (Low & High & A & B).
  destruct Post as (_ & _ & Value & Words & Frame).
  split;[exact Node|]. split;[exact Field|]. split;[exact Low|]. split;[exact High|].
  split;[exact A|]. split;[exact B|]. split;[exact Fit|]. split.
  - rewrite <- Value. exact (field_representation _ _ Words Field).
  - intros b I a Bounds. pose proof (proj1 (Forall_forall _ _) Outside b I) as Gap.
    pose proof (proj2 (containing_word_bounds a)) as Word.
    unfold block_end,block_start in Bounds. unfold excludes in Gap.
    unfold view. change (a - a mod 8) with (containing_word a).
    unfold write_site in Low,High,Gap. rewrite Frame;[reflexivity|lia|lia].
Qed.

Theorem written_bytes_safe : forall E bs log ws out dst D s tree tls answer limit entry e,
  In null_block bs -> writes_verified E bs log ws out dst D s tree ->
  machine_path tls answer limit entry ws e -> Forall (safe_store bs) ws.
Proof.
  intros * Null Checked Path. destruct (write_space _ _ _ _ _ _ _ _ _ Checked) as [Abi Space].
  destruct Path as [[_ ->]|(u & st & m & r & _ & _ & Steps & _)];[constructor|].
  apply Forall_forall. intros w Member.
  destruct (path_writes _ _ _ _ _ _ _ Steps _ Member) as (before & regs & n & next & Step).
  exact (store_bytes _ _ _ _ _ _ _ _ Abi Null (Space w Member) Step).
Qed.
