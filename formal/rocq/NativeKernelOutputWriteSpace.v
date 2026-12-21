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
Import ListNotations.
Local Open Scope Z_scope.

Lemma physical_shuffle : forall E bs ps qs,
  Permutation ps qs -> physical E bs ps -> physical E bs qs.
Proof.
  intros * Order [D Fit]. split.
  - eapply disjoint_transport;[exact D|]. apply Permutation_app_tail,Permutation_map. exact Order.
  - exact (Permutation_Forall Order Fit).
Qed.

(* Inspect the cut just after the grant. At this cut the node is
   still live even when the very next event is its release. *)
Theorem grant_address : forall E bs D log actions id b,
  accounted_steps E bs D log actions -> In (GrantBlock id b) actions ->
  room_for E bs (NativeCxxRepresentation.base b) = true.
Proof.
  intros * (initial & final & own & Scope & Count & Peak & Prefix) Member.
  destruct (in_split _ _ Member) as (pre & post & Eq).
  destruct (Prefix _ _ Eq) as (mid & local & [_ [Run Own]] & _).
  assert (Cut : actions = (pre ++ [GrantBlock id b]) ++ post).
  { rewrite <- app_assoc. exact Eq. }
  destruct (Prefix _ _ Cut) as (after & held & [_ [Run' Own']] & _ & Layout).
  rewrite replay_append,Run in Run'. cbn [replay_events] in Run'.
  destruct (arena_step mid (GrantBlock id b)) as [added|] eqn:Step;[|discriminate].
  injection Run' as ->.
  assert (P : Permutation held ((id,b)::local)).
  { apply (Permutation_app_inv_r (active initial)).
    eapply Permutation_trans;[exact (owns_inventory _ _ _ Own')|].
    exact (Permutation_sym (owns_inventory _ _ _ (owns_grant _ _ _ _ _ _ Own Step))). }
  apply (physical_head E bs (NativeCxxRepresentation.base b) (node_bases local)).
  exact (physical_shuffle _ _ _ _ (Permutation_map NativeCxxRepresentation.base
    (Permutation_map snd P)) Layout).
Qed.

Lemma write_issued : forall E ws id w, In w ws ->
  exists key, In (GrantBlock key (write_block E w)) (write_actions E id ws).
Proof.
  intros E ws. induction ws as [|u ws IH];intros id w Member;[contradiction|].
  destruct Member as [<-|Tail];[exists id;now left|].
  destruct (IH (S id) _ Tail) as [key Issued]. exists key. cbn [write_actions]. right.
  destruct (calls_erase u);[now right|exact Issued].
Qed.

Theorem write_space : forall E bs log ws out dst D s tree,
  writes_verified E bs log ws out dst D s tree ->
  table_abi E /\ forall w, In w ws -> room_for E bs (write_site w) = true.
Proof.
  intros * (id & saved & _ & _ & _ & Account & Output & _).
  destruct Output as (initial & final & own & _ & _ & _ & Abi & _).
  split;[now apply node_abi_match|]. intros w I.
  destruct (write_issued E ws id w I) as [key Issued].
  exact (grant_address _ _ _ _ _ _ _ Account Issued).
Qed.
