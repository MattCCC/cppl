From Stdlib Require Import List Arith Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxRepresentation NativeKernelLinearState NativeKernelLinear NativeKernelOrderedTable
  NativeKernelOrderedTableCopy NativeKernelCallerLifetime NativeKernelMemoryEntry
  NativeKernelImageStorage NativeKernelImageNodes NativeKernelSubtractCopy
  NativeKernelSubtractAgreement NativeKernelSubtractDecision NativeKernelNodeCapacity
  NativeKernelExpressionRead NativeKernelExpressionExit NativeKernelExpressionScan
  NativeKernelScannedSubtraction NativeKernelImageExecution NativeKernelPlacedSubtract
  NativeKernelTablePairRead NativeKernelSubtractionInputs NativeKernelStackOwners
  NativeKernelStackOperands NativeKernelArgumentImage NativeKernelBorrowedWindow
  NativeKernelNestedDonor NativeCxxOperands NativeKernelNestedCheck.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState
  NativeKernelAllocationLog NativeKernelAllocationImage NativeKernelAllocationPacking
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelNodeRetry.
From CppL Require Import NativeKernelTableRead NativeKernelTreeRead NativeKernelOrderedTableHistory NativeKernelMemoryImage.
From CppL Require Import NativeKernelObservedLedger NativeKernelExpressionImage NativeKernelGrantOwnership NativeKernelCellTickets.
From CppL Require Import NativeKernelGrantSections.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* Slot i in the in-order list belongs to lifetime i of this section,
   even when the arena stores newer grants first. *)
Fixpoint tag_cells (xs ids : list nat) : nat -> nat :=
  match xs,ids with
  | x :: tail,id :: more => put_ticket (tag_cells tail more) x id
  | _,_ => fun _ => 0
  end.

Lemma tag_fresh_tail : forall tag xs x id, ~ In x xs ->
  map (put_ticket tag x id) xs = map tag xs.
Proof.
  intros * Fresh. apply map_ext_in. intros y Member. unfold put_ticket.
  destruct (Nat.eqb_spec y x);[subst;contradiction|reflexivity].
Qed.

Theorem tag_cells_exact : forall xs ids, NoDup xs -> length ids = length xs ->
  map (tag_cells xs ids) xs = ids.
Proof.
  intros xs ids All. revert ids. induction All as [|x tail Fresh Unique IH];
    intros [|id more] Size;try discriminate;[reflexivity|].
  cbn [tag_cells map]. rewrite tag_fresh_tail by exact Fresh.
  rewrite IH by now injection Size. unfold put_ticket. now rewrite Nat.eqb_refl.
Qed.

Lemma tags_at : forall xs ids i x,
  NoDup xs -> length ids = length xs -> nth_error xs i = Some x ->
  nth_error ids i = Some (tag_cells xs ids x).
Proof.
  intros * Unique Size At.
  pose proof (f_equal (fun ys => nth_error ys i) (tag_cells_exact _ _ Unique Size)) as Map.
  cbn beta in Map. rewrite nth_error_map,At in Map. exact (eq_sym Map).
Qed.

Lemma tags_unique_on_cells : forall xs ids, NoDup xs -> length ids = length xs ->
  forall tag, map tag xs = ids -> forall x, In x xs -> tag x = tag_cells xs ids x.
Proof.
  intros * Unique Size tag Map x Member. apply In_nth_error in Member as [i At].
  pose proof (tags_at _ _ _ _ Unique Size At) as Same.
  pose proof (f_equal (fun ys => nth_error ys i) Map) as Hit.
  cbn beta in Hit. rewrite nth_error_map,At,Same in Hit. now injection Hit.
Qed.

Lemma ticket_extensional : forall a b : grants,
  map fst a = map fst b -> map snd a = map snd b -> a = b.
Proof.
  induction a as [|[id ptr] tail IH];intros [|[key addr] more] Keys Blocks;
    try discriminate;[reflexivity|].
  cbn [map fst snd] in *. injection Keys as -> Keys. injection Blocks as -> Blocks.
  f_equal. now apply IH.
Qed.

Theorem ticket_lookup : forall xs ids loc selected,
  NoDup xs -> map fst selected = ids -> map snd selected = map loc xs ->
  tickets (tag_cells xs ids) loc xs = selected.
Proof.
  intros * Unique Keys Blocks. apply ticket_extensional.
  - rewrite ticket_ids,Keys. apply tag_cells_exact;[exact Unique|].
    rewrite <- Keys,length_map.
    pose proof (f_equal (@length _) Blocks) as Size. now rewrite !length_map in Size.
  - now rewrite ticket_blocks.
Qed.

Theorem ticket_at : forall xs ids (loc : nat -> block) selected i x,
  NoDup xs -> map fst selected = ids -> map snd selected = map loc xs ->
  nth_error xs i = Some x ->
  nth_error selected i = Some (tag_cells xs ids x,loc x).
Proof.
  intros * Unique Keys Blocks At.
  rewrite <- (ticket_lookup _ _ _ _ Unique Keys Blocks).
  unfold tickets. now rewrite nth_error_map,At.
Qed.
