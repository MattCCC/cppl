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
Import ListNotations.
Local Open Scope Z_scope.

Definition node_bases (own : grants) := map NativeCxxRepresentation.base (map snd own).
Definition all_nodes E (own : grants) :=
  forallb (fun b => extent b =? bytes (node_request E)) (map snd own).

Lemma all_nodes_exact : forall E own,
  all_nodes E own = true <-> map snd own = map (node_at E) (node_bases own).
Proof.
  intros E own. unfold all_nodes,node_bases. generalize (map snd own).
  induction l as [|[p size] rest IH];[split;reflexivity|].
  cbn [map forallb extent NativeCxxRepresentation.base].
  rewrite andb_true_iff,Z.eqb_eq,IH. unfold node_at,candidate. split.
  - intros [-> R]. f_equal. exact R.
  - intros Eq. injection Eq as Size Rest. exact (conj Size Rest).
Qed.

Definition read_result E bs log actions out dst R :=
  match output_scope log actions with
  | None => None
  | Some (_,_,own) =>
      let ps := node_bases own in
      if all_nodes E own && output_space E bs ps then
        inspect_output ps (pack out) (pack out dst) R
      else None
  end.

Definition returned_inventory E bs log actions out dst R t :=
  exists initial final own,
    output_scope log actions = Some (initial,final,own) /\
    let ps := node_bases own in
    map snd own = map (node_at E) ps /\
    node_record E /\ disjoint bs /\ physical E bs ps /\
    output_tree ps (pack out) (pack out dst) R t.

Theorem read_result_exact : forall E bs log actions out dst R t s,
  In null_block bs -> In (occupied_stack s) bs -> rows_fit R -> increasing R ->
  (read_result E bs log actions out dst R = Some t <->
   returned_inventory E bs log actions out dst R t).
Proof.
  intros * Null Stack Fit Sorted. unfold read_result. split.
  - destruct (output_scope log actions) as [[[initial final] own]|] eqn:Scope;[|discriminate].
    destruct (_ && _) eqn:Check;[|discriminate]. intros Read.
    apply andb_true_iff in Check as [Nodes Space].
    pose proof (proj1 (output_addresses _ _ _ _ Space Null Stack)) as Book.
    destruct (proj1 (output_space_exact _ _ _) Space) as (Abi & Dis & Live).
    exists initial,final,own. exact (conj Scope (conj (proj1 (all_nodes_exact _ _) Nodes)
      (conj Abi (conj Dis (conj Live (inspect_output_sound _ _ _ _ _ Book Fit Sorted Read)))))).
  - intros (initial & final & own & Scope & Nodes & Abi & Dis & Live & Tree).
    pose proof (proj2 (output_space_exact _ _ _) (conj Abi (conj Dis Live))) as Space.
    rewrite Scope,(proj2 (all_nodes_exact _ _) Nodes),Space.
    exact (inspect_output_complete _ _ _ _ _ (proj1 (output_addresses _ _ _ _ Space Null Stack))
      Fit Sorted Tree).
Qed.
