(* Locate the node selected by a map iterator in the original block
   sequence. Only rows before the selected one contribute the sizes
   of their keys and mapped objects. *)
From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxRepresentation
  NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableCopy
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule NativeKernelSubtractCopy
  NativeKernelNodeSearch NativeKernelNodePacking NativeKernelPhysicalNodes
  NativeKernelAutomaticSubtract NativeKernelImageStorage NativeKernelExpressionImage
  NativeKernelImageNodes NativeKernelImagePacking NativeKernelImageSubtract
  NativeKernelArgumentImage NativeKernelArgumentSlices NativeKernelImageSlices
  NativeKernelOwnerStorage NativeKernelOrderedTableStorage NativeKernelRowStorage NativeKernelInteriorLayout.
Import ListNotations.
Local Open Scope list_scope.

Fixpoint row_index i (entries : list (value * value)) :=
  match i,entries with
  | S j,x::xs => S (length (row_children x) + row_index j xs)
  | _,_ => 0
  end.

Lemma row_prefix_index : forall under k t i entries,
  length (needs_at (rows_prefix under k t i entries)) = S (row_index i entries).
Proof.
  intros under k t i. induction i as [|i IH]; intros [|[a b] tail]; try reflexivity.
  cbn [rows_prefix row_index row_children fst snd reserve needs_at combine_layout layout_of length].
  try unfold row_children. cbn [fst snd].
  rewrite !length_app, IH. lia.
Qed.

Lemma row_lookup_shift : forall (blocks : list block) n i,
  nth_error (skipn n blocks) i = nth_error blocks (n+i).
Proof.
  intros blocks n. revert blocks. induction n as [|n IH]; intros [|b rest] i; try reflexivity.
  - destruct i; reflexivity.
  - exact (IH rest i).
Qed.

Lemma row_index_exact : forall entries bs i pair, nth_error entries i = Some pair ->
  nth_error (row_nodes entries bs) i = nth_error bs (row_index i entries).
Proof.
  induction entries as [|x xs IH]; intros [|b bs] [|i] pair Hit; try discriminate; try reflexivity.
  cbn [row_nodes nth_error row_index]. rewrite (IH _ _ _ Hit). apply row_lookup_shift.
Qed.

Lemma row_index_present : forall E o k t entries bs i pair,
  Forall2 (houses E) (stored (VMap o k t entries)) bs -> nth_error entries i = Some pair ->
  exists node, nth_error bs (row_index i entries) = Some node /\ houses E (Row k t) node.
Proof.
  intros * Housing Hit. rewrite <- (row_index_exact _ _ _ _ Hit).
  pose proof (proj1 (row_partition _ _ _ _ _ _ Housing)) as Nodes.
  assert (Range : i < length entries).
  { apply nth_error_Some. congruence. }
  remember (length entries) as n. remember (row_nodes entries bs) as ns.
  clear - Nodes Range. revert i ns Nodes Range.
  induction n as [|n IH]; intros i ns Nodes Range; [lia|].
  inversion Nodes as [|d b ds rest House Tail]; subst.
  destruct i; [exists b; now split|]. apply (IH i rest Tail). lia.
Qed.
