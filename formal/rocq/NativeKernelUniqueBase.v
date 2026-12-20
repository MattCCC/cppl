From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelAllocationRetirement NativeKernelAllocationReconcile NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationSnapshot.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


(* Include zero-length blocks. An ambiguous base is not resolved by
   choosing whichever active ticket happens to come first. *)
Definition at_base addr (g : nat * block) := Z.eqb (base (snd g)) addr.
Definition matching_base addr live := filter (at_base addr) live.
Definition only_grant addr live :=
  match matching_base addr live with
  | [g] => Some g
  | _ => None
  end.

Theorem matches_base : forall addr live id b,
  In (id,b) (matching_base addr live) <-> In (id,b) live /\ base b = addr.
Proof. unfold matching_base,at_base. intros. rewrite filter_In,Z.eqb_eq. reflexivity. Qed.

Theorem no_matching_base : forall addr live, matching_base addr live = [] <->
  forall id b, In (id,b) live -> base b <> addr.
Proof.
  intros. split.
  - intros Empty id b Live Eq.
    pose proof (proj2 (matches_base addr live id b) (conj Live Eq)) as Hit.
    now rewrite Empty in Hit.
  - intros Missing. destruct (matching_base addr live) as [|[id b] tail] eqn:Eq;[reflexivity|].
    assert (Hit : In (id,b) (matching_base addr live)) by (rewrite Eq;now left).
    apply matches_base in Hit as [Inside Same]. exfalso. exact (Missing _ _ Inside Same).
Qed.

Theorem only_grant_exact : forall addr live id b,
  only_grant addr live = Some (id,b) <-> matching_base addr live = [(id,b)].
Proof.
  intros. unfold only_grant. destruct (matching_base addr live) as [|g [|f tail]];
    split;intros Eq;try discriminate;injection Eq as ->;reflexivity.
Qed.

Theorem only_grant_live : forall addr live id b, only_grant addr live = Some (id,b) ->
  In (id,b) live /\ base b = addr.
Proof.
  intros * One. apply only_grant_exact in One. apply matches_base. rewrite One. now left.
Qed.

Theorem only_grant_unique : forall addr live id b, only_grant addr live = Some (id,b) ->
  forall key c, In (key,c) live -> base c = addr -> key = id /\ c = b.
Proof.
  intros * One key c Live Eq. apply only_grant_exact in One.
  pose proof (proj2 (matches_base addr live key c) (conj Live Eq)) as Member.
  rewrite One in Member. destruct Member as [Same|[]]. injection Same as -> ->. now split.
Qed.

Theorem ambiguous_base : forall addr live id b key c,
  In (id,b) live -> In (key,c) live -> base b = addr -> base c = addr ->
  (id,b) <> (key,c) -> only_grant addr live = None.
Proof.
  intros * X Y B C Distinct. destruct (only_grant addr live) as [[n v]|] eqn:Found;[|reflexivity].
  destruct (only_grant_unique _ _ _ _ Found _ _ X B) as [-> ->].
  destruct (only_grant_unique _ _ _ _ Found _ _ Y C) as [-> ->]. contradiction.
Qed.

Theorem lookup_order_independent : forall live other, Permutation live other ->
  forall addr, only_grant addr live = only_grant addr other.
Proof.
  intros * Perm addr. unfold only_grant,matching_base.
  assert (Move : Permutation (filter (at_base addr) live) (filter (at_base addr) other)).
  { induction Perm; simpl.
    - constructor.
    - destruct (at_base addr x);[now constructor|assumption].
    - destruct (at_base addr x),(at_base addr y);try apply Permutation_refl. apply perm_swap.
    - now apply (Permutation_trans IHPerm1). }
  pose proof (Permutation_length Move) as Size.
  destruct (filter _ live) as [|g [|x xs]],(filter _ other) as [|f [|y ys]];
    try reflexivity;try discriminate.
  pose proof (Permutation_in g Move (or_introl eq_refl)) as H. destruct H as [->|[]]. reflexivity.
Qed.
