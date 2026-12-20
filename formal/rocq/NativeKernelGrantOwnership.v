From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableRotate NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage.
From CppL Require Import NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

(* The protected suffix consists of grants made before this frame.
   The local part can be enumerated in any order, including tree order.
   The suffix itself must survive with the same identifiers and order. *)
Definition owns_prefix h (suffix own : grants) :=
  arena_ok h /\ exists allocated,
    active h = allocated ++ suffix /\ Permutation own allocated.

Lemma owns_empty : forall h, arena_ok h -> owns_prefix h (active h) [].
Proof. intros h Ok. split;[exact Ok|]. exists []. now split. Qed.

Lemma owns_inventory : forall h suffix own, owns_prefix h suffix own ->
  Permutation (own ++ suffix) (active h).
Proof.
  intros * [_ (prefix & -> & Same)]. now apply Permutation_app_tail.
Qed.

Lemma owns_blocks : forall h suffix own, owns_prefix h suffix own ->
  Permutation (map snd own ++ map snd suffix) (inventory h).
Proof.
  intros * Frame. rewrite <- map_app. exact (Permutation_map snd (owns_inventory _ _ _ Frame)).
Qed.

Theorem owns_reorder : forall h suffix own other, owns_prefix h suffix own ->
  Permutation other own -> owns_prefix h suffix other.
Proof.
  intros * [Ok (prefix & View & Same)] Perm. split;[exact Ok|].
  exists prefix. exact (conj View (Permutation_trans Perm Same)).
Qed.

Lemma owns_keys : forall h suffix own, owns_prefix h suffix own ->
  NoDup (map fst own ++ map fst suffix).
Proof.
  intros * Frame. rewrite <- map_app. eapply Permutation_NoDup.
  - exact (Permutation_map fst (Permutation_sym (owns_inventory _ _ _ Frame))).
  - exact (proj1 (proj2 (proj1 Frame))).
Qed.

Lemma owns_bound : forall h suffix own, owns_prefix h suffix own ->
  Forall (fun id => id < serial h) (map fst own ++ map fst suffix).
Proof.
  intros * Frame. rewrite <- map_app. apply Forall_forall. intros id Member.
  pose proof (Permutation_in id (Permutation_map fst (owns_inventory _ _ _ Frame)) Member) as Live.
  exact (proj1 (Forall_forall _ _) (proj1 (proj1 Frame)) id Live).
Qed.

Theorem owns_separation : forall h suffix own, owns_prefix h suffix own ->
  forall id, In id (map fst own) -> ~ In id (map fst suffix).
Proof.
  intros * Frame. exact (proj2 (proj2 (proj1 (nodup_app_iff _ _) (owns_keys _ _ _ Frame)))).
Qed.

Theorem owns_grant : forall h suffix own id b t, owns_prefix h suffix own ->
  arena_step h (GrantBlock id b) = Some t ->
  owns_prefix t suffix ((id,b)::own).
Proof.
  intros * Frame Step. split;[exact (step_preserves _ _ _ (proj1 Frame) Step)|].
  destruct Frame as [_ (prefix & View & Order)]. apply permit_block in Step as [_ [_ ->]].
  exists ((id,b)::prefix). split;[cbn;now rewrite View|now apply perm_skip].
Qed.

Lemma take_under : forall local id b rest, take_grant id local = Some (b,rest) ->
  forall suffix, take_grant id (local ++ suffix) = Some (b,rest ++ suffix).
Proof.
  induction local as [|[key x] xs IH];intros id b rest Taken suffix;[discriminate|].
  cbn [app take_grant] in Taken |- *. destruct (Nat.eqb id key).
  - injection Taken as -> <-. reflexivity.
  - destruct (take_grant id xs) as [[y ys]|] eqn:Next;[|discriminate].
    injection Taken as -> <-. rewrite (IH _ _ _ Next suffix). reflexivity.
Qed.

Theorem owns_drop : forall h suffix own id b tail, owns_prefix h suffix own ->
  Permutation own ((id,b)::tail) ->
  exists t, arena_step h (DropBlock id (base b)) = Some t /\
    owns_prefix t suffix tail /\ retired t id.
Proof.
  intros * Frame Remove.
  pose proof (owns_reorder _ _ _ _ Frame (Permutation_sym Remove)) as Sorted.
  destruct Sorted as [Ok (prefix & View & Perm)].
  assert (Member : In (id,b) prefix) by (apply (Permutation_in _ Perm);now left).
  pose proof (proj1 (proj2 Ok)) as Keys. rewrite View,map_app in Keys.
  assert (Unique : NoDup (map fst prefix)).
  { exact (proj1 (proj1 (nodup_app_iff _ _) Keys)). }
  destruct (take_member _ _ _ Unique Member) as [rest Taken].
  assert (Step : arena_step h (DropBlock id (base b)) = Some (Arena (serial h) (rest ++ suffix))).
  { apply drop_block. exists b,(rest ++ suffix). rewrite View.
    split;[now apply take_under|now split]. }
  eexists. split;[exact Step|]. split;[|exact (dropping_retires _ _ _ _ Ok Step)].
  split;[exact (step_preserves _ _ _ Ok Step)|]. exists rest. split;[reflexivity|].
  apply (Permutation_cons_inv (a:=(id,b))).
  exact (Permutation_trans Perm (take_perm _ _ _ _ Taken)).
Qed.
