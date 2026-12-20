From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelAllocationRetirement NativeKernelAllocationReconcile NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationSnapshot.
From CppL Require Import NativeKernelUniqueBase.
From CppL Require Import NativeKernelAddressEvent.
From CppL Require Import NativeKernelAddressLog NativeKernelDistinctBase.
From CppL Require Import NativeKernelNumberRecovery NativeKernelNumberStream.
From CppL Require Import NativeKernelGrantOrdinal.
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse.
From CppL Require Import NativeKernelOriginList.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


(* A release carries the zero-based position of the reserve event
   from which its handle originates. It also supplies the observed
   address. Both must match the live allocation during replay. *)
Inductive lifetime_event :=
| Obtain (b : block)
| ReturnFrom (position : nat) (address : Z).

Definition untag e :=
  match e with Obtain b => ReserveAt b | ReturnFrom _ a => ReleaseAt a end.

Definition strip_origins := map untag.

Definition number_at past e :=
  match e with
  | Obtain b => Some (GrantBlock (reserve_count past) b)
  | ReturnFrom i addr => option_map (fun id => DropBlock id addr) (origin_number past i)
  end.

Definition annotate_at past action :=
  match action with
  | GrantBlock id b =>
      if Nat.eqb id (reserve_count past) then Some (Obtain b) else None
  | DropBlock id addr =>
      option_map (fun i => ReturnFrom i addr) (reserve_position past id)
  end.

Lemma number_obtain : forall past b id c, number_at past (Obtain b) = Some (GrantBlock id c) <->
  id = reserve_count past /\ b = c.
Proof.
  intros. split;[intros Eq;injection Eq as <- ->;now split|intros [-> ->];reflexivity].
Qed.

Lemma number_return : forall past i a id addr,
  number_at past (ReturnFrom i a) = Some (DropBlock id addr) <->
  reserve_position past id = Some i /\ a = addr.
Proof.
  intros. rewrite <- origin_number_iff. cbn [number_at].
  destruct (origin_number past i) as [key|].
  - split;[intros Eq;injection Eq as -> ->;now split|].
    intros [Eq ->]. injection Eq as ->. reflexivity.
  - split;[discriminate|intros [Eq _];discriminate].
Qed.

Theorem number_annotate : forall past e action,
  number_at past e = Some action <-> annotate_at past action = Some e.
Proof.
  intros past [b|i a] [id c|id addr].
  - rewrite number_obtain. cbn [annotate_at].
    destruct (Nat.eqb_spec id (reserve_count past)) as [Eq|Ne].
    + split;[intros [_ ->];reflexivity|intros Same;injection Same as ->;now split].
    + split;[intros [Same _];contradiction|discriminate].
  - cbn [annotate_at]. destruct (reserve_position past id);split;discriminate.
  - cbn [number_at annotate_at]. destruct (origin_number past i), (Nat.eqb id (reserve_count past));
      split;discriminate.
  - rewrite number_return. cbn [annotate_at].
    destruct (reserve_position past id) as [j|].
    + split;[intros [Same ->];injection Same as ->;reflexivity|].
      intros Eq. injection Eq as -> ->. now split.
    + split;[intros [Bad _];discriminate|discriminate].
Qed.

Theorem counted_observation : forall past e action, number_at past e = Some action ->
  forget_number action = untag e.
Proof.
  intros past [b|i a] action Hit.
  - injection Hit as <-. reflexivity.
  - cbn [number_at] in Hit. destruct (origin_number past i);[|discriminate].
    injection Hit as <-. reflexivity.
Qed.

Theorem numbered_origin : forall past i addr action,
  number_at past (ReturnFrom i addr) = Some action ->
  exists id b, action = DropBlock id addr /\ grant_origin past i = Some (id,b) /\
    i < length past /\ id < reserve_count past.
Proof.
  intros * Step. cbn [number_at] in Step.
  destruct (origin_number past i) as [id|] eqn:Key;[|discriminate].
  injection Step as <-. apply origin_number_iff in Key. apply position_origin in Key as (b & Hit).
  exists id,b. exact (conj eq_refl (conj Hit (origin_range _ _ _ _ Hit))).
Qed.

Theorem release_stable : forall past i addr action,
  number_at past (ReturnFrom i addr) = Some action ->
  forall more, number_at (past ++ more) (ReturnFrom i addr) = Some action.
Proof.
  intros * Hit more.
  destruct (numbered_origin _ _ _ _ Hit) as (id & b & -> & Pos & _).
  apply number_return. split;[apply position_origin;exists b;now apply origin_stable|reflexivity].
Qed.

Theorem no_forward_release : forall past i addr, length past <= i ->
  number_at past (ReturnFrom i addr) = None.
Proof.
  intros * Late. destruct (number_at past (ReturnFrom i addr)) eqn:Step;[|reflexivity].
  destruct (numbered_origin _ _ _ _ Step) as (id & b & _ & _ & Range & _). lia.
Qed.

Theorem release_needs_grant : forall past i addr old,
  nth_error past i = Some (ReleaseAt old) -> number_at past (ReturnFrom i addr) = None.
Proof. unfold number_at,origin_number,grant_origin. intros * Eq. now rewrite Eq. Qed.
