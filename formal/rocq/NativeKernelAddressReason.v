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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Inductive address_fault := BadPlacement | NoActiveBlock | SharedBase.
Definition address_problem h e :=
  match e with
  | ReserveAt b => if room_between b (inventory h) then None else Some BadPlacement
  | ReleaseAt addr =>
      match matching_base addr (active h) with
      | [] => Some NoActiveBlock
      | [_] => None
      | _ => Some SharedBase
      end
  end.

Theorem address_request : forall h b,
  address_step h (ReserveAt b) =
    if room_between b (inventory h)
    then Some (GrantBlock (serial h) b,Arena (S (serial h)) ((serial h,b)::active h))
    else None.
Proof.
  intros. unfold address_step. cbn [identify_event arena_step].
  rewrite Nat.eqb_refl. now destruct (room_between b (inventory h)).
Qed.

Theorem address_drop_success : forall h addr id b,
  arena_ok h -> only_grant addr (active h) = Some (id,b) ->
  exists t, address_step h (ReleaseAt addr) = Some (DropBlock id addr,t).
Proof.
  intros * OK Known. destruct (only_grant_live _ _ _ _ Known) as [Here Eq].
  destruct (take_member _ _ _ (proj1 (proj2 OK)) Here) as (rest & Take).
  exists (Arena (serial h) rest). apply address_step_iff. split;[reflexivity|]. split.
  - apply drop_block. exists b,rest. now split;[|split].
  - now exists b.
Qed.

Theorem address_problem_exact : forall h e, arena_ok h ->
  (address_problem h e = None <-> exists action t, address_step h e = Some (action,t)).
Proof.
  intros h [b|addr] OK.
  - rewrite address_request. cbn [address_problem]. destruct (room_between b (inventory h)).
    + split;[intros;do 2 eexists;reflexivity|reflexivity].
    + split;[discriminate|intros (? & ? & H);discriminate].
  - split.
    + cbn [address_problem].
      destruct (matching_base addr (active h)) as [|[id b] [|other tail]] eqn:One;try discriminate.
      intros _. exists (DropBlock id addr). apply (address_drop_success h addr id b OK).
      now apply only_grant_exact.
    + intros (action & t & Step). apply address_step_parts in Step as [Name _].
      cbn [identify_event] in Name. unfold only_grant in Name. cbn [address_problem].
      destruct (matching_base addr (active h)) as [|[id b] [|other tail]];congruence.
Qed.

Theorem address_failure_exact : forall h e, arena_ok h ->
  (address_step h e = None <-> exists why, address_problem h e = Some why).
Proof.
  intros * OK. pose proof (address_problem_exact h e OK) as Eq.
  destruct (address_problem h e) as [why|].
  - split;[intros;now exists why|].
    intros _. destruct (address_step h e) as [[a t]|] eqn:Hit;[|reflexivity].
    pose proof (proj2 Eq (ex_intro _ a (ex_intro _ t eq_refl))). discriminate.
  - destruct (proj1 Eq eq_refl) as (a & t & Hit). rewrite Hit.
    split;[discriminate|intros [? H];discriminate].
Qed.

Theorem placement_fault : forall h e,
  address_problem h e = Some BadPlacement <->
  exists b, e = ReserveAt b /\ room_between b (inventory h) = false.
Proof.
  intros h [b|addr];cbn [address_problem].
  - destruct (room_between b (inventory h)) eqn:Room.
    + split;[discriminate|intros (c & Eq & No);congruence].
    + split;[intros;now exists b|reflexivity].
  - split;[destruct (matching_base _ _) as [|g [|f tail]];discriminate|intros (? & Eq & _);discriminate].
Qed.

Theorem no_block_fault : forall h addr,
  address_problem h (ReleaseAt addr) = Some NoActiveBlock <->
  forall id b, In (id,b) (active h) -> base b <> addr.
Proof.
  intros. rewrite <- no_matching_base. cbn [address_problem].
  destruct (matching_base _ _) as [|g [|f tail]];split;intros;try discriminate;reflexivity.
Qed.

Theorem shared_base_fault : forall h addr,
  address_problem h (ReleaseAt addr) = Some SharedBase <->
  2 <= length (matching_base addr (active h)).
Proof.
  intros. cbn [address_problem]. destruct (matching_base _ _) as [|g [|f tail]];
    simpl;split;intros;try discriminate;try reflexivity;lia.
Qed.
