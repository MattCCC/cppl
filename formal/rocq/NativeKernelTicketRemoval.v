From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelTicketShape NativeKernelIdleSlots.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem take_corresponding : forall id xs b rest,
  take_grant id xs = Some (b,rest) -> forall ys : grants, map fst xs = map fst ys ->
  exists c tail, take_grant id ys = Some (c,tail) /\ map fst rest = map fst tail.
Proof.
  intros id xs. induction xs as [|[key old] xs IH]; intros b rest Take ys Same;try discriminate.
  destruct ys as [|[other fresh] ys];[discriminate|].
  cbn [map fst] in Same. injection Same as <- Keys. cbn [take_grant] in Take |- *.
  destruct (Nat.eqb id key).
  - injection Take as <- <-. now exists fresh,ys.
  - destruct (take_grant id xs) as [[p more]|] eqn:Step;[|discriminate].
    injection Take as <- <-. destruct (IH _ _ eq_refl _ Keys) as (c & tail & Here & After).
    exists c,((key,fresh)::tail). rewrite Here. split;[reflexivity|]. simpl. now f_equal.
Qed.

Theorem take_local : forall id xs reserve b rest,
  ~ In id (map fst reserve) ->
  take_grant id (xs ++ reserve) = Some (b,rest) ->
  exists tail, take_grant id xs = Some (b,tail) /\ rest = tail ++ reserve.
Proof.
  intros * Safe Hit.
  destruct (take_grant id xs) as [[p tail]|] eqn:Local.
  - rewrite (take_under _ _ _ _ Local) in Hit.
    injection Hit as <- <-. now exists tail.
  - apply take_missing in Local.
    pose proof (take_origin _ _ _ _ Hit) as Inside.
    apply in_map with (f:=@fst nat block) in Inside.
    rewrite map_app,in_app_iff in Inside. simpl in Inside. tauto.
Qed.

Theorem protected_drop : forall n xs reserve id addr after,
  keeps (map fst reserve) (DropBlock id addr) ->
  arena_step (Arena n (xs ++ reserve)) (DropBlock id addr) = Some after ->
  exists b tail, take_grant id xs = Some (b,tail) /\ addr = base b /\
    after = Arena n (tail ++ reserve).
Proof.
  intros * Safe Step. apply drop_block in Step as (b & rest & Take & Eq & ->).
  destruct (take_local _ xs reserve _ _ Safe Take) as (tail & Here & ->).
  exists b,tail. now split;[|split].
Qed.

Theorem corresponding_drop : forall n xs reserve id addr after pool,
  keeps (map fst reserve) (DropBlock id addr) ->
  arena_step (Arena n (xs ++ reserve)) (DropBlock id addr) = Some after ->
  map fst xs = pool_keys pool ->
  exists tail c rest, after = Arena n (tail ++ reserve) /\
    take_grant id (occupied pool) = Some (c,rest) /\ map fst tail = map fst rest.
Proof.
  intros * Safe Step Same.
  destruct (protected_drop _ _ _ _ _ _ Safe Step) as (b & tail & Take & _ & Eq).
  destruct (take_corresponding _ _ _ _ Take _ Same) as (c & rest & Hit & Keys).
  now exists tail,c,rest.
Qed.

Theorem drop_from_slot : forall n pool reserve id c rest,
  take_grant id (occupied pool) = Some (c,rest) ->
  arena_step (Arena n (occupied pool ++ reserve)) (DropBlock id (base c)) =
    Some (Arena n (rest ++ reserve)).
Proof.
  intros * Take. apply drop_block. exists c,(rest ++ reserve).
  split;[exact (take_under _ _ _ _ Take reserve)|now split].
Qed.
