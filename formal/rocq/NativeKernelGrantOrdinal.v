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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Fixpoint reserve_count raw :=
  match raw with
  | [] => 0
  | ReserveAt _ :: tail => S (reserve_count tail)
  | ReleaseAt _ :: tail => reserve_count tail
  end.

Definition ordinal raw i := reserve_count (firstn i raw).

(* An owner points to a successful reserve event in the complete
   history. A release position or an out-of-range index is invalid. *)
Definition grant_origin raw i :=
  match nth_error raw i with
  | Some (ReserveAt b) => Some (ordinal raw i,b)
  | _ => None
  end.

Theorem count_projection : forall events, reserve_count (erase_tickets events) = grant_count events.
Proof.
  unfold erase_tickets. induction events as [|[id b|id addr] events IH];simpl;congruence.
Qed.

Theorem number_clock : forall raw h actions last, number_log h raw = Some (actions,last) ->
  serial last = serial h + reserve_count raw.
Proof.
  intros * Run. apply number_iff in Run as [<- Check].
  rewrite count_projection. exact (serial_exact _ _ _ (resolvable_replay _ _ _ Check)).
Qed.

Theorem address_count : forall raw actions last, read_addresses raw = Some (actions,last) ->
  serial last = reserve_count raw.
Proof. intros * Hit. exact (number_clock _ _ _ _ Hit). Qed.

Theorem count_extend : forall raw more, reserve_count (raw ++ more) = reserve_count raw + reserve_count more.
Proof. induction raw as [|[b|addr] raw IH];intros;simpl;auto. Qed.

Theorem ordinal_cut : forall raw more, ordinal (raw ++ more) (length raw) = reserve_count raw.
Proof.
  intros. unfold ordinal. now rewrite firstn_app,firstn_all,Nat.sub_diag,app_nil_r.
Qed.

Theorem origin_cut : forall raw more b,
  grant_origin (raw ++ ReserveAt b :: more) (length raw) = Some (reserve_count raw,b).
Proof.
  intros. unfold grant_origin. rewrite nth_error_app2,ordinal_cut by lia.
  now rewrite Nat.sub_diag.
Qed.

Theorem origin_parts : forall raw i id b, grant_origin raw i = Some (id,b) <->
  exists before after, raw = before ++ ReserveAt b :: after /\
    i = length before /\ id = reserve_count before.
Proof.
  intros. split.
  - unfold grant_origin. destruct (nth_error raw i) as [[c|addr]|] eqn:Pos;try discriminate.
    intros Hit. injection Hit as <- <-.
    destruct (nth_error_split _ _ Pos) as (p & q & Split & Size).
    exists p,q. split;[assumption|]. split;[lia|].
    rewrite Split. replace i with (length p) by lia. apply ordinal_cut.
  - intros (p & q & -> & -> & ->). apply origin_cut.
Qed.

Theorem origin_range : forall raw i id b, grant_origin raw i = Some (id,b) ->
  i < length raw /\ id < reserve_count raw.
Proof.
  intros * Hit. apply origin_parts in Hit as (p & q & -> & -> & ->).
  rewrite length_app,count_extend. simpl. lia.
Qed.

Theorem origin_stable : forall raw i id b, grant_origin raw i = Some (id,b) ->
  forall more, grant_origin (raw ++ more) i = Some (id,b).
Proof.
  intros * Hit more. apply origin_parts in Hit as (p & q & -> & -> & ->).
  rewrite <- app_assoc. apply origin_cut.
Qed.

Theorem origin_fresh : forall raw more i id b, grant_origin (raw ++ more) i = Some (id,b) ->
  length raw <= i -> reserve_count raw <= id.
Proof.
  intros * Hit Le. unfold grant_origin in Hit.
  destruct (nth_error _ _) as [[c|addr]|];try discriminate. injection Hit as <- <-.
  unfold ordinal. rewrite firstn_app,firstn_all2,count_extend by assumption. lia.
Qed.
