From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelAllocationRetirement NativeKernelAllocationReconcile NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationSnapshot.
From CppL Require Import NativeKernelUniqueBase.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Inductive address_event :=
| ReserveAt (b : block)
| ReleaseAt (address : Z).

Definition forget_number event :=
  match event with
  | GrantBlock _ b => ReserveAt b
  | DropBlock _ addr => ReleaseAt addr
  end.

Definition identify_event h event :=
  match event with
  | ReserveAt b => Some (GrantBlock (serial h) b)
  | ReleaseAt addr =>
      match only_grant addr (active h) with
      | Some (id,_) => Some (DropBlock id addr)
      | None => None
      end
  end.

Definition address_step h event :=
  match identify_event h event with
  | None => None
  | Some action =>
      match arena_step h action with
      | None => None
      | Some t => Some (action,t)
      end
  end.

Definition identified h action :=
  match action with
  | GrantBlock _ _ => True
  | DropBlock id addr => exists b, only_grant addr (active h) = Some (id,b)
  end.

Theorem address_step_parts : forall h event action t,
  address_step h event = Some (action,t) <->
  identify_event h event = Some action /\ arena_step h action = Some t.
Proof.
  unfold address_step. intros. split.
  - destruct (identify_event h event) as [a|];[|discriminate].
    destruct (arena_step h a) as [mid|] eqn:Step;[|discriminate].
    intros Eq. injection Eq as <- <-. now split.
  - intros [-> Step]. now rewrite Step.
Qed.

Theorem identified_event : forall h event action, identify_event h event = Some action ->
  forget_number action = event /\ identified h action.
Proof.
  intros h [b|addr] action Eq;cbn [identify_event] in Eq.
  - injection Eq as <-. now split.
  - destruct (only_grant addr (active h)) as [[id c]|] eqn:One;[|discriminate].
    injection Eq as <-. split;[reflexivity|]. now exists c.
Qed.

Theorem restore_identifier : forall h action t, arena_step h action = Some t ->
  identified h action -> identify_event h (forget_number action) = Some action.
Proof.
  intros h [id b|id addr] t Step Known.
  - apply permit_block in Step as [-> _]. reflexivity.
  - destruct Known as (v & Unique). cbn [forget_number identify_event]. now rewrite Unique.
Qed.

Theorem address_step_iff : forall h event action t,
  address_step h event = Some (action,t) <->
  forget_number action = event /\ arena_step h action = Some t /\ identified h action.
Proof.
  intros. rewrite address_step_parts. split.
  - intros [Id Step]. destruct (identified_event _ _ _ Id). auto.
  - intros [<- [Step Known]]. exact (conj (restore_identifier _ _ _ Step Known) Step).
Qed.

Theorem address_step_ok : forall h event action t, arena_ok h ->
  address_step h event = Some (action,t) -> arena_ok t.
Proof.
  intros * OK Step. exact (step_preserves _ _ _ OK (proj2 (proj1 (address_step_parts _ _ _ _) Step))).
Qed.

Theorem address_ambiguous : forall h addr id b key c,
  In (id,b) (active h) -> In (key,c) (active h) ->
  base b = addr -> base c = addr -> (id,b) <> (key,c) ->
  address_step h (ReleaseAt addr) = None.
Proof.
  intros * X Y B C Ne. unfold address_step. cbn [identify_event].
  now rewrite (ambiguous_base _ _ _ _ _ _ X Y B C Ne).
Qed.

Theorem address_absent : forall h addr,
  (forall id b, In (id,b) (active h) -> base b <> addr) ->
  address_step h (ReleaseAt addr) = None.
Proof.
  intros * No. unfold address_step. cbn [identify_event]. unfold only_grant.
  now rewrite (proj2 (no_matching_base _ _) No).
Qed.

Theorem release_current : forall h addr action t,
  address_step h (ReleaseAt addr) = Some (action,t) ->
  exists id b, action = DropBlock id addr /\ base b = addr /\ In (id,b) (active h) /\
    forall key c, In (key,c) (active h) -> base c = addr -> key = id /\ c = b.
Proof.
  intros * Step. apply address_step_parts in Step as [Known _].
  cbn [identify_event] in Known.
  destruct (only_grant addr (active h)) as [[id b]|] eqn:One;[|discriminate].
  injection Known as <-. destruct (only_grant_live _ _ _ _ One) as [Here Eq].
  exists id,b. split;[reflexivity|]. split;[assumption|]. split;[assumption|].
  exact (only_grant_unique _ _ _ _ One).
Qed.
