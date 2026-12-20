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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Definition positive_event e := match e with
  | ReserveAt b => (0 < extent b)%Z
  | ReleaseAt _ => True
  end.

Theorem positive_erasure : forall events,
  Forall positive_event (erase_tickets events) <-> Forall nonempty_grant events.
Proof.
  induction events as [|e events IH];[split;constructor|].
  change (Forall positive_event (forget_number e :: erase_tickets events) <-> Forall nonempty_grant (e::events)).
  rewrite !Forall_cons_iff,IH. now destruct e.
Qed.

Theorem numbered_step : forall h a t, different_bases (active h) ->
  arena_step h a = Some t -> identified h a.
Proof.
  intros h [id b|id addr] t Unique Step;[exact I|].
  apply drop_block in Step as (v & rest & Take & <- & _).
  exists v. exact (known_grant _ Unique _ _ (take_origin _ _ _ _ Take)).
Qed.

Theorem recoverable_step : forall h a t, arena_ok h -> positive_sizes h ->
  arena_step h a = Some t -> address_step h (forget_number a) = Some (a,t).
Proof.
  intros * OK Pos Step. apply address_step_iff. split;[reflexivity|].
  exact (conj Step (numbered_step _ _ _ (positive_distinct _ OK Pos) Step)).
Qed.

Theorem positive_resolvable : forall events h last, arena_ok h -> positive_sizes h ->
  Forall nonempty_grant events -> replay_events h events = Some last ->
  resolvable h events last.
Proof.
  induction events as [|e events IH];intros h last OK Pos All Run.
  - injection Run as <-. constructor.
  - apply Forall_cons_iff in All as [First Rest]. cbn [replay_events] in Run.
    destruct (arena_step h e) as [mid|] eqn:Step;[|discriminate].
    econstructor.
    + exact (numbered_step _ _ _ (positive_distinct _ OK Pos) Step).
    + exact Step.
    + exact (IH _ _ (step_preserves _ _ _ OK Step) (positive_step _ _ _ Pos First Step) Rest Run).
Qed.

Theorem recover_positive : forall events h last, arena_ok h -> positive_sizes h ->
  Forall nonempty_grant events -> replay_events h events = Some last ->
  number_log h (erase_tickets events) = Some (events,last).
Proof. intros. apply number_roundtrip. now apply positive_resolvable. Qed.

Theorem recover_audit : forall events last, Forall nonempty_grant events ->
  audit_events events = Some last ->
  read_addresses (erase_tickets events) = Some (events,last).
Proof. intros * All Run. exact (recover_positive _ _ _ initial_ok positive_initial All Run). Qed.

Theorem positive_log_iff : forall raw, Forall positive_event raw ->
  forall events last, read_addresses raw = Some (events,last) <->
    erase_tickets events = raw /\ audit_events events = Some last.
Proof.
  intros * Pos events last. split.
  - intros Hit. exact (conj (proj1 (number_checked _ _ _ _ Hit)) (proj1 (address_audit _ _ _ Hit))).
  - intros [Eq Run]. subst raw. apply recover_audit;[now apply positive_erasure|assumption].
Qed.

Theorem positive_log_rejection : forall raw, Forall positive_event raw ->
  (read_addresses raw = None <->
   forall events, erase_tickets events = raw -> audit_events events = None).
Proof.
  intros * Pos. split.
  - intros No events Eq. destruct (audit_events events) eqn:Run;[|reflexivity].
    rewrite (proj2 (positive_log_iff _ Pos _ _) (conj Eq Run)) in No. discriminate.
  - intros No. destruct (read_addresses raw) as [[actions last]|] eqn:Hit;[|reflexivity].
    apply (positive_log_iff _ Pos) in Hit as [Shape Run]. rewrite (No _ Shape) in Run. discriminate.
Qed.

Theorem positive_log_unique : forall a t b u,
  Forall nonempty_grant a -> erase_tickets a = erase_tickets b ->
  audit_events a = Some t -> audit_events b = Some u ->
  a = b /\ t = u.
Proof.
  intros * All Eq A B. pose proof (proj2 (positive_erasure a) All) as Positive.
  pose proof (recover_audit _ _ All A) as Hit. rewrite Eq in Positive,Hit.
  rewrite (proj2 (positive_log_iff _ Positive _ _) (conj eq_refl B)) in Hit.
  injection Hit as -> ->. now split.
Qed.
