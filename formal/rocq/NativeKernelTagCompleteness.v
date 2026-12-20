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
From CppL Require Import NativeKernelReleaseOrigin.
From CppL Require Import NativeKernelTaggedTrace.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Lemma drop_past : forall h id addr t, arena_ok h ->
  arena_step h (DropBlock id addr) = Some t -> id < serial h.
Proof.
  intros * [Fresh _] Step. apply drop_block in Step as (b & rest & Take & _).
  unfold fresh_keys in Fresh. rewrite Forall_forall in Fresh.
  exact (Fresh id (in_map (@fst nat block) _ (id,b) (take_origin _ _ _ _ Take))).
Qed.

Theorem can_annotate : forall h a t, arena_ok h -> arena_step h a = Some t ->
  forall past, serial h = reserve_count past -> exists e, annotate_at past a = Some e.
Proof.
  intros * OK Step past Clock. destruct a as [id b|id addr].
  - apply permit_block in Step as [-> _]. exists (Obtain b).
    cbn [annotate_at]. now rewrite Clock,Nat.eqb_refl.
  - pose proof (drop_past _ _ _ _ OK Step) as Old. rewrite Clock in Old.
    destruct (proj2 (position_range _ _) Old) as (i & Pos).
    exists (ReturnFrom i addr). cbn [annotate_at]. now rewrite Pos.
Qed.

Theorem advance_count : forall h a t, arena_step h a = Some t ->
  forall past, serial h = reserve_count past ->
  serial t = reserve_count (past ++ [forget_number a]).
Proof.
  intros * Step past Clock. rewrite count_extend,<- Clock.
  destruct a.
  - apply permit_block in Step as [-> [_ ->]]. simpl. lia.
  - apply drop_block in Step as (b & rest & _ & _ & ->). simpl. lia.
Qed.

Theorem attach_checked : forall actions h last, arena_ok h -> replay_events h actions = Some last ->
  forall past, serial h = reserve_count past -> exists raw, attach_origins past actions = Some raw.
Proof.
  induction actions as [|a tail IH];intros h last OK Run past Clock;[now exists []|].
  cbn [replay_events] in Run. destruct (arena_step h a) as [mid|] eqn:Step;[|discriminate].
  destruct (can_annotate _ _ _ OK Step _ Clock) as (e & Name).
  destruct (IH _ _ (step_preserves _ _ _ OK Step) Run _ (advance_count _ _ _ Step _ Clock))
    as (more & End).
  exists (e::more). apply attach_cons. now exists e,more.
Qed.

Theorem reconstruct_origins : forall actions h last, arena_ok h -> replay_events h actions = Some last ->
  forall past, serial h = reserve_count past ->
  exists raw, translate_trace past raw = Some actions /\ strip_origins raw = erase_tickets actions.
Proof.
  intros * OK Run past Clock. destruct (attach_checked _ _ _ OK Run _ Clock) as (raw & Names).
  apply origins_inverse in Names. exists raw. split;[assumption|].
  symmetry. exact (erase_translated _ _ _ Names).
Qed.

Theorem audit_has_origins : forall actions last, audit_events actions = Some last ->
  exists! raw, translate_trace [] raw = Some actions.
Proof.
  intros * Run. destruct (reconstruct_origins actions initial_arena last initial_ok Run [] eq_refl)
    as (raw & Check & _).
  exists raw. split;[assumption|]. intros other Hit. exact (translated_injective _ _ _ _ Check Hit).
Qed.

Theorem addressed_tags : forall raw actions last, read_addresses raw = Some (actions,last) ->
  exists tagged, strip_origins tagged = raw /\ translate_trace [] tagged = Some actions.
Proof.
  intros * Hit. destruct (audit_has_origins _ _ (proj1 (address_audit _ _ _ Hit))) as (tagged & Run & _).
  exists tagged. rewrite <- (erase_translated _ _ _ Run).
  exact (conj (proj1 (number_checked _ _ _ _ Hit)) Run).
Qed.

Theorem positive_tags : forall tagged actions last, translate_trace [] tagged = Some actions ->
  audit_events actions = Some last -> Forall positive_event (strip_origins tagged) ->
  read_addresses (strip_origins tagged) = Some (actions,last).
Proof.
  intros * Run Check Pos. apply (proj2 (positive_log_iff _ Pos _ _)).
  exact (conj (erase_translated _ _ _ Run) Check).
Qed.
