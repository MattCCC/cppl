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
From CppL Require Import NativeKernelOwnerOrigins NativeKernelLiveOrigin.
From CppL Require Import NativeKernelImageContinuation NativeKernelImagePositions NativeKernelReleaseOrigin NativeKernelTaggedTrace NativeKernelTagCompleteness NativeKernelLifetimeAudit NativeKernelAuditPositions.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem lifetime_count : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  serial last = reserve_count (strip_origins raw).
Proof. intros * Hit. exact (lifetimes_clock initial_arena [] raw actions last eq_refl Hit). Qed.

Theorem lifetime_projection : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  erase_tickets actions = strip_origins raw /\ audit_events actions = Some last.
Proof.
  intros * Run. apply lifetimes_exact in Run as [Tags Replay].
  exact (conj (erase_translated _ _ _ Tags) Replay).
Qed.

Theorem lifetime_unique : forall actions last, audit_events actions = Some last ->
  exists! raw, audit_lifetimes raw = Some (actions,last).
Proof.
  intros * Run. destruct (audit_has_origins _ _ Run) as (raw & Names & Unique).
  exists raw. split;[apply lifetimes_exact;now split|]. intros other Hit.
  apply lifetimes_exact in Hit as [Found _]. now apply Unique.
Qed.

Theorem lifetime_cut : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  forall p q, raw = p ++ q -> exists xs ys mid, actions = xs ++ ys /\
    audit_lifetimes p = Some (xs,mid) /\
    replay_lifetimes mid (strip_origins p) q = Some (ys,last).
Proof.
  intros * Run p q ->. apply lifetimes_concat in Run. exact Run.
Qed.

Theorem lifetime_head : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  forall k, exists mid, audit_lifetimes (firstn k raw) = Some (firstn k actions,mid).
Proof.
  intros * Run k.
  destruct (lifetime_cut _ _ _ Run _ _ (eq_sym (firstn_skipn k raw))) as
    (xs & ys & mid & -> & Left & Right).
  pose proof (translated_size _ _ _ (proj1 (proj1 (lifetimes_exact _ _ _ _ _) Left))) as Size.
  rewrite length_firstn in Size. exists mid.
  destruct (le_dec k (length raw)) as [Le|Gt].
  - assert (Eq : firstn k (xs ++ ys) = xs).
    { rewrite Nat.min_l in Size by assumption. rewrite <- Size,firstn_app,firstn_all,Nat.sub_diag,app_nil_r.
      reflexivity. }
    now rewrite Eq.
  - rewrite firstn_all2 by lia.
    pose proof (translated_size _ _ _ (proj1 (proj1 (lifetimes_exact _ _ _ _ _) Run))) as Full.
    rewrite firstn_all2 by lia. rewrite firstn_all2,Run in Left by lia.
    injection Left as _ <-. exact Run.
Qed.

Theorem trace_position : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  forall i id b, grant_origin (strip_origins raw) i = Some (id,b) <->
    nth_error actions i = Some (GrantBlock id b).
Proof.
  intros * Run i id b. destruct (lifetime_projection _ _ _ Run) as [Eq Replay].
  rewrite <- Eq. split;[apply (audited_origin _ _ Replay)|apply (audited_position _ _ Replay)].
Qed.

Theorem return_origin : forall past actions h i addr tail full last,
  audit_lifetimes past = Some (actions,h) ->
  audit_lifetimes (past ++ ReturnFrom i addr :: tail) = Some (full,last) ->
  exists id b t, grant_origin (strip_origins past) i = Some (id,b) /\
    nth_error actions i = Some (GrantBlock id b) /\
    In (id,b) (active h) /\ base b = addr /\
    arena_step h (DropBlock id addr) = Some t /\ retired last id.
Proof.
  intros * Before After.
  apply (lifetime_extension _ _ _ Before) in After as (updates & _ & Run).
  apply lifetimes_cons in Run as (a & mid & rest & _ & Name & Step & End).
  destruct (numbered_origin _ _ _ _ Name) as (id & b & -> & Orig & _).
  pose proof (proj1 (trace_position _ _ _ Before _ _ _) Orig) as Pos.
  pose proof (proj2 (lifetime_projection _ _ _ Before)) as Log.
  pose proof (dropping_retires _ _ _ _ (replay_preserves _ _ _ initial_ok Log) Step) as Dead.
  pose proof (retired_forever _ _ _ _ Dead (proj2 (proj1 (lifetimes_exact _ _ _ _ _) End))) as Gone.
  exists id,b,mid. split;[assumption|]. split;[assumption|].
  pose proof (proj1 (drop_block _ _ _ _) Step) as (c & leftover & Take & Eq & _).
  pose proof (take_origin _ _ _ _ Take) as Member.
  rewrite <- (proj1 (lifetime_projection _ _ _ Before)) in Orig.
  pose proof (audited_origin_value _ _ Log _ _ _ Orig _ Member) as Same.
  subst c. auto.
Qed.
