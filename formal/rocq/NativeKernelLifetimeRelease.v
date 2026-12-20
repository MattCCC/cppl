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
From CppL Require Import NativeKernelLifetimeSource.
From CppL Require Import NativeKernelOriginProtection NativeKernelLifetimeImage.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Theorem translate_drop : forall raw past events, translate_trace past raw = Some events ->
  forall id addr, In (DropBlock id addr) events ->
    exists i b, In (ReturnFrom i addr) raw /\
      grant_origin (past ++ strip_origins raw) i = Some (id,b).
Proof.
  induction raw as [|e tail IH];intros past events Run id addr Inside.
  - injection Run as <-. contradiction.
  - apply translate_cons in Run as (a & rest & -> & Step & End).
    destruct Inside as [Eq|Later].
    + subst a. destruct e as [b|i value];[discriminate|].
      apply number_return in Step as [Pos ->]. apply position_origin in Pos as (b & Hit).
      exists i,b. split;[now left|]. now apply origin_stable.
    + destruct (IH _ _ End _ _ Later) as (i & b & Member & Hit).
      exists i,b. split;[now right|]. rewrite <- app_assoc in Hit. exact Hit.
Qed.

Theorem translate_return : forall raw past events, translate_trace past raw = Some events ->
  forall i addr, In (ReturnFrom i addr) raw ->
    exists id b, In (DropBlock id addr) events /\
      grant_origin (past ++ strip_origins raw) i = Some (id,b).
Proof.
  induction raw as [|e tail IH];intros past events Run i addr Inside;[contradiction|].
  apply translate_cons in Run as (a & rest & -> & Step & End).
  destruct Inside as [->|Later].
  - destruct (numbered_origin _ _ _ _ Step) as (id & b & -> & Hit & _).
    exists id,b. split;[now left|]. now apply origin_stable.
  - destruct (IH _ _ End _ _ Later) as (id & b & Member & Hit).
    exists id,b. split;[now right|]. rewrite <- app_assoc in Hit. exact Hit.
Qed.

Theorem return_iff : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  forall i id b, grant_origin (strip_origins raw) i = Some (id,b) ->
  forall addr, In (ReturnFrom i addr) raw <-> In (DropBlock id addr) actions.
Proof.
  intros * Run i id b Orig addr. apply lifetimes_exact in Run as [Tags _]. split.
  - intros Inside. destruct (translate_return _ _ _ Tags _ _ Inside) as (key & c & Member & Hit).
    cbn [app] in Hit. rewrite Orig in Hit. injection Hit as <- <-. assumption.
  - intros Inside. destruct (translate_drop _ _ _ Tags _ _ Inside) as (j & c & Member & Hit).
    now rewrite (proj1 (origin_unique _ _ _ _ _ _ Orig Hit)).
Qed.

Definition unreturned raw i := forall addr, ~ In (ReturnFrom i addr) raw.

Theorem unreturned_kept : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  forall i id b, grant_origin (strip_origins raw) i = Some (id,b) ->
  (unreturned raw i <-> Forall (keeps [id]) actions).
Proof.
  intros * Run i id b Orig. unfold unreturned. rewrite Forall_forall. split.
  - intros No [key c|key addr] Member;[exact I|].
    cbn [keeps]. intros [Eq|[]]. subst key. apply (No addr).
    now apply (proj2 (return_iff _ _ _ Run _ _ _ Orig _)).
  - intros Safe addr Inside.
    pose proof (proj1 (return_iff _ _ _ Run _ _ _ Orig addr) Inside) as Hit.
    exact (Safe _ Hit (or_introl eq_refl)).
Qed.

Theorem grant_kept : forall events h last id b, arena_ok h -> replay_events h events = Some last ->
  In (GrantBlock id b) events -> Forall (keeps [id]) events -> In (id,b) (active last).
Proof.
  intros * OK Replay Inside Keep. apply in_split in Inside as (p & q & ->).
  rewrite Forall_app in Keep. destruct Keep as [_ Rest]. apply Forall_cons_iff in Rest as [_ Safe].
  apply replay_split in Replay as (mid & First & Next). cbn [replay_events] in Next.
  destruct (arena_step mid (GrantBlock id b)) as [t|] eqn:Step;[|discriminate].
  pose proof (step_preserves _ _ _ (replay_preserves _ _ _ OK First) Step) as Valid.
  assert (Member : incl [(id,b)] (active t)).
  { apply permit_block in Step as [_ [_ ->]]. intros x [<-|[]]. now left. }
  exact (kept_live _ _ _ _ Valid Next Member Safe (id,b) (or_introl eq_refl)).
Qed.

Theorem unreturned_live : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  forall i id b, grant_origin (strip_origins raw) i = Some (id,b) ->
  (unreturned raw i <-> In (id,b) (active last)).
Proof.
  intros * Run i id b Orig. rewrite (unreturned_kept _ _ _ Run _ _ _ Orig).
  pose proof (proj2 (lifetime_projection _ _ _ Run)) as Replay.
  split.
  - intros Safe. apply (grant_kept _ _ _ _ _ initial_ok Replay);[|assumption].
    eapply nth_error_In. exact (proj1 (trace_position _ _ _ Run _ _ _) Orig).
  - intros Live. apply (still_live_not_dropped actions initial_arena last [(id,b)] initial_ok Replay).
    intros x [<-|[]]. assumption.
Qed.

Theorem unreturned_exact : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  forall id b, In (id,b) (active last) <->
  exists i, grant_origin (strip_origins raw) i = Some (id,b) /\ unreturned raw i.
Proof.
  intros * Run id b. split.
  - intros Live.
    destruct (audited_live_source _ _ (proj2 (lifetime_projection _ _ _ Run)) _ _ Live)
      as (i & _ & Pos).
    pose proof (proj2 (trace_position _ _ _ Run _ _ _) Pos) as Hit.
    exists i. split;[assumption|]. now apply (proj2 (unreturned_live _ _ _ Run _ _ _ Hit)).
  - intros (i & Hit & Open). exact (proj1 (unreturned_live _ _ _ Run _ _ _ Hit) Open).
Qed.
