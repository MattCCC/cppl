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


Definition replay_lifetimes h past raw :=
  match translate_trace past raw with
  | None => None
  | Some actions => option_map (pair actions) (replay_events h actions)
  end.

Definition audit_lifetimes := replay_lifetimes initial_arena [].

Theorem lifetimes_exact : forall h past raw actions last,
  replay_lifetimes h past raw = Some (actions,last) <->
  translate_trace past raw = Some actions /\ replay_events h actions = Some last.
Proof.
  unfold replay_lifetimes. intros. split.
  - destruct (translate_trace past raw) as [xs|];[|discriminate].
    destruct (replay_events h xs) as [t|] eqn:Step;[|discriminate].
    intros Eq. injection Eq as <- <-. now split.
  - intros [-> Run]. now rewrite Run.
Qed.

Theorem lifetime_audit : forall raw actions last,
  audit_lifetimes raw = Some (actions,last) <->
  attach_origins [] actions = Some raw /\ audit_events actions = Some last.
Proof. unfold audit_lifetimes,audit_events. intros. now rewrite lifetimes_exact,origins_inverse. Qed.

Theorem lifetimes_preserve : forall h past raw actions last, arena_ok h ->
  replay_lifetimes h past raw = Some (actions,last) -> arena_ok last.
Proof.
  intros * OK Run. apply lifetimes_exact in Run as [_ Replay].
  exact (replay_preserves _ _ _ OK Replay).
Qed.

Theorem lifetimes_clock : forall h past raw actions last, serial h = reserve_count past ->
  replay_lifetimes h past raw = Some (actions,last) ->
  serial last = reserve_count (past ++ strip_origins raw).
Proof.
  intros * Clock Run. apply lifetimes_exact in Run as [Tags Replay].
  rewrite (serial_exact _ _ _ Replay),Clock,count_extend,<- (erase_translated _ _ _ Tags).
  now rewrite count_projection.
Qed.

Theorem lifetimes_cons : forall h past e raw actions last,
  replay_lifetimes h past (e::raw) = Some (actions,last) <->
  exists a mid rest, actions = a :: rest /\ number_at past e = Some a /\
    arena_step h a = Some mid /\ replay_lifetimes mid (past ++ [untag e]) raw = Some (rest,last).
Proof.
  intros. rewrite lifetimes_exact,translate_cons. split.
  - intros [(a & rest & -> & Name & Tail) Run]. cbn [replay_events] in Run.
    destruct (arena_step h a) as [mid|] eqn:Step;[|discriminate].
    exists a,mid,rest. split;[reflexivity|]. split;[assumption|]. split;[assumption|].
    now apply lifetimes_exact.
  - intros (a & mid & rest & -> & Name & Step & End).
    apply lifetimes_exact in End as [Tail Run]. split;[now exists a,rest|].
    cbn [replay_events]. now rewrite Step.
Qed.

Theorem lifetimes_concat : forall h past xs ys full last,
  replay_lifetimes h past (xs ++ ys) = Some (full,last) <->
  exists left right mid, full = left ++ right /\
    replay_lifetimes h past xs = Some (left,mid) /\
    replay_lifetimes mid (past ++ strip_origins xs) ys = Some (right,last).
Proof.
  intros. rewrite lifetimes_exact. split.
  - intros [Names Run]. apply translate_split in Names as (left & right & -> & L & R).
    apply replay_split in Run as (mid & A & B).
    exists left,right,mid. rewrite !lifetimes_exact. auto.
  - intros (left & right & mid & -> & Before & After).
    apply lifetimes_exact in Before as [L A]. apply lifetimes_exact in After as [R B].
    split;[exact (translate_append _ _ _ L _ _ R)|apply replay_split;now exists mid].
Qed.

Theorem lifetime_extension : forall raw actions mid, audit_lifetimes raw = Some (actions,mid) ->
  forall more full last,
  audit_lifetimes (raw ++ more) = Some (full,last) <->
  exists updates, full = actions ++ updates /\
    replay_lifetimes mid (strip_origins raw) more = Some (updates,last).
Proof.
  intros * Before more full last. unfold audit_lifetimes in *.
  rewrite lifetimes_concat. split.
  - intros (a & b & t & Eq & L & R). rewrite Before in L. injection L as <- <-. now exists b.
  - intros (updates & -> & Tail). now exists actions,updates,mid.
Qed.

Theorem invalid_lifetime_prefix : forall raw, audit_lifetimes raw = None ->
  forall more, audit_lifetimes (raw ++ more) = None.
Proof.
  intros * Bad more. destruct (audit_lifetimes (raw ++ more)) as [[actions last]|] eqn:Valid;
    [|reflexivity].
  apply lifetimes_concat in Valid as (p & q & mid & _ & Run & _).
  unfold audit_lifetimes in Bad. congruence.
Qed.
