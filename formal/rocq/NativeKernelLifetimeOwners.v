(* The owner vector is specified entirely by origins and matching returns. *)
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
From CppL Require Import NativeKernelLifetimeRelease.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Definition active_owners raw positions (selected : grants) :=
  Forall2 (fun i g => grant_origin (strip_origins raw) i = Some g /\
                      unreturned raw i) positions selected.

Lemma active_owner_numbers : forall raw positions selected,
  active_owners raw positions selected ->
  owner_numbers (strip_origins raw) positions = Some (map fst selected).
Proof.
  intros * Picks. unfold owner_numbers. apply translation_pair.
  induction Picks as [|i g ps gs [Found _] Rest IH]; constructor; try assumption.
  unfold origin_number. now rewrite Found.
Qed.

Lemma active_owner_member : forall raw positions selected,
  active_owners raw positions selected ->
  forall i g, grant_origin (strip_origins raw) i = Some g ->
  (In i positions <-> In g selected).
Proof.
  intros * Picks i [id b] Found.
  induction Picks as [|j [num c] ps gs [At _] Rest IH]; simpl; [tauto|].
  rewrite IH. split.
  - intros [->|H];[left;congruence|now right].
  - intros [Eq|H];[|now right]. injection Eq as -> ->.
    left. exact (proj1 (origin_unique _ _ _ _ _ _ At Found)).
Qed.

Theorem active_owner_inclusion : forall raw events h,
  audit_lifetimes raw = Some (events,h) ->
  forall positions selected, active_owners raw positions selected ->
    incl selected (active h).
Proof.
  intros * Run * Picks. induction Picks as [|i [id b] ps gs [At OK] Rest IH].
  - intros g [].
  - intros g [<-|H]; [|now apply IH].
    apply (proj1 (unreturned_live _ _ _ Run _ _ _ At)). exact OK.
Qed.

Theorem live_numbered_owners : forall raw events h,
  audit_lifetimes raw = Some (events,h) ->
  forall positions (selected : grants),
    owner_numbers (strip_origins raw) positions = Some (map fst selected) ->
    incl selected (active h) -> active_owners raw positions selected.
Proof.
  intros * Run positions. unfold owner_numbers.
  induction positions as [|i ps IH]; intros [|[id b] gs] Keys Inside.
  - constructor.
  - discriminate.
  - apply translation_cons in Keys as (y & rest & Bad & _). discriminate.
  - apply translation_cons in Keys as (y & rest & Eq & Key & Tail).
    simpl in Eq. injection Eq as <- <-.
    assert (Head : In (id,b) (active h)) by (apply Inside; now left).
    apply (unreturned_exact _ _ _ Run) in Head as (j & Hit & OK).
    unfold origin_number in Key.
    destruct (grant_origin (strip_origins raw) i) as [[m c]|] eqn:At; [|discriminate].
    simpl in Key. injection Key as ->.
    destruct (origin_unique _ _ _ _ _ _ At Hit) as [-> ->].
    constructor; [now split|]. apply IH; [exact Tail|].
    intros g H. apply Inside. now right.
Qed.

Theorem active_owners_exact : forall raw events h,
  audit_lifetimes raw = Some (events,h) ->
  forall positions selected, active_owners raw positions selected <->
    owner_numbers (strip_origins raw) positions = Some (map fst selected) /\
    incl selected (active h).
Proof.
  intros * Run *; split.
  - intros Picks. exact (conj (active_owner_numbers _ _ _ Picks)
      (active_owner_inclusion _ _ _ Run _ _ Picks)).
  - intros [Keys Inside]. exact (live_numbered_owners _ _ _ Run _ _ Keys Inside).
Qed.

Theorem active_owners_unique : forall raw positions x y,
  active_owners raw positions x -> active_owners raw positions y -> x = y.
Proof.
  intros * Picks. revert y. induction Picks as [|i g ps gs [At OK] Rest IH];
    intros y More; inversion More as [|j t js ts Pair Tail]; subst; [reflexivity|].
  destruct Pair as [Hit _]. f_equal; [congruence|now apply IH].
Qed.
