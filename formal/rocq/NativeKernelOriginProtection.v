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
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Definition retains positions e :=
  match e with Obtain _ => True | ReturnFrom i _ => ~ In i positions end.

Theorem number_member : forall past positions ids,
  owner_numbers past positions = Some ids ->
  forall i id, origin_number past i = Some id -> (In i positions <-> In id ids).
Proof.
  intros * Keys i id Hit. split.
  - intros Inside. destruct (translation_member _ _ _ Keys i Inside) as (k & Member & Eq).
    rewrite Hit in Eq. injection Eq as <-. assumption.
  - intros Inside. apply owner_inverse in Keys. apply origin_number_iff in Hit.
    destruct (translation_member _ _ _ Keys id Inside) as (j & Member & Eq).
    rewrite Hit in Eq. injection Eq as <-. assumption.
Qed.

Theorem retained_step : forall past positions ids,
  owner_numbers past positions = Some ids ->
  forall e a, number_at past e = Some a -> (retains positions e <-> keeps ids a).
Proof.
  intros * Keys [b|i addr] a Step.
  - injection Step as <-. reflexivity.
  - destruct (numbered_origin _ _ _ _ Step) as (id & b & -> & Hit & _).
    assert (Num : origin_number past i = Some id) by (unfold origin_number;now rewrite Hit).
    cbn [retains keeps]. now rewrite (number_member _ _ _ Keys _ _ Num).
Qed.

Theorem retained_trace : forall raw past actions, translate_trace past raw = Some actions ->
  forall positions ids, owner_numbers past positions = Some ids ->
    (Forall (retains positions) raw <-> Forall (keeps ids) actions).
Proof.
  induction raw as [|e tail IH];intros past actions Hit positions ids Keys.
  - injection Hit as <-. split;constructor.
  - apply translate_cons in Hit as (a & rest & -> & Step & End).
    now rewrite !Forall_cons_iff,(retained_step _ _ _ Keys _ _ Step),
      (IH _ _ End _ _ (owner_extension _ _ _ Keys _)).
Qed.

Theorem return_retired : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  forall i addr, In (ReturnFrom i addr) raw ->
  exists id b, grant_origin (strip_origins raw) i = Some (id,b) /\
    base b = addr /\ retired last id.
Proof.
  intros * Run i addr Inside. apply in_split in Inside as (p & q & ->).
  destruct (lifetime_cut _ _ _ Run p (ReturnFrom i addr :: q) eq_refl)
    as (xs & ys & mid & _ & Before & _).
  destruct (return_origin _ _ _ _ _ _ _ _ Before Run) as (id & b & t & Orig & _ & _ & Eq & _ & Dead).
  exists id,b. split;[|now split].
  unfold strip_origins. rewrite map_app. exact (origin_stable _ _ _ _ Orig _).
Qed.

Theorem stale_release_invalid : forall past actions h i id b, audit_lifetimes past = Some (actions,h) ->
  grant_origin (strip_origins past) i = Some (id,b) -> retired h id ->
  forall addr more, audit_lifetimes (past ++ ReturnFrom i addr :: more) = None.
Proof.
  intros * Before Orig [_ Absent] addr more.
  destruct (audit_lifetimes (past ++ ReturnFrom i addr :: more)) as [[full last]|] eqn:Run;
    [|reflexivity].
  destruct (return_origin _ _ _ _ _ _ _ _ Before Run) as (key & c & _t & Hit & _ & Live & _).
  rewrite Orig in Hit. injection Hit as <- <-.
  exfalso. exact (Absent (in_map (@fst nat block) _ (id,b) Live)).
Qed.

Theorem repeated_return_invalid : forall past i old, In (ReturnFrom i old) past ->
  forall addr more, audit_lifetimes (past ++ ReturnFrom i addr :: more) = None.
Proof.
  intros * Inside addr more. destruct (audit_lifetimes past) as [[actions h]|] eqn:Before.
  - destruct (return_retired _ _ _ Before _ _ Inside) as (id & b & Hit & _ & Dead).
    exact (stale_release_invalid _ _ _ _ _ _ Before Hit Dead _ _).
  - exact (invalid_lifetime_prefix _ Before _).
Qed.

Theorem return_value_unique : forall raw actions last, audit_lifetimes raw = Some (actions,last) ->
  forall i a b, In (ReturnFrom i a) raw -> In (ReturnFrom i b) raw -> a = b.
Proof.
  intros * Run i a b One Two.
  destruct (return_retired _ _ _ Run _ _ One) as (id & x & H & A & _).
  destruct (return_retired _ _ _ Run _ _ Two) as (key & y & K & B & _).
  congruence.
Qed.
