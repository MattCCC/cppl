From Stdlib Require Import Arith List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelAllocationTickets NativeKernelAllocationState NativeKernelAllocationLog
  NativeKernelAllocationReconcile NativeKernelAllocationFrame NativeKernelAllocationRetirement
  NativeKernelGrantOwnership NativeKernelGrantUnwind NativeKernelIssuedGrants NativeKernelScopedRecovery.
From CppL Require Import NativeKernelOutputScope NativeKernelPeakLimit NativeKernelTracePressure NativeKernelScopedPressure.
Import ListNotations.
Local Open Scope nat_scope.

Theorem live_since_entry : forall log actions initial final own id b,
  output_scope log actions = Some (initial,final,own) ->
  (In (id,b) own <-> In id (issued actions) /\ survives id b (log ++ actions)).
Proof.
  intros * Check.
  destruct (output_scope_sound _ _ _ _ _ Check) as [End [Ok [Run Own]]].
  destruct (proj1 (output_scope_exact _ _ _ _ _) Check) as [_ [_ Active]].
  rewrite <- (surviving_grants _ _ End),Active,in_app_iff,(issued_range _ _ _ _ Run).
  split.
  - intros Member. split;[|now left].
    pose proof (in_map fst _ _ Member) as Here. cbn [fst] in Here.
    pose proof (owns_separation _ _ _ Own id Here) as NotOld.
    assert (Present : In id (map fst (active final))).
    { rewrite Active,map_app. apply in_or_app. now left. }
    split.
    + destruct (le_lt_dec (serial initial) id) as [Fresh|Old];[exact Fresh|].
      exfalso. exact (proj2 (retired_forever _ initial id final (conj Old NotOld) Run) Present).
    + exact (proj1 (Forall_forall _ _) (proj1 (proj1 Own)) _ Present).
  - intros [[Lower _] [Member|Old]];[exact Member|].
    pose proof (proj1 (Forall_forall _ _) (proj1 Ok) _ (in_map fst _ _ Old)) as Upper.
    cbn [fst] in Upper. lia.
Qed.

Lemma release_issued : forall actions order, issued (actions ++ relinquish order) = issued actions.
Proof.
  induction actions as [|[i b|i a] actions IH];intros order.
  - induction order as [|[id b] order Tail];[reflexivity|exact Tail].
  - cbn [app issued]. now rewrite IH.
  - exact (IH order).
Qed.

Definition lifetime_result log actions initial final own :=
  scoped_run initial actions final own /\
  (forall id b, In (id,b) own <-> In id (issued actions) /\ survives id b (log ++ actions)) /\
  (forall limit, peak_limit initial actions limit <->
    NativeKernelTracePressure.high_water 0 actions <= limit) /\
  (forall prefix suffix, actions = prefix ++ suffix ->
    exists mid held, scoped_run initial prefix mid held /\
      serial initial <= serial mid <= serial final /\
      length held <= serial final - serial initial) /\
  forall order, Permutation own order ->
    let after := Arena (serial final) (active initial) in
    audit_events (log ++ actions ++ relinquish order) = Some after /\
    Forall (retired after) (issued actions) /\
    forall id, In id (issued actions) ->
    forall later t, replay_events after later = Some t ->
    forall addr, arena_step t (DropBlock id addr) = None.

Theorem output_lifetimes : forall log actions initial final own,
  output_scope log actions = Some (initial,final,own) ->
  lifetime_result log actions initial final own.
Proof.
  intros * Check.
  pose proof (proj2 (output_scope_sound _ _ _ _ _ Check)) as Scoped.
  split;[exact Scoped|]. split;[intros id b;exact (live_since_entry _ _ _ _ _ _ _ Check)|].
  split;[exact (peak_exact _ _ _ _ Scoped)|]. split;[exact (scoped_prefix _ _ _ _ Scoped)|].
  intros order P after.
  pose proof (scoped_dispose _ _ _ _ Scoped order P) as Closed.
  split.
  - apply replay_split. exists initial. exact (conj (proj1 (proj1 (output_scope_exact _ _ _ _ _) Check))
      (proj1 (proj2 Closed))).
  - pose proof (proj2 (scoped_retirement _ _ _ Closed)) as Done.
    now rewrite release_issued in Done.
Qed.
