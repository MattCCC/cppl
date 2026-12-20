From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelPressureAlarm.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Lemma alarm_jump : forall limit n e xs, n <= limit ->
  alarm limit n (e::xs) = option_map S (alarm limit (adjust_load n e) xs).
Proof. intros * Small. cbn [alarm]. now rewrite (proj2 (Nat.leb_le _ _) Small). Qed.

Theorem alarm_before : forall xs limit n i, alarm limit n xs = Some i ->
  forall ys, alarm limit n (xs ++ ys) = Some i.
Proof.
  induction xs as [|e xs IH]; intros limit n i Hit ys.
  - cbn [alarm] in Hit. destruct (Nat.leb_spec0 n limit);[discriminate|].
    injection Hit as <-. apply alarm_zero. lia.
  - destruct (le_dec n limit) as [Le|Gt].
    + rewrite alarm_jump in Hit by assumption.
      destruct (alarm limit (adjust_load n e) xs) as [j|] eqn:Step;try discriminate.
      injection Hit as <-. cbn [app]. rewrite alarm_jump,(IH _ _ _ Step) by assumption.
      reflexivity.
    + assert (Zero : alarm limit n (e::xs) = Some 0) by (apply alarm_zero;lia).
      rewrite Zero in Hit. injection Hit as <-. apply alarm_zero. lia.
Qed.

Theorem alarm_after : forall xs limit n, alarm limit n xs = None -> forall ys,
  alarm limit n (xs ++ ys) =
    option_map (Nat.add (length xs)) (alarm limit (final_load n xs) ys).
Proof.
  induction xs as [|e xs IH]; intros limit n OK ys.
  - simpl. now destruct (alarm limit n ys).
  - assert (Small : n <= limit).
    { apply alarm_clear in OK. pose proof (water_initial (e::xs) n). lia. }
    rewrite alarm_jump in OK by assumption.
    destruct (alarm limit (adjust_load n e) xs) eqn:Step;[discriminate|].
    cbn [app final_load length]. rewrite alarm_jump,(IH _ _ Step) by assumption.
    now destruct (alarm limit (final_load (adjust_load n e) xs) ys).
Qed.

Theorem alarm_split : forall xs limit n k, n <= limit ->
  alarm limit n xs = Some k ->
  exists p q id b, xs = p ++ GrantBlock id b :: q /\ k = S (length p) /\
    high_water n p <= limit /\ final_load n p = limit.
Proof.
  induction xs as [|e xs IH]; intros limit n k Le Hit.
  - apply Nat.leb_le in Le. cbn [alarm] in Hit. now rewrite Le in Hit.
  - rewrite alarm_jump in Hit by assumption.
    destruct (alarm limit (adjust_load n e) xs) as [j|] eqn:Step;try discriminate.
    injection Hit as <-.
    destruct (le_dec (adjust_load n e) limit) as [OK|Over].
    + destruct (IH _ _ _ OK Step) as (p & q & id & b & Split & Size & Bound & Eq).
      exists (e::p),q,id,b. split;[now rewrite Split|]. cbn [length high_water final_load].
      repeat split;lia.
    + assert (A : alarm limit (adjust_load n e) xs = Some 0) by (apply alarm_zero;lia).
      rewrite A in Step. injection Step as <-. destruct e as [id b|id addr].
      * exists [],xs,id,b. simpl in *. repeat split;lia.
      * simpl in Over. lia.
Qed.

Theorem alarm_grant : forall p limit n, high_water n p <= limit -> final_load n p = limit ->
  forall id b q, alarm limit n (p ++ GrantBlock id b :: q) = Some (S (length p)).
Proof.
  intros * Bound Eq id b q. rewrite (alarm_after _ _ _ (proj2 (alarm_clear _ _ _) Bound)),Eq.
  rewrite alarm_jump by lia. cbn [adjust_load].
  rewrite (proj2 (alarm_zero q limit (S limit)) ltac:(lia)). simpl. now rewrite Nat.add_1_r.
Qed.

Theorem alarm_site : forall events limit k, alarm limit 0 events = Some k <->
  exists p q id b, events = p ++ GrantBlock id b :: q /\ k = S (length p) /\
    high_water 0 p <= limit /\ final_load 0 p = limit.
Proof.
  intros. split;[apply alarm_split;lia|].
  intros (p & q & id & b & -> & -> & Bound & Eq). now apply alarm_grant.
Qed.
