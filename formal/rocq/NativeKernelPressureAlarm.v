From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


(* Return the length of the shortest prefix that exceeds the limit. *)
Fixpoint alarm limit n events : option nat :=
  if Nat.leb n limit then
    match events with
    | [] => None
    | e :: tail => option_map S (alarm limit (adjust_load n e) tail)
    end
  else Some 0.

Theorem alarm_clear : forall events limit n,
  alarm limit n events = None <-> high_water n events <= limit.
Proof.
  induction events as [|e events IH]; intros limit n.
  - simpl. destruct (Nat.leb_spec0 n limit);split;intros;try reflexivity;try discriminate;lia.
  - cbn [alarm high_water]. destruct (Nat.leb_spec0 n limit).
    + specialize (IH limit (adjust_load n e)).
      destruct (alarm limit (adjust_load n e) events) as [k|].
      * split;[discriminate|]. intro H. pose proof (proj2 IH ltac:(lia)). discriminate.
      * split;[intros;pose proof (proj1 IH eq_refl);lia|reflexivity].
    + split;intros;[discriminate|lia].
Qed.

Theorem alarm_zero : forall events limit n,
  alarm limit n events = Some 0 <-> limit < n.
Proof.
  destruct events as [|e events]; intros; cbn [alarm];
    destruct (Nat.leb_spec0 n limit);try (split;intros;[discriminate|lia]);
    try (split;intros;[lia|reflexivity]).
  destruct (alarm limit (adjust_load n e) events);simpl;split;intros;try discriminate;lia.
Qed.

Theorem alarm_first : forall events limit n k,
  alarm limit n events = Some k ->
  k <= length events /\ limit < final_load n (firstn k events) /\
  forall j, j < k -> final_load n (firstn j events) <= limit.
Proof.
  induction events as [|e events IH]; intros limit n k H; cbn [alarm] in H;
    destruct (Nat.leb_spec0 n limit);try discriminate;
    try (injection H as <-; simpl; repeat split;intros;lia).
  destruct (alarm limit (adjust_load n e) events) as [i|] eqn:Step;try discriminate.
  injection H as <-. specialize (IH _ _ _ Step). destruct IH as (Le & Large & Early).
  split;[simpl;lia|]. split;[exact Large|].
  intros [|j] Lt;[exact l|]. apply Early. lia.
Qed.

Theorem alarm_unique : forall events limit n k, k <= length events ->
  limit < final_load n (firstn k events) ->
  (forall j, j < k -> final_load n (firstn j events) <= limit) ->
  alarm limit n events = Some k.
Proof.
  intros * Size Over Earlier.
  destruct (alarm limit n events) as [i|] eqn:A.
  - destruct (alarm_first _ _ _ _ A) as (_ & Hit & Before).
    destruct (Nat.lt_trichotomy i k) as [L|[Eq|G]].
    + specialize (Earlier _ L). lia.
    + now subst.
    + specialize (Before _ G). lia.
  - apply alarm_clear in A.
    pose proof (water_cut (firstn k events) (skipn k events) n) as H.
    rewrite firstn_skipn in H. lia.
Qed.

Theorem alarm_positive : forall events limit k,
  alarm limit 0 events = Some k -> 0 < k <= length events.
Proof.
  intros * Hit. split;[|exact (proj1 (alarm_first _ _ _ _ Hit))].
  destruct k;[apply alarm_zero in Hit|];lia.
Qed.

Theorem alarm_excess : forall events limit n,
  limit < high_water n events <-> exists k, alarm limit n events = Some k.
Proof.
  intros. pose proof (alarm_clear events limit n) as Check.
  destruct (alarm limit n events) as [k|].
  - split;[intros;now exists k|]. intros. destruct (le_dec (high_water n events) limit);
      [pose proof (proj2 Check l);discriminate|lia].
  - split;[intros;pose proof (proj1 Check eq_refl);lia|intros [? H];discriminate].
Qed.

Theorem alarm_antitone : forall events n l r k, l <= r ->
  alarm r n events = Some k -> exists j, alarm l n events = Some j /\ j <= k.
Proof.
  intros * Le Right. pose proof (proj1 (proj2 (alarm_first _ _ _ _ Right))) as Over.
  assert (Large : l < high_water n events).
  { pose proof (water_cut (firstn k events) (skipn k events) n) as H.
    rewrite firstn_skipn in H. lia. }
  destruct (proj1 (alarm_excess _ _ _) Large) as (j & Hit).
  exists j. split;[assumption|].
  destruct (le_dec j k);[assumption|].
  pose proof (proj2 (proj2 (alarm_first _ _ _ _ Hit)) k ltac:(lia)). lia.
Qed.
