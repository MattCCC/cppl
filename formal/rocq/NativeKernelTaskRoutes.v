From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection NativeCxxReadOrder.
From CppL Require Import NativeKernelParameterTasks.
From CppL Require Import NativeKernelSerialTasks.
From CppL Require Import NativeKernelTaskEvaluation.
From CppL Require Import NativeKernelTaskSlots.
From CppL Require Import NativeKernelTaskSchedule.
From CppL Require Import NativeKernelOrderBallots.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Fixpoint routes (fuel : nat) (ns : list nat) : list (list nat) :=
  match fuel with
  | 0 => [[]]
  | S k => flat_map (fun i => map (cons i) (routes k (advance_slot i ns)))
      (seq 0 (length ns))
  end.

Definition schedules ns := routes (amount ns) ns.

Theorem route_step : forall k ns i ps, In (i::ps) (routes (S k) ns) <->
  i < length ns /\ In ps (routes k (advance_slot i ns)).
Proof.
  intros. cbn [routes]. rewrite in_flat_map. split.
  - intros (j & Index & Entry). apply in_seq in Index.
    apply in_map_iff in Entry as (rest & Eq & Inside).
    injection Eq as -> ->. split;[lia|assumption].
  - intros [Index Entry]. exists i. split;[apply in_seq;lia|now apply in_map].
Qed.

Theorem route_length : forall k ns plan, In plan (routes k ns) -> length plan = k.
Proof.
  induction k as [|k IH];intros ns plan Member.
  - destruct Member as [<-|Bad];[reflexivity|contradiction].
  - cbn [routes] in Member. apply in_flat_map in Member as (i & Index & Entry).
    apply in_map_iff in Entry as (rest & <- & Inside).
    cbn [length]. now rewrite (IH _ _ Inside).
Qed.

Theorem route_prefix : forall k ns plan,
  In plan (routes k ns) <-> length plan = k /\ exists ms, consume ns plan = Some ms.
Proof.
  induction k as [|k IH];intros ns [|i ps].
  - split;[intros;split;[reflexivity|now exists ns]|intros;now left].
  - split;[intros [Bad|Bad];[discriminate|contradiction]|intros [Bad _];discriminate].
  - split;[intro Member;apply route_length in Member;discriminate|intros [Bad _];discriminate].
  - rewrite route_step,IH. cbn [length consume]. destruct (Nat.ltb i (length ns)) eqn:Test.
    + apply Nat.ltb_lt in Test. split.
      * intros [_ [Size Run]]. split;[lia|assumption].
      * intros [Size Run]. split;[assumption|split;[lia|assumption]].
    + apply Nat.ltb_ge in Test. split;[intros [Bad _];lia|intros [_ [ms Bad]];discriminate].
Qed.

Theorem schedules_exact : forall ns, nonempty_slots ns -> forall plan,
  In plan (schedules ns) <-> schedule ns plan.
Proof.
  intros ns Good plan. unfold schedules. rewrite route_prefix. split.
  - intros [Size [ms Run]].
    apply (proj2 (consume_saturated _ _ _ Good Run)) in Size. subst. assumption.
  - intros Full. split;[now apply schedule_length|now exists []].
Qed.

Lemma separate_indices : forall indices (group : nat -> list (list nat)), NoDup indices ->
  (forall i, In i indices -> NoDup (group i)) ->
  NoDup (flat_map (fun i => map (cons i) (group i)) indices).
Proof.
  intros indices group D. induction D as [|i indices Outside _ IH];intros Members;[constructor|].
  cbn [flat_map]. apply disjoint_plans.
  - apply prepend_distinct,Members. now left.
  - apply IH. intros j Inside. apply Members. now right.
  - intros p Here There. apply in_map_iff in Here as (xs & <- & _).
    apply in_flat_map in There as (j & Member & Hit).
    apply in_map_iff in Hit as (ys & Eq & _). injection Eq as -> _. contradiction.
Qed.

Theorem routes_distinct : forall k ns, NoDup (routes k ns).
Proof.
  induction k as [|k IH];intros ns;[repeat constructor;intro Bad;contradiction|].
  cbn [routes]. apply (separate_indices _ (fun i => routes k (advance_slot i ns))).
  - apply seq_NoDup.
  - intros. apply IH.
Qed.

Theorem routes_extend : forall ns k plan, nonempty_slots ns ->
  In plan (routes k ns) ->
  exists extra, In (plan ++ extra) (schedules ns) /\ length extra = amount ns - k.
Proof.
  intros * Good Hit. apply route_prefix in Hit as [Size Partial].
  apply (schedule_extendable _ _ Good) in Partial as [extra Full].
  exists extra. split;[now apply schedules_exact|].
  apply (schedule_length _ _ Good) in Full. rewrite length_app in Full. lia.
Qed.

Theorem schedule_prefix_route : forall ns plan extra, nonempty_slots ns ->
  In (plan ++ extra) (schedules ns) -> In plan (routes (length plan) ns).
Proof.
  intros * Good Full. apply (schedules_exact _ Good) in Full.
  apply route_prefix. split;[reflexivity|]. apply (schedule_extendable _ _ Good).
  now exists extra.
Qed.

Theorem empty_routes : forall ns k, nonempty_slots ns -> amount ns < k -> routes k ns = [].
Proof.
  intros * Good Small. destruct (routes k ns) as [|p ps] eqn:Eq;[reflexivity|].
  assert (Member : In p (routes k ns)) by (rewrite Eq;now left).
  apply route_prefix in Member as [Size [ms Done]].
  pose proof (consume_account _ _ _ Good Done). lia.
Qed.
