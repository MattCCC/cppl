From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection NativeCxxReadOrder.
From CppL Require Import NativeKernelParameterTasks.
From CppL Require Import NativeKernelSerialTasks.
From CppL Require Import NativeKernelTaskEvaluation.
From CppL Require Import NativeKernelTaskSlots.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* A schedule names a remaining parameter by its current position. The
   same parameter may be selected again until its last action finishes. *)
Fixpoint consume (ns : list nat) (steps : list nat) : option (list nat) :=
  match steps with
  | [] => Some ns
  | i::ps => if Nat.ltb i (length ns)
             then consume (advance_slot i ns) ps
             else None
  end.
Definition schedule ns steps := consume ns steps = Some [].

Theorem schedule_empty : forall ns, schedule ns [] <-> ns = [].
Proof. unfold schedule. intros. cbn. split;congruence. Qed.

Theorem schedule_cons : forall ns i ps, schedule ns (i::ps) <->
  i < length ns /\ schedule (advance_slot i ns) ps.
Proof.
  intros. unfold schedule. cbn [consume]. destruct (Nat.ltb i (length ns)) eqn:Test.
  - apply Nat.ltb_lt in Test. tauto.
  - apply Nat.ltb_ge in Test. split;[discriminate|intros [Bad _];lia].
Qed.

Theorem consume_app : forall ns first rest,
  consume ns (first ++ rest) =
    match consume ns first with Some ms => consume ms rest | None => None end.
Proof.
  intros ns first. revert ns. induction first as [|i ps IH];intros ns rest;[reflexivity|].
  cbn [app consume]. destruct (Nat.ltb i (length ns));[apply IH|reflexivity].
Qed.

Theorem schedule_split : forall ns first rest, schedule ns (first ++ rest) <->
  exists ms, consume ns first = Some ms /\ schedule ms rest.
Proof.
  intros. unfold schedule. rewrite consume_app. destruct (consume ns first) as [ms|].
  - split;[intros Good;now exists ms|intros (vs & Eq & Good);injection Eq as ->;assumption].
  - split;[discriminate|intros (vs & Bad & _);discriminate].
Qed.

Theorem consume_positive : forall steps ns ms, nonempty_slots ns ->
  consume ns steps = Some ms -> nonempty_slots ms.
Proof.
  induction steps as [|i ps IH];intros ns ms Good Run.
  - injection Run as <-. assumption.
  - cbn [consume] in Run. destruct (Nat.ltb i (length ns));[|discriminate].
    exact (IH _ _ (advance_positive _ Good i) Run).
Qed.

Theorem consume_account : forall steps ns ms, nonempty_slots ns ->
  consume ns steps = Some ms -> amount ns = length steps + amount ms.
Proof.
  induction steps as [|i ps IH];intros ns ms Good Run.
  - injection Run as <-. reflexivity.
  - cbn [consume] in Run. destruct (Nat.ltb i (length ns)) eqn:Test;[|discriminate].
    apply Nat.ltb_lt in Test. rewrite (advance_cost ns Good i Test).
    cbn [length Nat.add]. f_equal. exact (IH _ _ (advance_positive _ Good i) Run).
Qed.

Theorem schedule_length : forall ns plan, nonempty_slots ns -> schedule ns plan ->
  length plan = amount ns.
Proof.
  intros * Good Run. pose proof (consume_account _ _ _ Good Run) as Size.
  cbn [amount] in Size. lia.
Qed.

Theorem consume_saturated : forall ns plan ms, nonempty_slots ns ->
  consume ns plan = Some ms -> (ms = [] <-> length plan = amount ns).
Proof.
  intros * Good Run. pose proof (consume_account _ _ _ Good Run) as Size.
  rewrite <- (amount_zero _ (consume_positive _ _ _ Good Run)). lia.
Qed.

Theorem consume_extend : forall ns, nonempty_slots ns -> forall i, i < length ns ->
  exists ps, schedule ns (i::ps).
Proof.
  assert (Build : forall n ns, nonempty_slots ns -> amount ns = n ->
      schedule ns (List.repeat 0 n)).
  { induction n as [|n IH];intros ns Good Size.
    - apply schedule_empty. now apply (amount_zero _ Good).
    - assert (Open : 0 < length ns).
      { destruct ns;[discriminate|cbn;lia]. }
      apply schedule_cons. split;[assumption|]. apply IH;[now apply advance_positive|].
      pose proof (advance_cost ns Good 0 Open). lia. }
  intros ns Good i Range. exists (List.repeat 0 (amount (advance_slot i ns))).
  apply schedule_cons. split;[assumption|]. apply Build;[now apply advance_positive|reflexivity].
Qed.

Theorem schedule_exists : forall ns, nonempty_slots ns -> exists plan, schedule ns plan.
Proof.
  intros [|n ns] Good;[now exists []|].
  destruct (consume_extend _ Good 0 ltac:(cbn;lia)) as [ps Run].
  now exists (0::ps).
Qed.

Theorem schedule_extendable : forall ns steps, nonempty_slots ns ->
  ((exists ms, consume ns steps = Some ms) <-> exists suffix, schedule ns (steps ++ suffix)).
Proof.
  intros * Good. split.
  - intros [ms Run]. destruct (schedule_exists _ (consume_positive _ _ _ Good Run)) as [ps Full].
    exists ps. apply schedule_split. now exists ms.
  - intros [ps Full]. apply schedule_split in Full as (ms & Run & _). now exists ms.
Qed.

Theorem schedule_no_extension : forall ns first rest, nonempty_slots ns ->
  schedule ns first -> schedule ns (first ++ rest) -> rest = [].
Proof.
  intros * Good Short Long. pose proof (schedule_length _ _ Good Short) as A.
  pose proof (schedule_length _ _ Good Long) as B. rewrite length_app in B.
  apply length_zero_iff_nil. lia.
Qed.

Theorem schedule_replace : forall ns first rest next, schedule ns (first ++ rest) ->
  (forall ms, consume ns first = Some ms -> schedule ms next) ->
  schedule ns (first ++ next).
Proof.
  intros * Run Replace. apply schedule_split in Run as (ms & Run & _).
  apply schedule_split. exists ms. split;[assumption|now apply Replace].
Qed.
