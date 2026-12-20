From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* A ballot is a list of positions in successive, shrinking argument lists.
   Positions distinguish equal operands as well as different ones. *)
Fixpoint ballots (count : nat) : list (list nat) :=
  match count with
  | 0 => [[]]
  | S n => flat_map (fun pos => map (cons pos) (ballots n)) (seq 0 (S n))
  end.

Lemma plan_zero : forall plan, valid_positions 0 plan <-> plan = [].
Proof.
  intros [|x xs];split;try reflexivity.
  - split;[reflexivity|intros [|i];discriminate].
  - intros [Bad _]. discriminate.
  - discriminate.
Qed.

Lemma plan_step : forall n pos plan,
  valid_positions (S n) (pos::plan) <-> pos <= n /\ valid_positions n plan.
Proof.
  intros n pos plan. unfold valid_positions. cbn [length]. split.
  - intros [Size Bound]. split.
    + specialize (Bound 0 pos eq_refl). lia.
    + split;[lia|]. intros i p Hit. specialize (Bound (S i) p Hit). lia.
  - intros [First [Size Bound]]. split;[lia|].
    intros [|i] p Hit.
    + injection Hit as <-. lia.
    + specialize (Bound i p Hit). lia.
Qed.

Theorem ballot_membership : forall count plan,
  In plan (ballots count) <-> valid_positions count plan.
Proof.
  induction count as [|n IH];intros plan.
  - rewrite plan_zero. cbn. intuition congruence.
  - cbn [ballots]. rewrite in_flat_map. split.
    + intros (i & Range & Inside). apply in_seq in Range.
      apply in_map_iff in Inside. destruct Inside as (xs & <- & Inside).
      apply plan_step. split;[lia|now apply IH].
    + destruct plan as [|i xs];[intros [Bad _];discriminate|].
      rewrite plan_step. intros [Range Good]. exists i. split.
      * apply in_seq. lia.
      * apply in_map. now apply IH.
Qed.

Lemma plan_suffix : forall n prefix suffix,
  valid_positions n (prefix ++ suffix) ->
  valid_positions (n - length prefix) suffix.
Proof.
  intros n prefix. revert n. induction prefix as [|i xs IH];intros n suffix Good.
  - now rewrite Nat.sub_0_r.
  - destruct n as [|n];[destruct Good as [Bad _];discriminate|].
    apply plan_step in Good. exact (IH n suffix (proj2 Good)).
Qed.

Lemma plan_prefix : forall n prefix suffix suffix',
  valid_positions n (prefix ++ suffix) ->
  valid_positions (length suffix) suffix' ->
  valid_positions n (prefix ++ suffix').
Proof.
  intros n prefix. revert n. induction prefix as [|i xs IH];intros n suffix suffix' Good Replace.
  - destruct Good as [Size _]. now rewrite <- Size.
  - destruct n as [|n];[destruct Good as [Bad _];discriminate|].
    apply plan_step in Good. apply plan_step. split;[exact (proj1 Good)|].
    exact (IH n suffix suffix' (proj2 Good) Replace).
Qed.

Lemma ballot_group_length : forall (positions : list nat) (plans : list (list nat)),
  length (flat_map (fun pos => map (cons pos) plans) positions) =
    length positions * length plans.
Proof.
  induction positions;intro plans;[reflexivity|].
  cbn [flat_map length Nat.mul]. now rewrite length_app,length_map,IHpositions.
Qed.

Theorem ballot_count : forall n, length (ballots n) = fact n.
Proof.
  induction n;[reflexivity|]. cbn [ballots fact].
  now rewrite ballot_group_length,length_seq,IHn.
Qed.

Lemma prepend_distinct : forall pos (plans : list (list nat)),
  NoDup plans -> NoDup (map (cons pos) plans).
Proof.
  intros pos plans D. induction D as [|plan plans Outside _ IH];constructor;[|assumption].
  intro InList. apply in_map_iff in InList. destruct InList as (p & Equal & Member).
  injection Equal as ->. contradiction.
Qed.

Lemma disjoint_plans : forall (xs ys : list (list nat)),
  NoDup xs -> NoDup ys -> (forall plan, In plan xs -> ~ In plan ys) ->
  NoDup (xs ++ ys).
Proof.
  intros xs ys D. induction D as [|p ps Outside _ IH];intros Other Disjoint;[exact Other|].
  constructor.
  - rewrite in_app_iff. intros [Bad|Bad];[contradiction|].
    exact (Disjoint p (or_introl eq_refl) Bad).
  - apply IH;[assumption|]. intros plan Member. apply Disjoint. now right.
Qed.

Lemma group_distinct : forall positions (plans : list (list nat)),
  NoDup positions -> NoDup plans ->
  NoDup (flat_map (fun pos => map (cons pos) plans) positions).
Proof.
  intros positions plans D P. induction D as [|i indices Outside _ IH];[constructor|].
  cbn [flat_map]. apply disjoint_plans;[now apply prepend_distinct|assumption|].
  intros p Here There. apply in_map_iff in Here. destruct Here as (xs & <- & _).
  apply in_flat_map in There. destruct There as (j & Member & Hit).
  apply in_map_iff in Hit. destruct Hit as (ys & Equal & _).
  injection Equal as -> _. contradiction.
Qed.

Theorem ballot_distinct : forall n, NoDup (ballots n).
Proof.
  induction n;[repeat constructor;intro Bad;contradiction|].
  apply group_distinct;[apply seq_NoDup|assumption].
Qed.
