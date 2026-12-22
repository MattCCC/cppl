From Stdlib Require Import List String Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeKernelScheduleTransport NativeKernelExactSlots.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The actions can change without altering the move list or access
   category. This is stronger than pointwise success preservation. *)
Definition unchanged_metadata u v :=
  kind u = kind v /\ spent u = spent v /\ same_action u v.
Definition aligned := Forall2 unchanged_metadata.

Lemma aligned_slots : forall us vs, aligned us vs -> same_slots us vs.
Proof.
  intros * Both. induction Both as [|u v us vs [_ [_ Step]] Tail IH];constructor;assumption.
Qed.

Lemma aligned_spent : forall us vs, aligned us vs -> all_spent us = all_spent vs.
Proof.
  intros * Both. induction Both as [|u v us vs [_ [Spent _]] Tail IH];[reflexivity|].
  cbn [all_spent]. now rewrite Spent,IH.
Qed.

Lemma aligned_concern : forall us vs, aligned us vs -> concerned us = concerned vs.
Proof.
  intros * Both. induction Both as [|u v us vs [Kind _] Tail IH];[reflexivity|].
  cbn [concerned]. now rewrite Kind,IH.
Qed.

Lemma aligned_change : forall us vs, aligned us vs -> changing us = changing vs.
Proof.
  intros * Both. induction Both as [|u v us vs [Kind [Spent _]] Tail IH];[reflexivity|].
  cbn [changing]. now rewrite Kind,Spent,IH.
Qed.

Theorem aligned_interference : forall us vs, aligned us vs -> interfere us = interfere vs.
Proof.
  intros * Both. unfold interfere. now rewrite (aligned_concern _ _ Both),(aligned_change _ _ Both).
Qed.

Lemma aligned_watch : forall u v, unchanged_metadata u v -> interchangeable (watched u) (watched v).
Proof.
  intros u v [_ [Spent Step]]. unfold watched. rewrite Spent.
  apply interchangeable_chain;[intros d s;reflexivity|]. intros M.
  apply interchangeable_chain;[exact Step|]. intros r d s. reflexivity.
Qed.

Lemma aligned_alone : forall ms u v, unchanged_metadata u v ->
  interchangeable (alone ms u) (alone ms v).
Proof.
  intros ms u v Step. destruct ms;cbn [alone].
  - apply interchangeable_chain;[now apply aligned_watch|intros r d s;reflexivity].
  - apply interchangeable_chain;[intros d s;reflexivity|]. intros ps.
    apply interchangeable_chain;[intros d s;reflexivity|]. intros x.
    apply interchangeable_chain;[now apply aligned_watch|intros r d s;reflexivity].
Qed.

Lemma aligned_attempt : forall ms u v, unchanged_metadata u v ->
  interchangeable (attempt ms u) (attempt ms v).
Proof.
  intros ms u v Step. unfold attempt. rewrite (proj1 (proj2 Step)).
  destruct ms;[destruct (spent v)|];try now apply aligned_alone.
  apply interchangeable_chain;[exact (proj2 (proj2 Step))|intros r d s;reflexivity].
Qed.

Definition matching_trials := Forall2 (fun x y =>
  @fst (list (exec rv)) operand x = @fst (list (exec rv)) operand y /\ unchanged_metadata (snd x) (snd y)).

Lemma align_trials_after : forall us vs, aligned us vs ->
  forall fixed before acted, matching_trials (trials_after fixed before acted us)
    (trials_after fixed before acted vs).
Proof.
  intros * Both. induction Both as [|u v us vs Step Tail IH];intros fixed before acted;[constructor|].
  cbn [trials_after]. rewrite (aligned_spent _ _ Tail),(proj1 Step),(proj1 (proj2 Step)).
  destruct (kind v), (joined before (if fixed then [] else all_spent vs)),acted,fixed;
    cbn [joined];try apply IH;(constructor;[exact (conj eq_refl Step)|apply IH]).
Qed.

Theorem align_trials : forall us vs, aligned us vs -> forall fixed,
  matching_trials (trials fixed us) (trials fixed vs).
Proof. intros. now apply align_trials_after. Qed.

Theorem trial_at : forall us vs, matching_trials us vs -> forall n,
  match nth_error us n,nth_error vs n with
  | None,None => True
  | Some (ms,u), Some (ns,v) => interchangeable (attempt ms u) (attempt ns v)
  | _, _ => False end.
Proof.
  intros * Both. induction Both as [|[ms u] [ns v] us vs [Same Step] Tail IH];intros [|n];try exact I.
  - cbn [fst snd] in Same,Step. subst ns. now apply aligned_attempt.
  - exact (IH n).
Qed.

Theorem tried_interchangeable : forall A E us vs (m m' : exec A), matching_trials us vs ->
  interchangeable m m' -> interchangeable (tried E us m) (tried E vs m').
Proof.
  intros * Both Run d s. unfold tried. rewrite (Run d s).
  pose proof (trial_at _ _ Both (turn E (next s))) as Step.
  destruct (nth_error us _) as [[ms u]|], (nth_error vs _) as [[ns v]|];try contradiction;try reflexivity.
  now rewrite (Step d s).
Qed.

Lemma aligned_checked : forall u v (c : bool), unchanged_metadata u v ->
  interchangeable (match c, kind u with true, Action => watched u | _, _ => act u end)
    (match c, kind v with true, Action => watched v | _, _ => act v end).
Proof.
  intros * Step. rewrite (proj1 Step). destruct c, (kind v);try exact (proj2 (proj2 Step)).
  now apply aligned_watch.
Qed.

Lemma aligned_turn : forall A us vs, aligned us vs -> forall c (k l : list rv -> exec A),
  (forall rs, interchangeable (k rs) (l rs)) ->
  interchangeable (in_turn c us k) (in_turn c vs l).
Proof.
  intros * Both. induction Both as [|u v us vs Step Tail IH];intros c k l Result.
  - exact (Result []).
  - cbn [in_turn]. apply interchangeable_chain;[now apply aligned_checked|].
    intros x. apply IH. intros rs. apply Result.
Qed.

Lemma aligned_spread : forall A us vs, aligned us vs -> forall (k l : list rv -> exec A),
  (forall rs, interchangeable (k rs) (l rs)) ->
  forall rs, interchangeable (spread us k rs) (spread vs l rs).
Proof.
  intros * Both. induction Both as [|u v us vs Step Tail IH];intros k l Result [|x rs];
    cbn [spread];try (intros d s;reflexivity).
  - exact (Result []).
  - apply IH. intros xs. apply Result.
Qed.

Definition matching_slots := Forall2 (fun (x y : nat * operand) => fst x = fst y /\ unchanged_metadata (snd x) (snd y)).

Lemma aligned_indexed : forall us vs, aligned us vs -> forall i, matching_slots (indexed i us) (indexed i vs).
Proof.
  intros * Both. induction Both as [|u v us vs Step Tail IH];intros i;cbn [indexed];constructor;
    [exact (conj eq_refl Step)|apply IH].
Qed.

Lemma matching_taken_out : forall xs ys, matching_slots xs ys -> forall i,
  match taken_out i xs, taken_out i ys with
  | Some (x, xs'), Some (y, ys') => (fst x = fst y /\ unchanged_metadata (snd x) (snd y)) /\ matching_slots xs' ys'
  | None, None => True
  | _, _ => False end.
Proof.
  intros * Both. induction Both as [|x y xs ys Step Tail IH];intros [|i];cbn [taken_out];try exact I.
  - exact (conj Step Tail).
  - specialize (IH i). destruct (taken_out i xs) as [[x' xs']|], (taken_out i ys) as [[y' ys']|];
      try contradiction;try exact I.
    destruct IH as [Same Rest]. split;[exact Same|constructor;assumption].
Qed.

Lemma matching_ordered : forall m code xs ys, matching_slots xs ys ->
  matching_slots (ordered m code xs) (ordered m code ys).
Proof.
  induction m as [|m IH];intros code xs ys Both;cbn [ordered];[constructor|].
  pose proof (matching_taken_out _ _ Both (code mod S m)) as Step.
  destruct (taken_out _ xs) as [[x xs']|], (taken_out _ ys) as [[y ys']|];try contradiction;[|constructor].
  destruct Step as [Same Rest]. constructor;[exact Same|now apply IH].
Qed.

Lemma matching_each : forall A xs ys, matching_slots xs ys -> forall got (k l : list (nat * rv) -> exec A),
  (forall g, interchangeable (k g) (l g)) -> interchangeable (each xs got k) (each ys got l).
Proof.
  intros * Both. induction Both as [|[i u] [j v] xs ys [Same Step] Tail IH];intros got k l Result.
  - apply Result.
  - cbn [fst snd] in Same,Step. subst j. cbn [each].
    apply interchangeable_chain;[exact (proj2 (proj2 Step))|]. intros r. now apply IH.
Qed.

Lemma aligned_any_order : forall A us vs, aligned us vs -> forall code (k l : list rv -> exec A),
  (forall rs, interchangeable (k rs) (l rs)) ->
  interchangeable (in_any_order code us k) (in_any_order code vs l).
Proof.
  intros * Both code k l Result. unfold in_any_order. rewrite (Forall2_length Both).
  apply matching_each;[apply matching_ordered, aligned_indexed, Both|].
  intros got d s. destruct (gathered _ _ got);[apply Result|reflexivity].
Qed.

Theorem aligned_operands : forall A E fixed us vs (k l : list rv -> exec A),
  aligned us vs -> (forall rs, interchangeable (k rs) (l rs)) ->
  interchangeable (operands E fixed us k) (operands E fixed vs l).
Proof.
  intros * Both Result. unfold operands. rewrite (aligned_interference _ _ Both).
  destruct (interfere vs);[|now apply aligned_turn].
  unfold among, free. rewrite (aligned_spent _ _ Both).
  destruct fixed, (all_spent vs);try (intros d s;apply aligned_any_order;[exact Both|now apply aligned_spread]);
    apply tried_interchangeable;try (now apply align_trials);
    apply aligned_turn;try exact Both;now apply aligned_spread.
Qed.
