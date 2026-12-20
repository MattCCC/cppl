From Stdlib Require Import List String Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
From CppL Require Import NativeKernelScheduleTransport.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The outer order may cause an argument to run in another state.
   Agreement at every state transports all exits, even after a
   refusal, and preserves exhaustion at the same interpreter limit. *)
Definition interchangeable {A} (m k : exec A) := forall d s, m d s = k d s.
Definition same_action u v := interchangeable (act u) (act v).
Definition same_slots := Forall2 same_action.

Lemma interchangeable_retains : forall A (m k : exec A), interchangeable m k -> retains m k.
Proof. intros * C d s t v End. rewrite <- (C d s). exact End. Qed.

Lemma interchangeable_ends : forall A (m k : exec A), interchangeable m k ->
  forall s o, ends m s o <-> ends k s o.
Proof.
  intros * Step s o. split;intros [d End];exists d;intros h Ge;
    specialize (End h Ge);[rewrite (Step h s) in End|rewrite (Step h s)];exact End.
Qed.

Lemma interchangeable_chain : forall A B (m k : exec A) (f g : A -> exec B),
  interchangeable m k -> (forall x, interchangeable (f x) (g x)) ->
  interchangeable (chain m f) (chain k g).
Proof.
  intros * Step More d s. unfold chain. rewrite (Step d s).
  destruct (k d s) as [[q x| | |]|];try reflexivity. apply More.
Qed.

Theorem slots_retain : forall us vs, same_slots us vs -> retains_actions us vs.
Proof.
  intros * Pairs. induction Pairs;constructor;[now apply interchangeable_retains|assumption].
Qed.

Definition same_evaluation A (l r : evaluation A) :=
  forall (k k' : list rv -> exec A), (forall rs, interchangeable (k rs) (k' rs)) ->
  interchangeable (l k) (r k').

Theorem align_slots : forall A vs order run, arranged A vs order run ->
  forall us, same_slots us vs -> exists source original,
    arranged A us source original /\ same_slots source order /\ same_evaluation A original run.
Proof.
  intros A vs order run Plan. induction Plan as [|l v r rest run Plan IH];intros us Slots.
  - inversion Slots;subst. exists [],(fun k => k []). split;[constructor|].
    split;[constructor|]. intros k k' K. exact (K []).
  - unfold same_slots in Slots. apply Forall2_app_inv_r in Slots as (a & more & Head & Tail & Eq).
    inversion Tail as [|u w b tail Step Last];subst.
    pose proof (actions_length _ _ (slots_retain _ _ Head)) as Size.
    assert (Remaining : same_slots (a ++ b) (l ++ r)) by now apply Forall2_app.
    destruct (IH _ Remaining) as (source & orig & Schedule & Paired & Runs).
    exists (u::source),(fun k => chain (act u)
      (fun x => orig (fun rs => k (put_result (List.length a) x rs)))).
    split;[exact (choose_argument A a u b source orig Schedule)|]. split;[now constructor|].
    intros k k' K. apply interchangeable_chain;[exact Step|].
    intros x. apply Runs. intros rs. rewrite Size. apply K.
Qed.

Definition total_orders A (m : exec A) us k :=
  forall order run, arranged A us order run -> interchangeable m (run k).

Theorem align_orders : forall A m us k vs (k' : list rv -> exec A), total_orders A m us k ->
  same_slots us vs -> (forall rs, interchangeable (k rs) (k' rs)) ->
  total_orders A m vs k'.
Proof.
  intros * Outer Inner Body order run Plan d s.
  destruct (align_slots _ _ _ _ Plan _ Inner) as (src & original & First & _ & Runs).
  exact (eq_trans (Outer _ _ First d s) (Runs k k' Body d s)).
Qed.

Theorem select_aligned : forall m us k, total_orders rv m us k ->
  forall pick, interchangeable m (selected pick us k).
Proof.
  intros * Correct pick d s.
  destruct (selected_run pick us k s) as (order & run & Plan & Run).
  rewrite Run. exact (Correct _ _ Plan _ _).
Qed.

(* If a raw sequence returned, every slot has a successful witness.
   The witnesses are at potentially different intermediate states. *)
Definition witnessed {A} (m : exec A) := exists d s t v, m d s = Some (Returned t v).
Definition all_witnessed := Forall (fun u => witnessed (act u)).

Lemma sequence_witnesses : forall A us (k : list rv -> exec A),
  witnessed (in_turn false us k) -> all_witnessed us.
Proof.
  intros A us. induction us as [|u us IH];intros k (d & s & t & v & End);[constructor|].
  cbn [in_turn] in End. unfold chain in End.
  destruct (act u d s) as [[q x| | |]|] eqn:Step;try discriminate. constructor.
  - now exists d,s,q,x.
  - apply (IH (fun rs => k (x::rs))). now exists d,q,t,v.
Qed.

Lemma witnessed_valid : forall us, all_witnessed us ->
  Forall (fun u => ~ (forall d s, act u d s = Some Undefined)) us.
Proof.
  intros * Each. induction Each as [|u us (d & s & t & v & End) Tail IH];constructor;[|exact IH].
  intros Invalid. rewrite (Invalid d s) in End. discriminate.
Qed.
