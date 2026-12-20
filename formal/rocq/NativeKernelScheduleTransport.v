From Stdlib Require Import List String Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxOperandSelection.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The hypothesis is one-sided: a source success forces the same
   success with exactly the same state and depth. *)
Definition retains {A} (m m' : exec A) :=
  forall d s t v, m d s = Some (Returned t v) -> m' d s = Some (Returned t v).

Lemma retains_refl : forall A (m : exec A), retains m m.
Proof. intros A m d s t v H. exact H. Qed.

Lemma retains_trans : forall A (m h k : exec A), retains m h -> retains h k -> retains m k.
Proof. intros A m h k L R d s t v End. exact (R _ _ _ _ (L _ _ _ _ End)). Qed.

Lemma retains_chain : forall A B (m m' : exec A) (f f' : A -> exec B),
  retains m m' -> (forall x, retains (f x) (f' x)) -> retains (chain m f) (chain m' f').
Proof.
  intros * Step Body d s t v End. unfold chain in End |- *.
  destruct (m d s) as [[q x| | |]|] eqn:First;try discriminate.
  rewrite (Step _ _ _ _ First). exact (Body x d q t v End).
Qed.

Lemma retains_ends : forall A (m m' : exec A) s t v, retains m m' ->
  ends m s (Returned t v) -> ends m' s (Returned t v).
Proof. intros * Step [d End]. exists d. intros h Ge. exact (Step _ _ _ _ (End h Ge)). Qed.

Definition retains_action (u u' : operand) := retains (act u) (act u').
Definition retains_actions := Forall2 retains_action.

Lemma actions_refl : forall us, retains_actions us us.
Proof. induction us;constructor;[apply retains_refl|assumption]. Qed.

Lemma actions_length : forall us vs, retains_actions us vs -> List.length us = List.length vs.
Proof. intros * Match. induction Match;cbn;congruence. Qed.

Lemma action_position : forall us left v right,
  retains_actions us (left ++ v::right) ->
  exists before u after, us = before ++ u::after /\
    List.length before = List.length left /\ retains_action u v /\
    retains_actions (before ++ after) (left ++ right).
Proof.
  intros us left v right Match. unfold retains_actions in Match.
  apply Forall2_app_inv_r in Match as (before & rest & L & R & Eq).
  inversion R as [|u w after tail Step Rest];subst.
  exists before,u,after. split;[reflexivity|]. split;[exact (actions_length _ _ L)|].
  split;[exact Step|]. now apply Forall2_app.
Qed.

Definition retains_run A (run run' : evaluation A) :=
  forall k k', (forall rs, retains (k rs) (k' rs)) -> retains (run k) (run' k').

(* Pull the selected slot back through the ordered list of pairs. Picking
   by index handles repeated operands without an injectivity premise. *)
Theorem transport_arrangement : forall A vs order run, arranged A vs order run ->
  forall us, retains_actions us vs ->
    exists src original, arranged A us src original /\ retains_actions src order /\
      retains_run A original run.
Proof.
  intros A vs order run Plan. induction Plan as [|left v right rest run Plan IH];intros us Match.
  - inversion Match;subst. exists [],(fun k => k []). split;[constructor|].
    split;[constructor|]. intros k k' K. exact (K []).
  - destruct (action_position us left v right Match) as
      (before & u & after & -> & Size & Step & Others).
    destruct (IH _ Others) as (src & original & Schedule & Paired & Runs).
    exists (u::src), (fun k => chain (act u)
      (fun r => original (fun rs => k (put_result (List.length before) r rs)))).
    split;[exact (choose_argument A before u after src original Schedule)|].
    split;[now constructor|]. intros k k' K. apply retains_chain;[exact Step|].
    intros r. apply Runs. intros rs. rewrite Size. apply K.
Qed.

Theorem retains_in_turn : forall A us vs, retains_actions us vs ->
  forall (k k' : list rv -> exec A), (forall rs, retains (k rs) (k' rs)) ->
  retains (in_turn false us k) (in_turn false vs k').
Proof.
  intros A us vs Match. induction Match as [|u v us vs Step Rest IH];intros k k' K.
  - exact (K []).
  - cbn [in_turn]. apply retains_chain;[exact Step|]. intros r. apply IH. intros rs. apply K.
Qed.

Definition each_schedule A (m : exec A) us k :=
  forall order run, arranged A us order run -> retains m (run k).

Theorem schedules_compose : forall A m us k vs (k' : list rv -> exec A), each_schedule A m us k ->
  retains_actions us vs -> (forall rs, retains (k rs) (k' rs)) ->
  each_schedule A m vs k'.
Proof.
  intros * Outer Inner Body order run Plan.
  destruct (transport_arrangement _ _ _ _ Plan _ Inner) as (src & original & First & _ & Runs).
  exact (retains_trans _ _ _ _ (Outer _ _ First) (Runs k k' Body)).
Qed.

Theorem select_schedule : forall m us k, each_schedule rv m us k ->
  forall pick, retains m (selected pick us k).
Proof.
  intros * Correct pick d s t v End.
  destruct (selected_run pick us k s) as (order & run & Plan & Run).
  rewrite Run. exact (Correct _ _ Plan _ _ _ _ End).
Qed.
