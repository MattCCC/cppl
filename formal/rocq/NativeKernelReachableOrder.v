(* Replace the evaluation of every seven-operand group of check_under
   by an arbitrary evaluator. It has to follow an argument order only at
   a recorded premise site whose source call ends in a result or an
   exception. Elsewhere it is unconstrained. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder
  NativeCxxOperandProducts NativeCxxOperandSelection NativeKernelProgram NativeKernelGuardSelection
  NativeKernelReachableOrderSites.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition probe := list operand -> (list rv -> exec rv) -> exec rv.

Definition probed_group (ev : probe) (E : platform) (fixed : bool) (us : list operand)
    (k : list rv -> exec rv) : exec rv :=
  match fixed, us with
  | false, [_; _; _; _; _; _; _] => ev us k
  | _, _ => among E fixed us k
  end.

Definition probed_guard (ev : probe) := execution_of_guard (probed_group ev).

Lemma selected_probe : forall pick, probed_guard (selected pick) = reordered_guard pick.
Proof. reflexivity. Qed.

Definition defined_exit (o : outcome state rv) :=
  match o with Returned _ _ | Raised _ _ => True | Undefined | Terminated => False end.

Definition follows_order E (ev : probe) :=
  forall us k s, premise_reached E us k s ->
  (exists o, ends (among E false us k) s o /\ defined_exit o) ->
  exists order run, arranged rv us order run /\ forall d, ev us k d s = run k d s.

Lemma selected_follows : forall E pick, follows_order E (selected pick).
Proof.
  intros E pick us k s _ _. destruct (selected_run pick us k s) as (order & run & Plan & Same).
  now exists order,run.
Qed.

(* The operand contracts give the source group and every order. The
   site conditions are a separate obligation at each use. *)
Theorem probe_arguments : forall E (ev : probe) M n X us k Q F,
  follows_order E ev -> premise_reached E us k (State M n) ->
  Forall (fun u => argument_contract M n X u (fun _ => True)) us ->
  all_spent us = [] ->
  feed M n X us (fun rs => forall j, n <= j -> wp (k rs) Q F (State M j)) ->
  (forall j e, n <= j -> X e -> F (State M j) e) ->
  wp (ev us k) Q F (State M n).
Proof.
  intros * Follows Reached Safe Spent Next Fail.
  assert (Source : wp (among E false us k) Q F (State M n)).
  { unfold among. rewrite Spent. apply wp_tried.
    - exact (trial_contracts _ _ _ _ _ (attainable_list _ _ _ _ Safe) Spent F Fail false).
    - exact (choose_arguments M n X left_to_right us k Q F Safe Spent Next Fail). }
  destruct (Follows us k (State M n) Reached) as (order & run & Plan & Same).
  { destruct Source as [o [Done Post]]. exists o. split;[exact Done|].
    destruct o;try contradiction;exact I. }
  destruct (proj2 (proj2 (products M n X rv E us k Q F Safe Spent Next Fail) order
    (arrangement_permutation _ _ _ _ Plan)) run Plan) as [o [[h Done] Post]].
  exists o. split;[|exact Post]. exists h. intros d Ge. rewrite Same. now apply Done.
Qed.

(* At a reached site the evaluator and the source group have the same
   outcomes, including undefined behavior and termination. *)
Theorem probe_outcomes : forall E (ev : probe) us k s,
  follows_order E ev -> premise_reached E us k s ->
  (exists o, ends (among E false us k) s o /\ defined_exit o) ->
  forall o, ends (ev us k) s o <-> ends (among E false us k) s o.
Proof.
  intros * Follows Reached Ends o.
  destruct (Follows us k s Reached Ends) as (order & run & Plan & Same).
  destruct Reached as (f & env & kd & M & n & -> & Site).
  rewrite (site_orders _ _ _ _ _ _ _ _ Site order run Plan o).
  split;intros [h Done];exists h;intros d Ge;[rewrite <- Same|rewrite Same];now apply Done.
Qed.
