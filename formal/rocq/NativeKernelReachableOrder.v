(* Replace the evaluation of every seven-operand group of check_under
   by an arbitrary evaluator. It has to follow an argument order only at
   a recorded premise site whose source call ends in a result or an
   exception. Elsewhere it is unconstrained.

   To follow an order is to evaluate the operands one after the other from
   the state the machine begins the group in: the machine moves the counter
   on once before the first operand. The machine's own evaluation of the
   group is such an evaluator, and so is a selected order begun there. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder
  NativeCxxOperandProducts NativeCxxOperandSelection NativeKernelProgram NativeKernelGuardSelection
  NativeKernelReachableOrderSites.
From CppL Require NativeCxxOrderBridge.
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
  exists order run, arranged rv us order run /\
    forall d, ev us k d s = run k d (State (memory s) (S (next s))).

(* The machine's own evaluation of the group follows an order. *)
Lemma machine_follows : forall E, follows_order E (@among rv E false).
Proof.
  intros E us k s (f & env & kd & M & n & _ & Site) _.
  exact (NativeCxxOrderBridge.machine_arranged rv E us k s (site_free _ _ _ _ _ _ _ _ Site)).
Qed.

(* A selected order, begun where the machine begins the group. *)
Definition begun_selection (pick : selection) : probe :=
  fun us k d s => selected pick us k d (State (memory s) (S (next s))).

Lemma selected_follows : forall E pick, follows_order E (begun_selection pick).
Proof.
  intros E pick us k s _ _.
  destruct (selected_run pick us k (State (memory s) (S (next s)))) as (order & run & Plan & Same).
  exists order, run. split; [exact Plan|]. intros d. exact (Same d).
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
  pose proof (attainable_list M n X us Safe) as Each.
  assert (Source : wp (among E false us k) Q F (State M n)).
  { apply wp_each_order.
    - unfold free. rewrite Spent. reflexivity.
    - exact (contracts_safe _ _ _ _ _ F Each Spent Fail).
    - intros gs Gs. pose proof (contracts_results _ _ _ _ _ _ Each Spent Gs) as R.
      exact (feed_values M n X us _ Next (map fst gs) R (total gs + S n) ltac:(lia)). }
  destruct (Follows us k (State M n) Reached) as (order & run & Plan & Same).
  { destruct Source as [o [Done Post]]. exists o. split;[exact Done|].
    destruct o;try contradiction;exact I. }
  cbn [memory next] in Same.
  assert (Ordered : wp (run k) Q F (State M (S n))).
  { apply (ordered_arguments rv us order run Plan M n X _ Each (S n) k Q F).
    - lia.
    - intros j rs Le R. exact (feed_values M n X us _ Next rs R j ltac:(lia)).
    - intros j e Le Bad. apply Fail; [lia|exact Bad]. }
  destruct Ordered as [o [[h Done] Post]].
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
  cbn [memory next] in Same.
  pose proof (site_orders _ _ _ _ _ _ _ _ Site order run Plan o) as Orders.
  split.
  - intros [h Done]. apply (proj2 Orders). exists h. intros d Ge.
    rewrite <- Same. now apply Done.
  - intros Run. destruct (proj1 Orders Run) as [h Done]. exists h. intros d Ge.
    rewrite Same. now apply Done.
Qed.

(* The machine's evaluation of the group and a selected order begun where
   the machine begins have the same outcomes at a reached site. *)
Corollary selection_outcomes : forall E pick us k s,
  premise_reached E us k s ->
  (exists o, ends (among E false us k) s o /\ defined_exit o) ->
  forall o, ends (begun_selection pick us k) s o <-> ends (among E false us k) s o.
Proof.
  intros E pick us k s Reached Ends o.
  exact (probe_outcomes E (begun_selection pick) us k s (selected_follows E pick) Reached Ends o).
Qed.
