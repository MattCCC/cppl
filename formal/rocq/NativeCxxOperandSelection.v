(* A choice can depend on the incoming store and allocation counter.
   It is made before evaluating the first argument and cannot inspect
   the depth used to interpret the program. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition selection := forall (us : list operand) (s : state),
  { run : evaluation rv | exists order, arranged rv us order run }.

Definition left_to_right : selection :=
  fun us _ => exist _ (in_turn false us) (ex_intro _ us (source_order rv us)).

Definition selected (pick : selection) (us : list operand) (k : list rv -> exec rv) : exec rv :=
  fun d s => proj1_sig (pick us s) k d s.

Lemma selected_run : forall pick us k s,
  exists order run, arranged rv us order run /\
    forall d, selected pick us k d s = run k d s.
Proof.
  intros pick us k s. unfold selected. destruct (pick us s) as [run [order Plan]].
  exists order, run. auto.
Qed.

Lemma wp_selected : forall pick us k Q E s,
  all_orders us k Q E s -> wp (selected pick us k) Q E s.
Proof.
  intros pick us k Q E s All.
  destruct (selected_run pick us k s) as (order & run & Plan & R).
  destruct (proj2 (All order (arrangement_permutation _ _ _ _ Plan)) run Plan) as [o [[d End] Ok]].
  exists o. split; [|exact Ok]. exists d. intros j Le. rewrite R. now apply End.
Qed.

Theorem choose_arguments : forall M n X pick us k Q E,
  Forall (fun u => argument_contract M n X u (fun _ => True)) us ->
  all_spent us = [] ->
  feed M n X us (fun rs => forall j, n <= j -> wp (k rs) Q E (State M j)) ->
  (forall j e, n <= j -> X e -> E (State M j) e) ->
  wp (selected pick us k) Q E (State M n).
Proof.
  intros M n X pick us k Q E Safe Spent Next Fail.
  apply wp_selected.
  exact (proj2 (products M n X rv plain_platform us k Q E Safe Spent Next Fail)).
Qed.
