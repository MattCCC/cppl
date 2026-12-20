From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* The next choice is made after, and can depend on, the last return.
   Position zero is the first remaining operand. The final position
   also covers larger indices, so a policy always chooses an operand. *)
Definition next_pick := list rv -> state -> operand -> list operand -> nat.

Fixpoint take_operand (i : nat) (head : operand) (rest : list operand)
    : list operand * operand * list operand :=
  match i,rest with
  | S k,x::xs =>
      let '(lefts,chosen,rights) := take_operand k x xs in (head::lefts,chosen,rights)
  | _,_ => ([],head,rest)
  end.

Theorem take_operand_split : forall i head rest ls u rs,
  take_operand i head rest = (ls,u,rs) ->
  head::rest = ls ++ u::rs /\ length ls = Nat.min i (length rest).
Proof.
  induction i as [|i IH];intros head [|x xs] ls u rs Step;
    try solve [cbn [take_operand] in Step;injection Step as <- <- <-;split;reflexivity].
  cbn [take_operand] in Step.
  destruct (take_operand i x xs) as [[prev chosen] more] eqn:Pick.
  injection Step as <- <- <-.
  destruct (IH x xs _ _ _ Pick) as [Split Position].
  cbn [app length]. split;[now f_equal|now rewrite Position].
Qed.

Theorem take_operand_length : forall i head rest ls u rs,
  take_operand i head rest = (ls,u,rs) -> length (ls ++ rs) = length rest.
Proof.
  intros * Step. pose proof (proj1 (take_operand_split _ _ _ _ _ _ Step)) as Cut.
  apply (f_equal (@length operand)) in Cut. rewrite length_app in Cut |- *.
  cbn [length] in Cut. lia.
Qed.

Theorem take_at_position : forall ls u rs head rest,
  head::rest = ls ++ u::rs -> take_operand (length ls) head rest = (ls,u,rs).
Proof.
  induction ls as [|x ls IH];intros u rs head rest Eq.
  - injection Eq as -> ->. reflexivity.
  - destruct rest as [|y ys].
    + injection Eq as _ Bad. destruct ls;discriminate.
    + injection Eq as -> Tail. cbn [length take_operand].
      now rewrite (IH u rs y ys Tail).
Qed.

Theorem position_unique : forall i (head : operand) rest ls u rs ls' u' rs',
  head::rest = ls ++ u::rs -> head::rest = ls' ++ u'::rs' ->
  length ls = i -> length ls' = i -> ls = ls' /\ u = u' /\ rs = rs'.
Proof.
  intros * Left Right A B.
  pose proof (take_at_position _ _ _ _ _ Left) as One.
  pose proof (take_at_position _ _ _ _ _ Right) as Two.
  rewrite A in One. rewrite B,One in Two. now injection Two as -> -> ->.
Qed.

Theorem operand_members : forall i head rest ls u rs,
  take_operand i head rest = (ls,u,rs) ->
  Permutation (head::rest) (u::ls ++ rs).
Proof.
  intros * Pick. rewrite (proj1 (take_operand_split _ _ _ _ _ _ Pick)).
  symmetry. apply Permutation_middle.
Qed.
