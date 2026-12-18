(* Any derivation of an argument order can be chosen by positions.
   No decidable equality of expressions or functions is needed, even
   for repeated operands. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Inductive cut : list operand -> Type :=
| found (left : list operand) (u : operand) (right : list operand) : cut (left ++ u :: right)
| missing (us : list operand) : cut us.

Definition advance_cut x us (c : cut us) : cut (x :: us) :=
  match c with
  | found lefts u rights => found (x :: lefts) u rights
  | missing xs => missing (x :: xs)
  end.

Fixpoint cut_at (i : nat) (us : list operand) : cut us :=
  match us with
  | [] => missing []
  | x :: xs =>
    match i with
    | O => found [] x xs
    | S j => advance_cut x xs (cut_at j xs)
    end
  end.

Lemma cut_correct : forall left u right,
  cut_at (length left) (left ++ u :: right) = found left u right.
Proof.
  induction left as [|x left IH]; intros u right; [reflexivity|].
  cbn [length app cut_at]. rewrite IH. reflexivity.
Qed.

Definition pick_position (i : nat) (rest : selection) : selection.
Proof.
  intros us s. destruct (cut_at i us) as [pre u post|xs].
  - destruct (rest (pre ++ post) s) as [run Plan].
    refine (exist _ (fun k => chain (act u)
      (fun r => run (fun rs => k (put_result (length pre) r rs)))) _).
    destruct Plan as [order P]. exists (u :: order). exact (choose_argument rv pre u post _ _ P).
  - exact (left_to_right xs s).
Defined.

Theorem every_selection : forall us order run,
  arranged rv us order run -> exists pick : selection, forall s, proj1_sig (pick us s) = run.
Proof.
  intros us order run Plan. induction Plan as [|pre u post order run H [tail IH]].
  - exists left_to_right. reflexivity.
  - exists (pick_position (length pre) tail). intros s. unfold pick_position. rewrite cut_correct.
    specialize (IH s). destruct (tail (pre ++ post) s) as [k Ready].
    cbn [proj1_sig] in IH. subst k. reflexivity.
Qed.
