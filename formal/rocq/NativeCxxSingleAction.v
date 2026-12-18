(* An operand that always names the same location can move past a
   call even when the call writes, allocates, throws or fails. This
   concerns evaluation of the argument expressions. Reading a value
   through a returned reference is a separate operation. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition fixed_result u :=
  exists r, forall d s, act u d s = Some (Returned s r).
Fixpoint one_action (us : list operand) : Prop :=
  match us with
  | [] => True
  | u :: rest => (fixed_result u /\ one_action rest) \/ Forall fixed_result rest
  end.

Lemma fixed_list : forall us, Forall fixed_result us -> one_action us.
Proof. intros us H. destruct H; [exact I|right; assumption]. Qed.

Lemma select_action : forall left u right, one_action (left ++ u :: right) ->
  (fixed_result u \/ Forall fixed_result left) /\ one_action (left ++ right).
Proof.
  induction left as [|x left IH]; intros u right H.
  - split; [right; constructor|]. destruct H as [[_ H]|Rest]; [exact H|now apply fixed_list].
  - destruct H as [[X Tail]|Others].
    + destruct (IH _ _ Tail) as [[U|L] R].
      * split; [left; exact U|left; auto].
      * split; [right; now constructor|left; auto].
    + apply Forall_app in Others as [L Us]. inversion Us; subst.
      split; [now left|right; now apply Forall_app].
Qed.

Lemma one_first : forall A left u right,
  (fixed_result u \/ Forall fixed_result left) ->
  forall (k : list rv -> exec A) d s,
  in_turn false (left ++ u :: right) k d s =
    chain (act u) (fun r => in_turn false (left ++ right)
      (fun rs => k (put_result (length left) r rs))) d s.
Proof.
  intros A left. induction left as [|x xs IH]; intros u right H k d s; [reflexivity|].
  cbn [app in_turn]. unfold chain at 1.
  destruct H as [[r Constant]|All].
  - unfold chain at 1. rewrite Constant. unfold chain at 1.
    destruct (act x d s) as [[t a| | |]|]; try reflexivity.
    rewrite (IH u right (or_introl (ex_intro _ r Constant))). unfold chain at 1.
    rewrite Constant. reflexivity.
  - inversion All as [|a rest [r First] Tail]; subst. rewrite First.
    rewrite (IH _ _ (or_intror Tail)). unfold chain at 1 2.
    destruct (act u d s) as [[t b| | |]|]; try reflexivity.
    unfold chain at 1. rewrite First. reflexivity.
Qed.

Theorem single_action_order : forall A us order run,
  arranged A us order run -> one_action us -> forall k d s,
  run k d s = in_turn false us k d s.
Proof.
  intros A us order run Plan. induction Plan as [|left u right rest run P IH];
    intros H k d s; [reflexivity|].
  destruct (select_action left u right H) as [Choice Tail].
  rewrite (one_first A _ _ _ Choice). unfold chain at 1 2.
  destruct (act u d s) as [[t b| | |]|]; try reflexivity. now apply IH.
Qed.

Lemma turn_agrees : forall A us (k k' : list rv -> exec A) d s,
  (forall rs t, length rs = length us -> k rs d t = k' rs d t) ->
  in_turn false us k d s = in_turn false us k' d s.
Proof.
  intros A us. induction us as [|u us IH]; intros k k' d s Same; [now apply Same|].
  cbn [in_turn]. unfold chain at 1 2. destruct (act u d s) as [[t r| | |]|]; try reflexivity.
  apply IH. intros rs w Len. apply Same. cbn. now rewrite Len.
Qed.

Theorem no_trials_order : forall A us order run,
  arranged A us order run -> one_action us ->
  all_spent us = [] -> trials false us = [] ->
  forall platform (k : list rv -> exec A) d s,
  run k d s = operands platform false us k d s.
Proof.
  intros A us order run Plan One Free Trials platform k d s.
  rewrite (single_action_order _ _ _ _ Plan One). unfold operands.
  destruct (interfere us); [|reflexivity]. unfold among, tried. rewrite Free, Trials.
  destruct (turn platform (next s)); apply turn_agrees; intros rs t Len;
    now rewrite (spread_applies _ _ _ _ (eq_sym Len)).
Qed.
