From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
From CppL Require Import NativeKernelMaskedOperand.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelSpendingTrials.
From CppL Require Import NativeKernelSpendingOrders.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Every operand trial sees all the neighbouring moves at once. *)
Definition addresses_now ms s ps :=
  forall d, places_named ms d s = Some (Returned s ps).

Lemma two_addresses : forall f g s a b,
  reads_now f s (RLoc a) -> reads_now g s (RLoc b) ->
  addresses_now [f;g] s [a;b].
Proof.
  intros * One Two d.
  cbv beta iota zeta delta [chain places_named NativeCxxMachine.ret].
  rewrite One. cbv beta iota zeta. now rewrite Two.
Qed.

Lemma joined_empty : forall A (l : list A), joined l [] = l.
Proof. intros A l. induction l;[reflexivity|cbn;now rewrite IHl]. Qed.

Lemma moves_trials : forall u v m ms,
  kind u = Action -> kind v = Action -> spent u = [] -> spent v = m::ms ->
  interfere [u;v] = true /\ trials false [u;v] = [(m::ms,u);([],v)] /\
  all_spent [u;v] = m::ms.
Proof.
  intros * One Two P Q. unfold interfere,trials.
  cbn [concerned changing trials_after all_spent]. rewrite One,Two,P,Q.
  rewrite !joined_empty. repeat split.
Qed.

Lemma watched_changes : forall u s ps N d t y,
  act u d s = Some (Returned t y) -> addresses_now (spent u) t ps ->
  without ps (memory s) = Some N -> without ps (memory t) = Some N ->
  watched u d s = Some (Returned t y).
Proof.
  intros * Run Names Before After. unfold watched.
  cbv beta iota zeta delta [chain store_now NativeCxxMachine.ret]. rewrite Run.
  cbv beta iota zeta. rewrite Names. cbv beta iota zeta delta [steady].
  rewrite Before,After,(proj2 (heap_same_iff _ _) eq_refl). reflexivity.
Qed.

Lemma masked_changes : forall u m ms s ps N r,
  spent u = [] -> addresses_now (m::ms) s ps -> without ps (memory s) = Some N ->
  reads_now (act u) (State N (next s)) r -> readable N r = true ->
  forall d, alone (m::ms) u d s = Some (Returned (State N (next s)) tt).
Proof.
  intros * Empty Names Mask Now Read d.
  cbv beta iota zeta delta [alone chain NativeCxxMachine.ret].
  rewrite Names. cbv beta iota zeta delta [take_away]. rewrite Mask.
  cbv beta iota zeta. rewrite (watched_read _ _ _ Empty Now d).
  cbv beta iota zeta delta [read_whole memory]. rewrite Read. reflexivity.
Qed.

Section Neighbours.
Context (A : Type) (E : platform) (u v : operand) (m : exec rv) (ms : list (exec rv))
  (s : state) (ps : list place) (N : heap) (x : rv).
Hypothesis First : kind u = Action.
Hypothesis Second : kind v = Action.
Hypothesis Empty : spent u = [].
Hypothesis Spent : spent v = m::ms.
Hypothesis Names : addresses_now (m::ms) s ps.
Hypothesis Mask : without ps (memory s) = Some N.
Hypothesis Trial : reads_now (act u) (State N (next s)) x.
Hypothesis Whole : readable N x = true.
Hypothesis Normal : reads_now (act u) s x.

Lemma try_changes : forall d (k : exec A) t y,
  watched v d s = Some (Returned t y) ->
  tried E [(m::ms,u);([],v)] k d s = k d s.
Proof.
  intros * Done. unfold tried. destruct (turn E (next s)) as [|[|b]].
  - cbn [nth_error attempt]. rewrite (masked_changes _ _ _ _ _ _ _ Empty Names Mask Trial Whole d).
    reflexivity.
  - cbn [nth_error attempt]. rewrite Spent. cbv beta iota zeta delta [alone chain].
    now rewrite Done.
  - destruct b;reflexivity.
Qed.

Lemma try_abrupt : forall d (k : exec A) t e,
  watched v d s = Some (Raised t e) -> k d s = Some (Raised t e) ->
  tried E [(m::ms,u);([],v)] k d s = Some (Raised t e).
Proof.
  intros * Done Fail. unfold tried. destruct (turn E (next s)) as [|[|b]].
  - cbn [nth_error attempt]. rewrite (masked_changes _ _ _ _ _ _ _ Empty Names Mask Trial Whole d).
    exact Fail.
  - cbn [nth_error attempt]. rewrite Spent. cbv beta iota zeta delta [alone chain].
    now rewrite Done.
  - destruct b;exact Fail.
Qed.

Theorem changes_return : forall d t y,
  act v d s = Some (Returned t y) -> addresses_now (spent v) t ps ->
  without ps (memory t) = Some N ->
  forall k : list rv -> exec A, operands E false [u;v] k d s = k [x;y] d t.
Proof.
  intros * Run Ref Post k.
  destruct (moves_trials _ _ _ _ First Second Empty Spent) as [I [Tr All]].
  pose proof (watched_changes _ _ _ _ _ _ _ Run Ref Mask Post) as W.
  unfold operands,among,free. rewrite I,Tr,All. cbv beta iota zeta.
  rewrite (try_changes d _ t y W).
  cbn [in_turn]. rewrite First,Second. unfold chain at 1.
  rewrite (watched_read _ _ _ Empty Normal d). cbv beta iota zeta.
  unfold chain at 1. now rewrite W.
Qed.

Theorem changes_failure : forall d t e,
  act v d s = Some (Raised t e) ->
  forall k : list rv -> exec A, operands E false [u;v] k d s = Some (Raised t e).
Proof.
  intros * Run k.
  destruct (moves_trials _ _ _ _ First Second Empty Spent) as [I [Tr All]].
  pose proof (watched_failure _ _ _ _ _ Run) as W.
  unfold operands,among,free. rewrite I,Tr,All. cbv beta iota zeta.
  refine (try_abrupt d _ t e W _).
  cbn [in_turn]. rewrite First,Second. unfold chain at 1.
  rewrite (watched_read _ _ _ Empty Normal d). cbv beta iota zeta.
  unfold chain at 1. now rewrite W.
Qed.
End Neighbours.
