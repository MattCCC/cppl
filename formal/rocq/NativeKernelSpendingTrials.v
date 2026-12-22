From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder.
From CppL Require Import NativeKernelMaskedOperand.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma two_trials : forall u v name,
  kind u = Action -> kind v = Action -> spent u = [] -> spent v = [name] ->
  interfere [u;v] = true /\ trials false [u;v] = [([name],u);([],v)] /\
  all_spent [u;v] = [name].
Proof.
  intros * One Two P Q. unfold interfere,trials.
  cbn [concerned changing trials_after all_spent]. rewrite One,Two,P,Q. repeat split.
Qed.

Lemma watched_spend : forall u name s a N d t y, spent u = [name] ->
  act u d s = Some (Returned t y) -> reads_now name t (RLoc a) ->
  without [a] (memory s) = Some N -> without [a] (memory t) = Some N ->
  watched u d s = Some (Returned t y).
Proof.
  intros * Spent Run Read Before After. unfold watched. rewrite Spent.
  cbv beta iota zeta delta [chain store_now places_named NativeCxxMachine.ret]. rewrite Run.
  cbv beta iota zeta. rewrite Read. cbv beta iota zeta delta [steady].
  rewrite Before,After,(proj2 (heap_same_iff _ _) eq_refl). reflexivity.
Qed.

Lemma watched_failure : forall u d s t e, act u d s = Some (Raised t e) ->
  watched u d s = Some (Raised t e).
Proof. intros * Fail. unfold watched. cbv beta iota zeta delta [chain store_now]. now rewrite Fail. Qed.


Lemma tried_spend : forall A E u v name s a N r d (k : exec A),
  spent u = [] -> spent v = [name] ->
  reads_now name s (RLoc a) -> without [a] (memory s) = Some N ->
  reads_now (act u) (State N (next s)) r -> readable N r = true ->
  (exists t y, watched v d s = Some (Returned t y)) ->
  tried E [([name],u);([],v)] k d s = k d s.
Proof.
  intros * U V Addr Mask Read Whole [t [y Done]].
  unfold tried. destruct (turn E (next s)) as [|[|b]].
  - cbn [nth_error attempt]. rewrite (masked_read _ _ _ _ _ _ U Addr Mask Read Whole d).
    reflexivity.
  - cbn [nth_error attempt]. rewrite V. cbv beta iota zeta delta [alone chain].
    now rewrite Done.
  - destruct b;reflexivity.
Qed.

Lemma tried_failure : forall A E u v name s a N r d (k : exec A) t e,
  spent u = [] -> spent v = [name] ->
  reads_now name s (RLoc a) -> without [a] (memory s) = Some N ->
  reads_now (act u) (State N (next s)) r -> readable N r = true ->
  watched v d s = Some (Raised t e) -> k d s = Some (Raised t e) ->
  tried E [([name],u);([],v)] k d s = Some (Raised t e).
Proof.
  intros * U V Addr Mask Read Whole Done Fail.
  unfold tried. destruct (turn E (next s)) as [|[|b]].
  - cbn [nth_error attempt]. rewrite (masked_read _ _ _ _ _ _ U Addr Mask Read Whole d).
    exact Fail.
  - cbn [nth_error attempt]. rewrite V. cbv beta iota zeta delta [alone chain].
    now rewrite Done.
  - destruct b;exact Fail.
Qed.

Section Pair.
Context (A : Type) (E : platform) (u v : operand) (name : exec rv)
  (s : state) (a : place) (N : heap) (x : rv).
Hypothesis First : kind u = Action.
Hypothesis Second : kind v = Action.
Hypothesis Empty : spent u = [].
Hypothesis Spent : spent v = [name].
Hypothesis Addr : reads_now name s (RLoc a).
Hypothesis Mask : without [a] (memory s) = Some N.
Hypothesis Trial : reads_now (act u) (State N (next s)) x.
Hypothesis Whole : readable N x = true.
Hypothesis Normal : reads_now (act u) s x.

Theorem spending_return : forall d t y,
  act v d s = Some (Returned t y) -> reads_now name t (RLoc a) ->
  without [a] (memory t) = Some N ->
  forall k : list rv -> exec A, operands E false [u;v] k d s = k [x;y] d t.
Proof.
  intros * Run Ref Post k.
  destruct (two_trials _ _ _ First Second Empty Spent) as [I [Tr All]].
  pose proof (watched_spend _ _ _ _ _ _ _ _ Spent Run Ref Mask Post) as W.
  unfold operands,among,free. rewrite I,Tr,All. cbv beta iota.
  rewrite (tried_spend _ _ _ _ _ _ _ _ _ _ _ Empty Spent Addr Mask Trial Whole
    (ex_intro _ t (ex_intro _ y W))).
  cbn [in_turn]. rewrite First,Second. unfold chain at 1.
  rewrite (watched_read _ _ _ Empty Normal d). cbv beta iota zeta.
  unfold chain at 1. now rewrite W.
Qed.

Theorem spending_failure : forall d t e,
  act v d s = Some (Raised t e) ->
  forall k : list rv -> exec A, operands E false [u;v] k d s = Some (Raised t e).
Proof.
  intros * Run k.
  destruct (two_trials _ _ _ First Second Empty Spent) as [I [Tr All]].
  pose proof (watched_failure _ _ _ _ _ Run) as W.
  unfold operands,among,free. rewrite I,Tr,All. cbv beta iota.
  refine (tried_failure A E u v name s a N x d _ t e Empty Spent Addr Mask Trial Whole W _).
  cbn [in_turn]. rewrite First,Second. unfold chain at 1.
  rewrite (watched_read _ _ _ Empty Normal d). cbv beta iota zeta.
  unfold chain at 1. now rewrite W.
Qed.
End Pair.
