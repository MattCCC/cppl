From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
From CppL Require Import NativeKernelMaskedOperand.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelSpendingTrials.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Lemma masked_pair_exact : forall A E u v name s a N r y,
  (kind u = Name \/ kind u = Action) -> kind v = Name ->
  spent u = [] -> spent v = [name] ->
  reads_now name s (RLoc a) -> without [a] (memory s) = Some N ->
  reads_now (act u) (State N (next s)) r -> readable N r = true ->
  reads_now (act u) s r -> reads_now (act v) s y ->
  forall (k : list rv -> exec A) d, operands E false [u;v] k d s = k [r;y] d s.
Proof.
  intros * One Two P T Addr Mask Trial Whole L R k d.
  destruct (mask_pair _ _ _ One Two P T) as [Inter Tests].
  assert (Read : reads_now (match kind u with Action => watched u | _ => act u end) s r).
  { destruct One as [H|H];rewrite H;[exact L|now apply watched_read]. }
  assert (Plain : forall check, in_turn check [u;v] (spread [u;v] k) d s = k [r;y] d s).
  { intros [|];cbn [in_turn];rewrite ?Two;unfold chain;
      [rewrite (Read d),R|rewrite L,R];reflexivity. }
  assert (F : free false [u;v] = false).
  { unfold free. cbn [all_spent joined]. rewrite P,T. reflexivity. }
  unfold operands,among. rewrite Inter,F,Tests. cbv beta iota. unfold tried.
  destruct (turn E (next s)) as [|[|b]].
  - cbn [nth_error attempt]. rewrite (masked_read _ _ _ _ _ _ P Addr Mask Trial Whole d).
    apply Plain.
  - apply Plain.
  - destruct b;apply Plain.
Qed.

Lemma simple_pair_exact : forall A u v s x y,
  reads_now (act u) s x -> reads_now (act v) s y ->
  forall order run, arranged A [u;v] order run ->
  forall k d, run k d s = k [x;y] d s.
Proof.
  intros * L R order run Plan k d.
  destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];unfold chain;
    [rewrite L,R|rewrite R,L];reflexivity.
Qed.

Definition replay_operand u m := Operand (kind u) m (spent u).
