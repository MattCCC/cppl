From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations.
From CppL Require Import NativeKernelMaskedOperand.
From CppL Require Import NativeKernelTwoEvaluations NativeKernelSpendingTrials.
From CppL Require Import NativeKernelMaskedExact NativeKernelSpendingOrders NativeCxxOrderBridge.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* A member name followed by an action. The pair moves the counter on
   first, then runs its operands in the order the platform takes. *)
Lemma member_source : forall A E u v,
  kind u = Name -> spent u = [] -> kind v = Action -> spent v = [] ->
  forall (k : list rv -> exec A) s, exists order run, arranged A [u;v] order run /\
    forall d, operands E false [u;v] k d s = run k d (State (memory s) (S (next s))).
Proof.
  intros * L X R Y k s.
  assert (NoneSpent : all_spent [u;v] = []).
  { cbn [all_spent]. rewrite X,Y. reflexivity. }
  assert (Inter : interfere [u;v] = true).
  { unfold interfere. cbn [concerned changing]. rewrite ?L,?X,?R,?Y. reflexivity. }
  destruct (operands_arranged A E [u;v] k s NoneSpent) as (order & run & Plan & Same).
  exists order, run. split; [exact Plan|]. intros d. rewrite (Same d). unfold begun. now rewrite Inter.
Qed.

Theorem member_orders : forall A E u v s x Q X,
  kind u = Name -> spent u = [] -> kind v = Action -> spent v = [] ->
  let s' := State (memory s) (S (next s)) in
  ends (act u) s' (Returned s' x) -> wp (act v) Q X s' ->
  (forall t y, Q t y -> ends (act u) t (Returned t x)) ->
  @same_depth_orders A E [u;v] s.
Proof.
  intros * L P R S s' [i Read] [[t y|t e| |] [[j End] Post]] Stable;try contradiction.
  all: assert (Start : (if free false [u;v] then begun [u;v] s else s) = s')
    by (rewrite (proj2 (free_unspent [u;v]) ltac:(cbn [all_spent]; rewrite P,S; reflexivity));
        unfold begun, interfere; cbn [concerned changing]; rewrite ?L,?P,?R,?S; reflexivity).
  - destruct (Stable t y Post) as [b After]. exists (i+j+b).
    intros d D order run Plan k. destruct (member_source A E u v L P R S k s) as (order0 & run0 & Plan0 & Same).
    rewrite (Same d), Start.
    specialize (Read d ltac:(lia)). specialize (End d ltac:(lia)). specialize (After d ltac:(lia)).
    destruct (two_runs _ _ _ _ _ Plan0 k) as [->| ->]; destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];
      unfold s' in *; unfold chain; now rewrite ?Read,?End,?After.
  - exists (i+j). intros d D order run Plan k.
    destruct (member_source A E u v L P R S k s) as (order0 & run0 & Plan0 & Same).
    rewrite (Same d), Start.
    specialize (Read d ltac:(lia)). specialize (End d ltac:(lia)).
    destruct (two_runs _ _ _ _ _ Plan0 k) as [->| ->]; destruct (two_runs _ _ _ _ _ Plan k) as [->| ->];
      unfold s' in *; unfold chain; now rewrite ?Read,?End.
Qed.
