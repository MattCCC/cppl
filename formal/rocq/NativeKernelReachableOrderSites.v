(* The recursive premise calls of check_under as they are met during a
   run. A site records its environment, the heap, the freshness bound and
   the exact operand group. No result of the source call is assumed. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations
  NativeCxxSimpleCalls NativeKernelProgram NativeKernelEntryOrder NativeKernelCallSites
  NativeKernelRecursivePremiseSites NativeKernelPremiseArguments NativeKernelRecursiveExits
  NativeKernelDirectDepths NativeKernelFloatFactoryResults NativeKernelDirectReplay.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition premise_site E f env kd M n (us : list operand) (k : list rv -> exec rv) :=
  In (recursive_id,f) kernel_functions /\
  In (recursive_id,premise_args kd) (premise_sites recursive_id f) /\
  us = entry_roles E (kernel E) f env (premise_args kd) /\
  k = spread us (kernel E recursive_id) /\ interfere us = true /\
  check_setup env M kd /\ below n M /\ valid_environment E env.

Definition premise_reached E us k (s : state) :=
  exists f env kd M n, s = State M n /\ premise_site E f env kd M n us k.

Lemma premise_kind_unique : forall a b, premise_args a = premise_args b -> a = b.
Proof. intros [] []; intros Eq; try reflexivity; discriminate Eq. Qed.

Theorem site_recorded : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  recorded_site recursive_id f recursive_id (premise_args kd) env (State M n) /\
  below n M /\ valid_environment E env.
Proof.
  intros * (_ & Site & _ & _ & _ & Setup & Fresh & Good). split;[|now split].
  do 15 left. right. split;[exact Site|]. exists kd. now split.
Qed.

Theorem site_source : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  among E false us k = row_source E f env recursive_id (premise_args kd).
Proof.
  intros * (_ & _ & Roles & Next & Clash & _).
  change (row_source E f env recursive_id (premise_args kd)) with
    (operands E false (entry_roles E (kernel E) f env (premise_args kd)) (kernel E recursive_id)).
  rewrite <- Roles. unfold operands. rewrite Clash. now subst k.
Qed.

Lemma chain_same : forall A B (m : exec A) (f g : A -> exec B) d s,
  (forall a t, f a d t = g a d t) -> chain m f d s = chain m g d s.
Proof. intros * Same. unfold chain. destruct (m d s) as [[t a|t e| |]|];auto. Qed.

Lemma put_length : forall i r (rs : list rv), i <= length rs ->
  length (put_result i r rs) = S (length rs).
Proof.
  intros i r rs Le. unfold put_result.
  rewrite length_app, firstn_length_le by exact Le. cbn [length]. rewrite length_skipn. lia.
Qed.

Lemma arranged_same : forall A us order (run : evaluation A), arranged A us order run ->
  forall k h : list rv -> exec A,
  (forall rs d s, length rs = length us -> k rs d s = h rs d s) ->
  forall d s, run k d s = run h d s.
Proof.
  intros A us order run Plan. induction Plan as [|left u right rest run Step IH];intros k h Same d s.
  - now apply Same.
  - apply chain_same. intros r t. apply IH. intros rs j z Len. apply Same.
    rewrite put_length;rewrite Len,!length_app;cbn [length];lia.
Qed.

Theorem arranged_spread : forall A us order (run : evaluation A), arranged A us order run ->
  forall (k : list rv -> exec A) d s, run (spread us k) d s = run k d s.
Proof.
  intros A us order run Plan k d s. apply (arranged_same A us order run Plan).
  intros rs j z Len. now rewrite spread_applies.
Qed.

(* Every outcome of the source call, including an exception or an
   undefined step, is the outcome of each argument order and conversely. *)
Theorem site_orders : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  forall order run, arranged rv us order run ->
  forall o, ends (among E false us k) (State M n) o <-> ends (run k) (State M n) o.
Proof.
  intros * Site order run Plan o. rewrite (site_source _ _ _ _ _ _ _ _ Site).
  destruct Site as (Owner & Member & Roles & Next & _ & Setup & Fresh & _).
  assert (Each : forall j, premise_args kd = premise_args j -> check_setup env M j).
  { intros j Eq. now rewrite <- (premise_kind_unique _ _ Eq). }
  rewrite Roles in Plan.
  rewrite (premise_site_exits recursive_id f recursive_id (premise_args kd) E env M n
    Owner Member Each Fresh order run Plan (arrangement_permutation _ _ _ _ Plan) o).
  subst k. rewrite Roles. split;intros [h Done];exists h;intros d Ge.
  - rewrite (arranged_spread _ _ _ _ Plan). now apply Done.
  - rewrite <- (arranged_spread _ _ _ _ Plan). now apply Done.
Qed.

Theorem site_two_runs : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  forall first a second b, arranged rv us first a -> arranged rv us second b ->
  forall o, ends (a k) (State M n) o <-> ends (b k) (State M n) o.
Proof.
  intros * Site first a second b Left Right o.
  rewrite <- (site_orders _ _ _ _ _ _ _ _ Site first a Left o).
  exact (site_orders _ _ _ _ _ _ _ _ Site second b Right o).
Qed.
