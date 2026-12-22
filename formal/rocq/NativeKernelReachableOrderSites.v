(* The recursive premise calls of check_under as they are met during a
   run. A site records its environment, the heap, the freshness bound and
   the exact operand group. No result of the source call is assumed.

   No operand of such a group is moved from. The machine therefore moves
   the counter on once and then evaluates the operands in the order the
   platform chooses, so each argument order is compared from the counter
   after the site's. *)
From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations
  NativeCxxSimpleCalls NativeKernelProgram NativeKernelEntryOrder NativeKernelCallSites
  NativeKernelRecursivePremiseSites NativeKernelPremiseArguments NativeKernelRecursiveExits
  NativeKernelDirectDepths NativeKernelFloatFactoryResults NativeKernelDirectReplay.
From CppL Require NativeCxxOrderBridge NativeKernelPremiseTrials.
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

(* No operand of a premise call is moved from: the machine takes its
   operands in the order the platform chooses. *)
Theorem site_free : forall E f env kd M n us k,
  premise_site E f env kd M n us k -> free false us = true.
Proof.
  intros * (_ & _ & Roles & _ & _ & Setup & _).
  destruct (NativeKernelPremiseTrials.check_no_moves E (scope_of f) env M kd Setup) as [Clean _].
  rewrite Roles. exact (proj2 (NativeCxxOrderBridge.free_unspent _) Clean).
Qed.

Theorem arranged_spread : forall A us order (run : evaluation A), arranged A us order run ->
  forall (k : list rv -> exec A) d s, run (spread us k) d s = run k d s.
Proof.
  intros A us order run Plan k d s.
  apply (NativeCxxOrderBridge.arranged_lengths A us order run Plan).
  intros rs t Len. rewrite (spread_applies _ _ _ _ (eq_sym Len)). reflexivity.
Qed.

(* Every outcome of the source call, including an exception or an
   undefined step, is the outcome of each argument order begun where the
   machine begins the group, and conversely. *)
Theorem site_orders : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  forall order run, arranged rv us order run ->
  forall o, ends (among E false us k) (State M n) o <-> ends (run k) (State M (S n)) o.
Proof.
  intros * Site order run Plan o. rewrite (site_source _ _ _ _ _ _ _ _ Site).
  pose proof (site_free _ _ _ _ _ _ _ _ Site) as Free.
  destruct Site as (Owner & Member & Roles & Next & Clash & Setup & Fresh & _).
  assert (Each : forall j, premise_args kd = premise_args j -> check_setup env M j).
  { intros j Eq. now rewrite <- (premise_kind_unique _ _ Eq). }
  subst us k.
  pose proof (premise_site_exits recursive_id f recursive_id (premise_args kd) E env M n
    Owner Member Each Fresh order run Plan (arrangement_permutation _ _ _ _ Plan) o) as Exits.
  cbv zeta in Exits. rewrite Free in Exits. unfold NativeCxxOrderBridge.begun in Exits.
  rewrite Clash in Exits.
  split.
  - intros Source. destruct (proj1 Exits Source) as [h Done]. exists h. intros d Ge.
    rewrite (arranged_spread _ _ _ _ Plan). now apply Done.
  - intros [h Done]. apply (proj2 Exits). exists h. intros d Ge.
    rewrite <- (arranged_spread _ _ _ _ Plan). now apply Done.
Qed.

Theorem site_two_runs : forall E f env kd M n us k,
  premise_site E f env kd M n us k ->
  forall order a other b, arranged rv us order a -> arranged rv us other b ->
  forall o, ends (a k) (State M (S n)) o <-> ends (b k) (State M (S n)) o.
Proof.
  intros * Site order a other b Left Right o.
  pose proof (site_orders _ _ _ _ _ _ _ _ Site order a Left o) as One.
  pose proof (site_orders _ _ _ _ _ _ _ _ Site other b Right o) as Two.
  split; intros Run.
  - exact (proj1 Two (proj2 One Run)).
  - exact (proj1 One (proj2 Two Run)).
Qed.
