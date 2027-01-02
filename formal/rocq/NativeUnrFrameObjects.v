(* The actual physical arguments suffice for every choice stream.
   No caller must find an answer label or classify a possibly empty Box. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeKernelReachedTokens NativeCxxMachine
  NativeKernelSourceDispatch NativeKernelObjectMatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrClosed NativeUnrEveryPlatform
  NativeUnrScope NativeUnrAnswering NativeUnrKernelMembers NativeUnrTableRouting.
From CppL Require NativeUnrFramePolicy NativeUnrFrameCaller NativeUnrFrameExecution
  NativeUnrFrameEntry NativeUnrIntegratedObjects NativeUnrIntegratedContinuation
  NativeUnrFrameReturn NativeUnrFrameAddresses NativeUnrImportedHistory NativeUnrFreshHost NativeCxxTokens
  NativeUnrTableRowAccess NativeUnrTableSorted NativeUnrPublishedHeap.
Import ListNotations.
Local Open Scope nat_scope.

Module Q := NativeUnrTableRouting.
Module T := NativeUnrTableSorted.
Local Abbreviation real := (made_plainly Q.point Q.stepP Q.exitP Q.initial fit).
Local Abbreviation G := T.sorted_table.
Local Abbreviation rows := NativeUnrTableRowAccess.row_origins.

Local Lemma forget : forall v, made_here Q.point Q.stepP Q.exitP Q.initial Q.observes
  Q.clock Q.policy Q.below Q.reflects fit v -> real v.
Proof.
  intros v Past. induction Past.
  - constructor.
  - econstructor 2; eassumption.
  - econstructor 3; eassumption.
Qed.

Module F := NativeUnrFreshHost.
Module I := NativeUnrImportedHistory.
Module L := NativeUnrPublishedHeap.

Local Lemma counted_twice : forall s prior,
  I.bring_in (I.bring_in s prior) prior = I.bring_in s prior.
Proof.
  intros s prior. set (t := I.bring_in s prior).
  pose proof (proj2 (proj1 (I.least_clock s prior (next t)) (le_n _))) as All.
  assert (N : next (I.bring_in t prior) = next t).
  { apply Nat.le_antisymm; [apply I.least_clock; exact (conj (le_n _) All)|].
    exact (proj1 (I.includes_tokens t prior)). }
  clearbody t. destruct t as [M n]. change (State M (next (I.bring_in (State M n) prior)) = State M n).
  f_equal. exact N.
Qed.

Definition call f i sigma :=
  let E := environment i in
  exists pi es z t result w,
    let j := NativeUnrEveryPlatform.answered i pi in let b := Calling Q.point i sigma pi in
    start G source_octets f b /\ observe_arguments G b = Some j /\
    refuses (environment j) = refuses (allocator E) /\ buffer (environment j) = buffer (allocator E) /\
    represented j /\ completes G j b /\
    NativeUnrTarget.path G b es (Within Q.point z) /\
    observe_exit G (Within Q.point z) = Some (NativeUnrPublishedHeap.observed t result) /\
    NativeUnrFrameExecution.physical f b es z (NativeUnrPublishedHeap.observed t result) /\
    NativeUnrIntegratedContinuation.retained j t = Some w /\ real w /\
    exists fs x tau own h, es = fs ++ [L.last_action result] /\
      NativeUnrTarget.path G b fs (Within Q.point x) /\
      Q.stepP x = Some (L.last_action result,z) /\
      NativeUnrFrameAddresses.project x = L.leaving (allocator E) tau own h result /\
      forall prior, NativeUnrFrameReturn.counted i prior ->
        NativeUnrFrameReturn.saved j t result h prior.

Local Lemma invoke : rows -> forall i picks, owed i -> fit (environment i) ->
  real (context_given i) -> call (symbol i) i picks.
Proof.
  intros Sites i picks Owed Fit Past.
  destruct (NativeUnrFrameEntry.starts Sites _ picks Owed Fit Past) as [label Begin].
  destruct (NativeUnrFramePolicy.allocator_label _ _ _ _ Begin) as (Active & _ & Pay & Size & _).
  set (pi := NativeUnrFramePolicy.answers i label).
  pose proof (T.sorted_table_refined Sites) as Valid.
  destruct (proj2 (proj1 NativeUnrFrameExecution.correspondence Valid) _ _ Begin)
    as (es & y & o & _ & _ & a & seed & policy & fs & t & result & Same & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Ready).
  injection Same as <- <- <-.
  destruct Ready as (_ & Trace & End & _ & _ & _ & (w & Kept & Made) & Last).
  assert (Pub : symbol i = entry_point \/ symbol i = define_point)
    by (destruct i; first [now left|now right]).
  destruct (proj2 (proj1 Valid _ Pub) _ Active) as (j & A & _ & Rep & Done).
  change (Some (NativeUnrEveryPlatform.answered i pi) = Some j) in A. injection A as <-.
  exists pi,es,y,t,result,w.
  split; [exact Active|]. split; [reflexivity|]. split; [exact Pay|]. split; [exact Size|].
  split; [exact Rep|]. split; [exact Done|]. split; [exact Trace|]. split; [exact End|].
  split; [exact (NativeUnrFrameExecution.returned _ _ _ _ _ Active Trace End)|].
  split; [exact Kept|]. split; [exact (forget _ Made)|].
  destruct Last as (prefix & x & tau & own & h & Cut & Path & Step & From & _ & _ & _ & _ & _ & Usable & _).
  exists prefix,x,tau,own,h. split; [exact Cut|]. split; [exact Path|].
  split; [exact Step|]. split; [exact From|]. intros prior Counted.
  apply (proj2 (proj2 (proj2 (proj2 Usable) prior))). destruct i; exact Counted.
Qed.

(* The unmodified invocation is always included. Reservation is a
   separate entry, identical when the outstanding values are counted. *)
Definition covers f E s r args v :=
  exists i, arguments i = r :: args /\ store_at i = s /\ environment i = E /\ context_given i = v /\
  forall sigma, call f i sigma /\
    forall prior, let prepared := F.prepare prior i in
      arguments prepared = arguments i /\ memory (store_at prepared) = memory s /\
      environment prepared = E /\ context_given prepared = v /\
      (reached s -> NativeCxxTokens.values_under (next s) prior -> prepared = i) /\
      NativeUnrFrameReturn.counted prepared prior /\ call f prepared sigma.

Local Lemma enter : rows -> forall f E s r args v i,
  fit E -> real v -> argument_value (memory s) r = Some v ->
  start source_host source_octets f (before_call i (fun _ => 0)) ->
  arguments i = r :: args -> store_at i = s -> environment i = E ->
  covers f E s r args v.
Proof.
  intros Sites f E s r args v i Fit Past Read Start Args Store Platform.
  destruct (beginnings _ _ Start) as (a & sigma & Eq & -> & Owed & _).
  injection Eq as _ <- <-. subst s E.
  rewrite (NativeUnrIntegratedObjects.first_argument _ _ _ Owed Args) in Read. injection Read as <-.
  exists i. split; [exact Args|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. intro picks.
  split; [exact (invoke Sites i picks Owed Fit Past)|].
  intros prior prepared.
  split; [destruct i; reflexivity|]. split; [destruct i; reflexivity|].
  split; [destruct i; reflexivity|]. split; [destruct i; reflexivity|]. split.
  { intros Reached Values. unfold prepared. destruct i as [|x| |]; try reflexivity.
    cbn [F.prepare]. unfold I.imported. rewrite (I.clock_unchanged (store_before x) prior Reached Values).
    destruct x. reflexivity. }
  split; [destruct i; try exact I; apply counted_twice|].
  assert (Point : symbol i = symbol prepared) by (destruct i; reflexivity).
  rewrite Point. exact (invoke Sites prepared picks (F.prepare_owed _ _ Owed)
    ltac:(destruct i; exact Fit) ltac:(destruct i; exact Past)).
Qed.

Theorem every_object : rows -> m7 G /\ NativeUnrIntegratedObjects.objects_of real covers.
Proof.
  intro Sites. split; [exact (T.sorted_table_refined Sites)|].
  exact (NativeUnrIntegratedObjects.supply _ _ (NativeUnrFrameEntry.physical_history Sites) (enter Sites)).
Qed.
