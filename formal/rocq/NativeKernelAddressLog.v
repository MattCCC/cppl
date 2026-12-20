From Stdlib Require Import List Bool ZArith Lia Permutation.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxPlatform NativeCxxRepresentation
  NativeKernelOrderedTableSteps NativeKernelSubscriptAllocation NativeKernelSubtractResources
  NativeKernelMemoryImage NativeKernelImageStorage NativeKernelAllocationTickets NativeKernelAllocationState.
From CppL Require Import NativeKernelAllocationLog.
From CppL Require Import NativeKernelTracePressure NativeKernelAllocationFrame NativeKernelGrantOwnership NativeKernelImageClearance.
From CppL Require Import NativeKernelOwnerStorage.
From CppL Require Import NativeKernelAllocationRetirement NativeKernelAllocationReconcile NativeKernelAllocationCoverage NativeKernelAllocationImage NativeKernelAllocationSnapshot.
From CppL Require Import NativeKernelUniqueBase.
From CppL Require Import NativeKernelAddressEvent.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Definition erase_tickets := map forget_number.

Fixpoint number_log h raw :=
  match raw with
  | [] => Some ([],h)
  | e::tail =>
      match address_step h e with
      | None => None
      | Some (a,mid) =>
          match number_log mid tail with
          | None => None
          | Some (rest,last) => Some (a::rest,last)
          end
      end
  end.

Definition read_addresses := number_log initial_arena.

Inductive resolvable : arena -> list allocation_action -> arena -> Prop :=
| NumberedEmpty : forall h, resolvable h [] h
| NumberedNext : forall h a mid tail last,
    identified h a -> arena_step h a = Some mid -> resolvable mid tail last ->
    resolvable h (a::tail) last.

Theorem number_cons : forall h e raw actions last,
  number_log h (e::raw) = Some (actions,last) <->
  exists a mid rest, actions = a::rest /\ address_step h e = Some (a,mid) /\
    number_log mid raw = Some (rest,last).
Proof.
  intros. cbn [number_log]. split.
  - destruct (address_step h e) as [[a mid]|] eqn:Step;[|discriminate].
    destruct (number_log mid raw) as [[rest final]|] eqn:End;[|discriminate].
    intros Eq. injection Eq as <- <-. exists a,mid,rest. auto.
  - intros (a & mid & rest & -> & Step & End). now rewrite Step,End.
Qed.

Theorem number_checked : forall raw h actions last,
  number_log h raw = Some (actions,last) ->
  erase_tickets actions = raw /\ resolvable h actions last.
Proof.
  induction raw as [|e raw IH];intros h actions last Run.
  - injection Run as <- <-. split;[reflexivity|constructor].
  - apply number_cons in Run as (a & mid & rest & -> & Step & End).
    apply address_step_iff in Step as [Eq [Act Known]].
    destruct (IH _ _ _ End) as [Tail More].
    split;[unfold erase_tickets in *;simpl;now rewrite Eq,Tail|].
    econstructor;eassumption.
Qed.

Theorem number_roundtrip : forall h actions last, resolvable h actions last ->
  number_log h (erase_tickets actions) = Some (actions,last).
Proof.
  intros * Run. induction Run.
  - reflexivity.
  - apply number_cons. exists a,mid,tail. split;[reflexivity|]. split;[|assumption].
    apply address_step_iff. auto.
Qed.

Theorem number_iff : forall h raw actions last,
  number_log h raw = Some (actions,last) <->
  erase_tickets actions = raw /\ resolvable h actions last.
Proof.
  intros. split;[apply number_checked|]. intros [<- Run]. now apply number_roundtrip.
Qed.

Theorem resolvable_replay : forall h actions last, resolvable h actions last ->
  replay_events h actions = Some last.
Proof.
  intros * Run. induction Run;[reflexivity|]. cbn [replay_events]. now rewrite H0.
Qed.

Theorem address_audit : forall raw actions last,
  read_addresses raw = Some (actions,last) ->
  audit_events actions = Some last /\ arena_ok last.
Proof.
  intros * Run. apply number_iff in Run as [_ Log].
  pose proof (resolvable_replay _ _ _ Log) as Replay.
  exact (conj Replay (replay_preserves _ _ _ initial_ok Replay)).
Qed.

Theorem numbers_unique : forall h xs mid ys last,
  resolvable h xs mid -> resolvable h ys last -> erase_tickets xs = erase_tickets ys ->
  xs = ys /\ mid = last.
Proof.
  intros * A B Same. pose proof (number_roundtrip _ _ _ A) as Hit.
  rewrite Same,(number_roundtrip _ _ _ B) in Hit.
  injection Hit as -> ->. now split.
Qed.

Theorem unreadable_iff : forall h raw, number_log h raw = None <->
  forall actions last, erase_tickets actions = raw -> ~ resolvable h actions last.
Proof.
  intros. split.
  - intros No actions last <- Run. rewrite (number_roundtrip _ _ _ Run) in No. discriminate.
  - intros No. destruct (number_log h raw) as [[actions last]|] eqn:Run;[|reflexivity].
    apply number_iff in Run as [Same Check]. exfalso. exact (No _ _ Same Check).
Qed.

Theorem address_log_length : forall h raw actions last,
  number_log h raw = Some (actions,last) -> length actions = length raw.
Proof.
  intros * Run. apply number_iff in Run as [<- _]. symmetry. apply length_map.
Qed.
