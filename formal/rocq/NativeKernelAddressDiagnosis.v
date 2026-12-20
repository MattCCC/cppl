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
From CppL Require Import NativeKernelAddressLog NativeKernelDistinctBase.
From CppL Require Import NativeKernelNumberRecovery NativeKernelNumberStream.
From CppL Require Import NativeKernelGrantOrdinal.
From CppL Require Import NativeKernelGrantPosition NativeKernelGrantOccurrence NativeKernelAddressReuse.
From CppL Require Import NativeKernelAddressReason.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope bool_scope.
Local Open Scope nat_scope.


Definition shift_problem (r : nat * address_fault) := (S (fst r),snd r).

Fixpoint diagnose_addresses h raw :=
  match raw with
  | [] => None
  | e::tail =>
      match address_step h e with
      | None => option_map (fun why => (0,why)) (address_problem h e)
      | Some (_,t) => option_map shift_problem (diagnose_addresses t tail)
      end
  end.

Theorem diagnose_success : forall raw h events last,
  number_log h raw = Some (events,last) -> diagnose_addresses h raw = None.
Proof.
  induction raw as [|e raw IH];intros h events last Run;[reflexivity|].
  apply number_cons in Run as (a & mid & rest & _ & Step & End).
  cbn [diagnose_addresses]. now rewrite Step,(IH _ _ _ End).
Qed.

Theorem problem_stops : forall h e why, arena_ok h -> address_problem h e = Some why ->
  address_step h e = None.
Proof.
  intros * OK Bad. apply address_failure_exact;[assumption|]. now exists why.
Qed.

Theorem diagnose_first : forall raw h events mid, number_log h raw = Some (events,mid) ->
  forall e more why, arena_ok mid -> address_problem mid e = Some why ->
  diagnose_addresses h (raw ++ e::more) = Some (length raw,why).
Proof.
  induction raw as [|x raw IH];intros h events mid Run e more why OK Bad.
  - injection Run as <- <-. cbn [app diagnose_addresses].
    now rewrite (problem_stops _ _ _ OK Bad),Bad.
  - apply number_cons in Run as (a & next & tail & _ & Step & End).
    cbn [app diagnose_addresses]. now rewrite Step,(IH _ _ _ End _ _ _ OK Bad).
Qed.

Theorem diagnose_parts : forall raw h k why, arena_ok h ->
  (diagnose_addresses h raw = Some (k,why) <->
    exists p e q events mid, raw = p ++ e::q /\ k = length p /\
      number_log h p = Some (events,mid) /\ address_problem mid e = Some why).
Proof.
  intros * OK. split.
  - intros Hit. destruct (number_log h raw) as [[actions last]|] eqn:Run.
    + rewrite (diagnose_success _ _ _ _ Run) in Hit. discriminate.
    + destruct (number_failure _ _ Run) as (p & e & q & events & mid & Split & Before & Fail).
      pose proof (replay_preserves _ _ _ OK (resolvable_replay _ _ _
        (proj2 (number_checked _ _ _ _ Before)))) as Good.
      destruct (proj1 (address_failure_exact _ _ Good) Fail) as (reason & Bad).
      rewrite Split,(diagnose_first _ _ _ _ Before _ _ _ Good Bad) in Hit.
      injection Hit as <- <-. now exists p,e,q,events,mid.
  - intros (p & e & q & events & mid & -> & -> & Before & Bad).
    exact (diagnose_first _ _ _ _ Before _ _ _
      (replay_preserves _ _ _ OK (resolvable_replay _ _ _ (proj2 (number_checked _ _ _ _ Before)))) Bad).
Qed.

Theorem diagnose_rejection : forall raw h, arena_ok h ->
  (number_log h raw = None <-> exists k why, diagnose_addresses h raw = Some (k,why)).
Proof.
  intros * OK. split.
  - intros No. destruct (number_failure _ _ No) as (p & e & q & events & mid & Split & Run & Fail).
    pose proof (replay_preserves _ _ _ OK (resolvable_replay _ _ _ (proj2 (number_checked _ _ _ _ Run)))) as Mid.
    destruct (proj1 (address_failure_exact _ _ Mid) Fail) as (why & Bad).
    exists (length p),why. now rewrite Split,(diagnose_first _ _ _ _ Run _ _ _ Mid Bad).
  - intros (k & why & Hit). destruct (number_log h raw) as [[events last]|] eqn:Run;[|reflexivity].
    rewrite (diagnose_success _ _ _ _ Run) in Hit. discriminate.
Qed.

Theorem diagnose_stable : forall raw h k why, arena_ok h ->
  diagnose_addresses h raw = Some (k,why) ->
  forall more, diagnose_addresses h (raw ++ more) = Some (k,why).
Proof.
  intros * OK Hit more. apply (proj1 (diagnose_parts _ _ _ _ OK)) in Hit
    as (p & e & q & events & mid & -> & -> & Run & Bad).
  apply (proj2 (diagnose_parts _ _ _ _ OK)).
  exists p,e,(q ++ more),events,mid. rewrite <- app_assoc. now split;[|split;[|split]].
Qed.

Theorem diagnose_prefix : forall raw h k why, arena_ok h ->
  diagnose_addresses h raw = Some (k,why) ->
  k < length raw /\ (exists actions mid, number_log h (firstn k raw) = Some (actions,mid)) /\
  number_log h (firstn (S k) raw) = None.
Proof.
  intros * OK Hit. apply (proj1 (diagnose_parts _ _ _ _ OK)) in Hit
    as (p & e & q & events & mid & -> & -> & Run & Bad).
  split;[rewrite length_app;simpl;lia|]. split.
  - rewrite firstn_app,firstn_all,Nat.sub_diag,app_nil_r. now exists events,mid.
  - rewrite firstn_app,firstn_all2 by lia.
    replace (S (length p) - length p) with 1 by lia.
    apply (proj2 (failed_tail _ _ _ _ Run _)).
    pose proof (replay_preserves _ _ _ OK (resolvable_replay _ _ _ (proj2 (number_checked _ _ _ _ Run)))) as Good.
    cbn [firstn number_log]. now rewrite (problem_stops _ _ _ Good Bad).
Qed.
