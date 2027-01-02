(* The answering contract supplies its own labels, including the ones
   for the previous calls that produced the incoming Context. *)
From Stdlib Require Import List Arith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrScope NativeUnrAnswering
  NativeUnrBufferJoin NativeUnrBufferMachine NativeUnrTableProjection NativeUnrTableRouting.
From CppL Require NativeUnrIntegrated NativeUnrBufferClosed NativeUnrTableSorted
  NativeUnrTableRowAccess NativeUnrTableRevisit NativeUnrTableCacheTag NativeUnrTableAlive
  NativeUnrTableSecured NativeUnrTableReceivers NativeUnrTableDonors NativeUnrTableChecking.
Import ListNotations.
Local Open Scope nat_scope.

Module Q := NativeUnrTableRouting.
Local Abbreviation rows := NativeUnrTableRowAccess.row_origins.
Local Abbreviation real := (made_plainly Q.point Q.stepP Q.exitP Q.initial fit).

Local Lemma receivers : rows -> NativeUnrTableReceivers.receivers.
Proof.
  intro Sites. pose proof NativeUnrTableCacheTag.launched_cache as Empty.
  pose proof (NativeUnrTableRevisit.attached_from_cases _ Empty
    (NativeUnrTableRowAccess.receive_row Empty) Sites) as Inputs.
  apply NativeUnrTableAlive.receiver_induction.
  intros i sigma Ready pi es r b site u tau cmd K own h p d Run Past View Earlier.
  apply (Inputs _ _ Ready _ _ _ _ _ _ _ _ _ _ _ Run Past View Earlier).
  destruct View as (_ & Ow & Fit & _).
  exact (proj1 (NativeUnrTableSecured.secured_prefix Inputs
    (NativeUnrTableSecured.storage_at_launch Empty) _ _ Ready Ow Fit _ _ _ Earlier Run)).
Qed.

Local Lemma coverage : rows -> Q.covered.
Proof.
  intros Sites i sigma Ready pi es r v d Run Past View.
  pose proof (receivers Sites) as At. split.
  - exact (NativeUnrTableChecking.dispatch_checks (NativeUnrTableReceivers.receiver_members At)
      i sigma Ready pi es r v d Run Past View).
  - exact (NativeUnrTableChecking.dispatch_copies
      (NativeUnrTableDonors.acquired_owner (NativeUnrTableReceivers.receiver_loads At))
      i sigma Ready pi es r v d Run Past View).
Qed.

Local Ltac label theorem Cover :=
  refine (theorem Q.point Q.stepP Q.exitP Q.initial Q.observes Q.clock Q.policy Q.below Q.reflects
    strays fit Q.recorded Q.below_ends (fun i y d View => P.on_time i (snd y) d (proj1 View))
    _ _ NativeUnrBufferClosed.buffer_stays Q.final _
    (fun i y d o View => P.exits i (snd y) d o (proj1 View)) Q.safe
    (fun i sigma => P.recorded_first i sigma (Site (at_cell 0) 0 (State [] 0) (State [] 0) 0 0))
    Q.record_step (fun i pi y es e z d fs _ x Rec Sn St R _ => Q.reflected i pi y es e z d fs x Rec Sn St R)
    plain_fit plain_fit);
  [ intros i sigma Ready pi es [r v] d e [t w] Run Past View Step;
    pose proof (proj1 (Cover i sigma Ready pi es r v d Run Past (proj1 View))) as Can;
    pose proof (Q.carry_loan i r v d e t w View Step Can) as Paid;
    destruct (Q.simulated _ _ _ _ _ _ _ (proj1 View) Step Can)
      as [Bad|[[End Less]|(fs & d' & More & Text & Back & Same)]];
    [ left; exact Bad
    | right; left; exact (conj (conj End Paid) Less)
    | right; right; exists fs,d'; exact (conj More (conj Text (conj (conj Back Paid) Same))) ]
  | intros i sigma Owed Fit; split; [apply P.first;assumption|intros Bad;discriminate]
  | intros i sigma pi es [r v] d Ready Run View Past Stop;
    destruct (Cover i sigma Ready pi es r v d Run Past (proj1 View)) as [Can Good];
    exact (Q.stops_exit _ _ _ _ (proj1 View) Stop Can (Q.prepared _ _ Good)
      (Q.stored_reference v (proj2 View))) ].

Lemma starts : rows -> forall i sigma, owed i -> fit (environment i) -> real (context_given i) ->
  exists pi, start NativeUnrTableSorted.sorted_table source_octets (symbol i) (Calling Q.point i sigma pi).
Proof. intro Sites. pose proof (coverage Sites) as Cover. label every_start_labelled Cover. Qed.

Lemma physical_history : rows -> forall v, real v -> made captured v.
Proof.
  intro Sites. pose proof (coverage Sites) as Cover.
  assert (Previous : forall v, real v -> made_here Q.point Q.stepP Q.exitP Q.initial Q.observes
      Q.clock Q.policy Q.below Q.reflects fit v) by (label every_context_labelled Cover).
  intros v Past. exact (NativeUnrIntegrated.matching_history Q.point Q.stepP Q.exitP Q.initial
    Q.observes Q.clock Q.policy Q.below Q.reflects fit
    (fun i y d o View => P.exits i (snd y) d o (proj1 View)) v (Previous v Past)).
Qed.
