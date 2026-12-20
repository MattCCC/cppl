From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys.
From CppL Require Import NativeKernelRootRewrite NativeKernelLinkedCells.
From CppL Require Import NativeKernelFreshExtension NativeKernelCellRestore.
From CppL Require Import NativeKernelHistoryBoundary.
From CppL Require Import NativeKernelHistoryInitial.
From CppL Require Import NativeKernelStoreBoundary NativeKernelCallerExpiry NativeKernelBorrowWindow.
From CppL Require Import NativeKernelAssignProjection.
From CppL Require Import NativeKernelCellDistance.
From CppL Require Import NativeKernelCallerExchange NativeKernelRetireDistance.
From CppL Require Import NativeKernelHistoryCost.
From CppL Require Import NativeKernelHistoryLower.
From CppL Require Import NativeKernelHistoryMinimum.
From CppL Require Import NativeKernelHistoryDuration.
From CppL Require Import NativeKernelHistoryLengths.
From CppL Require Import NativeKernelCallerSpans.
From CppL Require Import NativeKernelSpanTimetable.
Import ListNotations.
Local Open Scope nat_scope.


(* Decide the total number of caller instructions, even if the split
   across intervals is unknown. *)
Definition can_extend (p : caller_span) :=
  match memory (fst p),memory (snd p) with
  | [],[] => next (fst p) <? next (snd p)
  | _,_ => true
  end.

Definition check_total ps k :=
  spans_valid ps && (gap_cost ps <=? k) && (existsb can_extend ps || (k =? 0)).

Theorem can_extend_exact : forall p k, live (fst p) ->
  (has_duration (fst p) (snd p) k <->
   span_ok p = true /\ span_cost p <= k /\ (can_extend p = true \/ k = 0)).
Proof.
  intros p k Live. rewrite <- (duration_decision _ _ _ Live).
  unfold time_possible,can_extend,within_budget,span_ok,span_cost.
  rewrite !andb_true_iff,Nat.leb_le,store_boundary_exact,(boundary_history plain_platform _ _ Live).
  destruct (memory (fst p)),(memory (snd p)); try tauto.
  rewrite orb_true_iff,Nat.eqb_eq. tauto.
Qed.

Theorem total_necessary : forall ps gaps, spans_live ps -> spans_realized ps gaps ->
  existsb can_extend ps = true \/ gap_size gaps = 0.
Proof.
  intros * Lives Runs. induction Runs as [|p ops ps gs Hit Runs IH];[now right|].
  inversion Lives as [|? ? Live Tail];subst.
  assert (Len : has_duration (fst p) (snd p) (length ops)) by now exists ops.
  apply (can_extend_exact _ _ Live) in Len as [_ [_ Head]].
  cbn [existsb]. rewrite orb_true_iff. specialize (IH Tail).
  change ((can_extend p = true \/ existsb can_extend ps = true) \/ length ops + gap_size gs = 0). intuition lia.
Qed.

Theorem total_sound : forall ps gaps, spans_live ps -> spans_realized ps gaps ->
  check_total ps (gap_size gaps) = true.
Proof.
  intros * Lives Runs. unfold check_total.
  rewrite !andb_true_iff,Nat.leb_le,orb_true_iff,Nat.eqb_eq,gap_budget_exact.
  split; [split;[assumption|exists gaps; now split]|exact (total_necessary _ _ Lives Runs)].
Qed.

Theorem extend_interval : forall ps, spans_valid ps = true -> existsb can_extend ps = true ->
  forall extra, exists gaps, spans_realized ps gaps /\ gap_size gaps = gap_cost ps + extra.
Proof.
  unfold spans_valid. induction ps as [|p ps IH]; [discriminate|].
  cbn [forallb existsb]. rewrite andb_true_iff,orb_true_iff.
  intros [Hit Tail] Choice extra. pose proof Hit as H.
  unfold span_ok in H. apply store_boundary_exact in H as [Live Past].
  destruct Choice as [First|Later].
  - assert (Len : has_duration (fst p) (snd p) (span_cost p + extra)).
    { apply (can_extend_exact _ _ Live). split;[assumption|]. split;[lia|now left]. }
    destruct Len as [ops [Run Size]].
    exists (ops::reconstruct plain_platform ps). split.
    + constructor; [exact Run|now apply spans_reconstruct].
    + change (length ops + gap_size (reconstruct plain_platform ps) = span_cost p + gap_cost ps + extra).
      rewrite Size,(reconstructed_cost plain_platform ps Tail). lia.
  - destruct (IH Tail Later extra) as [gs [Runs Length]].
    destruct (shortest_duration _ _ Live Past) as [ops [Run Size]].
    exists (ops::gs). split;[now constructor|].
    change (length ops + gap_size gs = span_cost p + gap_cost ps + extra).
    unfold span_cost. rewrite Length,Size. lia.
Qed.

Theorem total_exact : forall ps k,
  check_total ps k = true <-> spans_live ps /\ exists gaps, spans_realized ps gaps /\ gap_size gaps = k.
Proof.
  intros *;split.
  - unfold check_total. rewrite !andb_true_iff,Nat.leb_le,orb_true_iff,Nat.eqb_eq.
    intros [[Valid Bound] Choice]. split;[exact (proj1 (proj1 (spans_exact _) Valid))|].
    destruct Choice as [Open| ->].
    + replace k with (gap_cost ps + (k-gap_cost ps)) by lia.
      now apply extend_interval.
    + exists (reconstruct plain_platform ps). rewrite (reconstructed_cost _ _ Valid).
      split;[now apply spans_reconstruct|lia].
  - intros [Lives [gs [Runs <-]]]. now apply total_sound.
Qed.
