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
Import ListNotations.
Local Open Scope nat_scope.


(* The caller may edit its stack between invocations. Each interval has
   its own endpoints. Kernel invocations account for the jumps between them. *)
Definition caller_span := (state * state)%type.
Definition span_ok (p : caller_span) := store_boundary (fst p) (snd p).
Definition span_run (p : caller_span) ops := replay_caller (fst p) ops = Some (snd p).
Definition spans_valid := forallb span_ok.
Definition spans_live (ps : list caller_span) := Forall (fun p => live (fst p)) ps.
Definition spans_realized ps gaps := Forall2 span_run ps gaps.
Definition span_program E (p : caller_span) := boundary_script E (fst p) (snd p).
Definition reconstruct E := map (span_program E).
Definition span_cost (p : caller_span) := history_cost (fst p) (snd p).
Definition gap_cost ps := list_sum (map span_cost ps).
Definition gap_size (gaps : list (list caller_instruction)) := list_sum (map (@length _) gaps).

Theorem spans_exact : forall ps, spans_valid ps = true <->
  spans_live ps /\ exists gaps, spans_realized ps gaps.
Proof.
  unfold spans_valid,spans_live,spans_realized,span_ok,span_run.
  induction ps as [|[s t] rest IH].
  - split;[intro;split;[constructor|exists [];constructor]|reflexivity].
  - cbn [forallb fst snd]. rewrite andb_true_iff,store_boundary_exact,IH,replay_caller_exact.
    split.
    + intros [[L [ops Run]] [Ls [tail Runs]]]. split;[now constructor|].
      exists (ops::tail). now constructor.
    + intros [Ls [gaps Runs]]. inversion Ls;subst. inversion Runs;subst.
      split;split; eauto.
Qed.

Theorem spans_reconstruct : forall E ps, spans_valid ps = true ->
  spans_realized ps (reconstruct E ps).
Proof.
  intros E ps. unfold spans_valid,spans_realized,reconstruct,span_run,span_program.
  induction ps as [|p ps IH];[constructor|]. cbn [forallb map].
  rewrite andb_true_iff. intros [Hit Tail]. constructor;[|now apply IH].
  unfold span_ok in Hit. apply store_boundary_exact in Hit as [Live Past].
  exact (boundary_script_exact E _ _ Live (history_boundary _ _ Live Past)).
Qed.

Theorem reconstructed_lengths : forall E ps, spans_valid ps = true ->
  map (@length _) (reconstruct E ps) = map span_cost ps.
Proof.
  intros E ps. unfold spans_valid,reconstruct,span_program,span_cost.
  induction ps as [|p ps IH];[reflexivity|]. cbn [forallb map].
  rewrite andb_true_iff. intros [Hit Tail]. unfold span_ok in Hit.
  apply store_boundary_exact in Hit as [Live Past].
  now rewrite (boundary_script_cost _ _ _ Live (history_boundary _ _ Live Past)),(IH Tail).
Qed.

Theorem reconstructed_cost : forall E ps, spans_valid ps = true ->
  gap_size (reconstruct E ps) = gap_cost ps.
Proof. intros * Hit. unfold gap_size. now rewrite (reconstructed_lengths _ _ Hit). Qed.

Theorem span_program_count : forall ps gaps, spans_realized ps gaps -> length ps = length gaps.
Proof. intros * Runs. induction Runs;cbn [length];congruence. Qed.

Theorem gap_lower_bound : forall ps gaps, spans_live ps -> spans_realized ps gaps ->
  gap_cost ps <= gap_size gaps.
Proof.
  intros ps gaps Lives Runs. unfold gap_cost,span_cost,gap_size.
  induction Runs as [|p ops ps gs Hit Runs IH];[reflexivity|].
  inversion Lives as [|? ? Live Tail];subst.
  change (history_cost (fst p) (snd p) + gap_cost ps <= length ops + gap_size gs).
  exact (Nat.add_le_mono _ _ _ _ (history_cost_lower _ _ _ Live Hit) (IH Tail)).
Qed.

Theorem gap_optimal_iff : forall ps gaps, spans_live ps -> spans_realized ps gaps ->
  (gap_cost ps = gap_size gaps <-> map (@length _) gaps = map span_cost ps).
Proof.
  intros ps gaps Lives Runs. split.
  - induction Runs as [|p ops ps gs Hit Runs IH];[reflexivity|].
    inversion Lives as [|? ? Live Tail];subst.
    pose proof (history_cost_lower _ _ _ Live Hit) as Head.
    pose proof (gap_lower_bound _ _ Tail Runs) as Rest.
    change (span_cost p <= length ops) in Head.
    intro Eq. change (span_cost p + gap_cost ps = length ops + gap_size gs) in Eq. cbn [map]. f_equal;[lia|apply (IH Tail);lia].
  - intro Sizes. unfold gap_size. now rewrite Sizes.
Qed.

Theorem gap_budget_exact : forall ps k,
  spans_valid ps = true /\ gap_cost ps <= k <->
  spans_live ps /\ exists gaps, spans_realized ps gaps /\ gap_size gaps <= k.
Proof.
  intros *;split.
  - intros [Valid Bound]. split;[exact (proj1 (proj1 (spans_exact _) Valid))|].
    exists (reconstruct plain_platform ps). rewrite (reconstructed_cost _ _ Valid).
    split;[now apply spans_reconstruct|assumption].
  - intros [Lives [gs [Runs Bound]]]. split.
    + apply spans_exact. split;[assumption|now exists gs].
    + exact (Nat.le_trans _ _ _ (gap_lower_bound _ _ Lives Runs) Bound).
Qed.
