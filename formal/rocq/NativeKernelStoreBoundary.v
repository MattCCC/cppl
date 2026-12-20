(* The interval of feasible initial clocks and a closed decision on
   two caller snapshots. No initial liveness premise is hidden. *)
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
Import ListNotations.
Local Open Scope nat_scope.

Definition origin_limit t := fold_right Nat.min (next t) (map fst (memory t)).

Definition store_boundary s t := live_check (next s) (memory s) && check_boundary s t.

Theorem origin_limit_bound : forall t n, n <= origin_limit t <->
  n <= next t /\ Forall (fun e => n <= fst e) (memory t).
Proof.
  intros [M m] n. unfold origin_limit. cbn [memory next]. induction M as [|[a c] M IH].
  - cbn [fold_right map]. split;[intro Le;split;[exact Le|constructor]|tauto].
  - cbn [fold_right map fst]. rewrite Forall_cons_iff. cbn [fst].
    rewrite Nat.min_glb_iff,IH. tauto.
Qed.

Theorem initial_interval : forall n t,
  history (State [] n) t <-> live t /\ n <= origin_limit t.
Proof. intros. rewrite (empty_origin_history plain_platform),origin_limit_bound. reflexivity. Qed.

Theorem latest_start : forall t, live t ->
  history (State [] (origin_limit t)) t /\
  forall n, history (State [] n) t -> n <= origin_limit t.
Proof.
  intros t Live. split.
  - apply initial_interval. now split.
  - intros n Past. exact (proj2 (proj1 (initial_interval _ _) Past)).
Qed.

Theorem limit_irrevocable : forall s t, live s -> history s t -> origin_limit s <= origin_limit t.
Proof.
  intros * Live Past.
  pose proof (proj1 (latest_start s Live)) as Start.
  apply replay_caller_exact in Past as [ops Run].
  exact (proj2 (proj1 (initial_interval _ _) (replay_caller_follow _ _ _ Run _ Start))).
Qed.

Theorem store_boundary_exact : forall s t, store_boundary s t = true <-> live s /\ history s t.
Proof.
  intros [M n] t. unfold store_boundary. cbn [memory next]. rewrite andb_true_iff,live_check_exact.
  split; intros [Live H];split; [exact Live| |exact Live|].
  - exact (proj1 (boundary_history plain_platform _ _ Live) H).
  - exact (history_boundary _ _ Live H).
Qed.

Theorem store_boundary_witness : forall s t, store_boundary s t = true ->
  forall E, check_history s (boundary_script E s t) t = true.
Proof.
  intros * Good E. apply store_boundary_exact in Good as [Live Hist].
  apply (proj1 (boundary_replay _ _ _ Live)). exact (history_boundary _ _ Live Hist).
Qed.

Theorem store_boundary_trans : forall s t u,
  store_boundary s t = true -> store_boundary t u = true -> store_boundary s u = true.
Proof.
  intros * First Last. apply store_boundary_exact in First as [Live Past].
  apply store_boundary_exact in Last as [_ Later]. apply store_boundary_exact. split;[exact Live|].
  apply replay_caller_exact in Later as [ops Run]. exact (replay_caller_follow _ _ _ Run _ Past).
Qed.

Theorem boundary_monotone : forall s t, store_boundary s t = true ->
  advances_store s t /\ origin_limit s <= origin_limit t.
Proof.
  intros * Valid. apply store_boundary_exact in Valid as [Live Past].
  exact (conj (history_progress _ _ Past Live) (limit_irrevocable _ _ Live Past)).
Qed.

Theorem boundary_expired : forall s t p, store_boundary s t = true -> expired s p ->
  expired t p /\ fetch (memory t) p = None /\
  forall b w, assign b (memory t) p w = None.
Proof.
  intros * Check Old. pose proof (expired_later _ _ _ (proj1 (boundary_monotone _ _ Check)) Old) as Dead.
  exact (conj Dead (expired_unreadable _ _ Dead)).
Qed.
