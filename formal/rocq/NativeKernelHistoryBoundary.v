(* Reachability from a live caller store, decided from two snapshots.
   The constructed history witnesses possibility in the edit model.
   It does not reconstruct the host's actual intermediate states. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys.
From CppL Require Import NativeKernelRootRewrite NativeKernelLinkedCells.
From CppL Require Import NativeKernelFreshExtension NativeKernelCellRestore.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint check_links (xs ys : heap) :=
  match xs,ys with
  | [],[] => true
  | (a,c)::lefts,(b,d)::rights =>
      Nat.eqb a b && Nat.leb (generation c) (generation d) && check_links lefts rights
  | _,_ => false
  end.

Definition check_boundary s t :=
  live_check (next t) (memory t) && Nat.leb (next s) (next t) &&
  check_links (kept_part s t) (inherited s t).

Definition boundary_script E s t :=
  inherited_program s t ++ construct_fresh E (next s) (next t) (new_part (next s) (memory t)).

Definition reconstruct_caller E s t :=
  if check_boundary s t then Some (boundary_script E s t) else None.

Theorem check_links_exact : forall xs ys, check_links xs ys = true <-> linked_cells xs ys.
Proof.
  induction xs as [|[a c] xs IH]; intros [|[b d] ys];cbn [check_links].
  - split;[constructor|reflexivity].
  - split;[discriminate|intro H;inversion H].
  - split;[discriminate|intro H;inversion H].
  - rewrite !andb_true_iff,Nat.eqb_eq,Nat.leb_le,IH. split.
    + intros [Pair Tail]. constructor;[exact Pair|exact Tail].
    + intro Linked. inversion Linked as [|x y l r Pair Tail]; subst. exact (conj Pair Tail).
Qed.

Theorem boundary_parts : forall s t, check_boundary s t = true <->
  live t /\ next s <= next t /\ linked_cells (kept_part s t) (inherited s t).
Proof.
  intros s [M n]. unfold check_boundary. rewrite !andb_true_iff,Nat.leb_le,check_links_exact.
  cbn [next memory]. rewrite live_check_exact. tauto.
Qed.

Theorem history_boundary : forall s t, live s -> history s t -> check_boundary s t = true.
Proof.
  intros * Live Run. apply boundary_parts.
  destruct (history_progress _ _ Run Live) as [Clock [End _]].
  exact (conj End (conj Clock (boundary_links _ _ Live Run))).
Qed.

Theorem boundary_script_exact : forall E s t, live s -> check_boundary s t = true ->
  replay_caller s (boundary_script E s t) = Some t.
Proof.
  intros * Live Ready. apply boundary_parts in Ready as (End & Clock & Links).
  unfold boundary_script. apply replay_caller_split.
  exists (State (inherited s t) (next s)).
  exact (conj (inherited_program_correct _ _ Live Links) (fresh_extension E _ _ End Clock)).
Qed.

Theorem boundary_history : forall (E : platform) s t, live s ->
  (check_boundary s t = true <-> history s t).
Proof.
  intros E s t Live. split.
  - intro Ready. apply replay_caller_exact. exists (boundary_script E s t).
    exact (boundary_script_exact _ _ _ Live Ready).
  - exact (history_boundary _ _ Live).
Qed.

Theorem boundary_replay : forall E s t, live s ->
  (check_boundary s t = true <-> check_history s (boundary_script E s t) t = true).
Proof.
  intros * Live. rewrite check_history_exact. split.
  - exact (boundary_script_exact _ _ _ Live).
  - intro Run. exact (history_boundary _ _ Live (replay_caller_follow _ _ _ Run _ (Idle s))).
Qed.

Theorem boundary_unreachable : forall (E : platform) s t, live s ->
  (check_boundary s t = false <-> forall ops, replay_caller s ops <> Some t).
Proof.
  intros E s t Live. rewrite <- not_true_iff_false,(boundary_history E _ _ Live),replay_caller_exact.
  split.
  - intros Missing ops Run. apply Missing. now exists ops.
  - intros All [ops Run]. exact (All ops Run).
Qed.

Theorem reconstruct_exact : forall E s t ops, live s -> reconstruct_caller E s t = Some ops ->
  history s t /\ check_history s ops t = true /\ ops = boundary_script E s t.
Proof.
  intros * Live. unfold reconstruct_caller. destruct (check_boundary s t) eqn:OK;[|discriminate].
  intro Eq. injection Eq as <-. split;[now apply (boundary_history E _ _ Live)|].
  split;[now apply (boundary_replay _ _ _ Live)|reflexivity].
Qed.

Theorem reconstruct_iff : forall E s t, live s ->
  ((exists ops, reconstruct_caller E s t = Some ops) <-> history s t).
Proof.
  intros * Live. rewrite <- (boundary_history E _ _ Live). unfold reconstruct_caller.
  destruct (check_boundary s t).
  - split;[reflexivity|intros;now exists (boundary_script E s t)].
  - split;[intros [ops Bad];discriminate|discriminate].
Qed.
