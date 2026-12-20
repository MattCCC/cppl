(* Build fresh cells in chronological order. Empty service requests
   give an explicit witness for unused ticks in the caller model. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelStackOwners NativeKernelSubtractionInputs.
From CppL Require Import NativeKernelBoundaryKeys.
From CppL Require Import NativeKernelRootRewrite NativeKernelLinkedCells.
Import ListNotations.
Local Open Scope nat_scope.

Definition wait_ticks E n m := List.repeat (RequestSpace E [] None) (m-n).

Definition introduce_cell a c :=
  EnterScope (contents c) :: rewrite_root a (Cell 0 (contents c)) c.

Fixpoint construct_fresh E n m (entries : heap) :=
  match entries with
  | [] => wait_ticks E n m
  | (a,c)::rest => construct_fresh E n a rest ++ introduce_cell a c ++ wait_ticks E (S a) m
  end.

Theorem service_ticks : forall E k M n,
  replay_caller (State M n) (List.repeat (RequestSpace E [] None) k) =
  Some (State M (n+k)).
Proof.
  intros E k. induction k as [|k IH];intros M n.
  - now rewrite Nat.add_0_r.
  - cbn [List.repeat replay_caller caller_step].
    change (replay_caller (State M (S n)) (List.repeat (RequestSpace E [] None) k) =
      Some (State M (n + S k))).
    rewrite IH. now replace (S n + k) with (n + S k) by lia.
Qed.

Theorem wait_ticks_exact : forall E M n m, n <= m ->
  replay_caller (State M n) (wait_ticks E n m) = Some (State M m).
Proof.
  intros * Le. unfold wait_ticks. rewrite service_ticks. now replace (n+(m-n)) with m by lia.
Qed.

Theorem introduce_cell_exact : forall a c M,
  replay_caller (State M a) (introduce_cell a c) = Some (State ((a,c)::M) (S a)).
Proof.
  intros a c M. unfold introduce_cell. cbn [replay_caller caller_step next memory].
  exact (rewrite_root_correct [] a (Cell 0 (contents c)) c M (S a)
    ltac:(intros []) (Nat.le_0_l _)).
Qed.

Theorem construct_fresh_exact : forall E n entries m kept,
  n <= m -> stacked m entries -> Forall (fun e => n <= fst e) entries ->
  replay_caller (State kept n) (construct_fresh E n m entries) =
    Some (State (entries ++ kept) m).
Proof.
  intros E n entries. induction entries as [|[a c] rest IH];intros m kept Clock Live High.
  - exact (wait_ticks_exact E kept n m Clock).
  - destruct Live as [Upper Below]. apply Forall_cons_iff in High as [Lower Tail].
    cbn [construct_fresh]. apply replay_caller_split.
    exists (State (rest ++ kept) a). split; [exact (IH a kept Lower Below Tail)|].
    apply replay_caller_split. exists (State ((a,c)::rest ++ kept) (S a)).
    split; [apply introduce_cell_exact|]. exact (wait_ticks_exact _ _ _ _ Upper).
Qed.

Lemma stacked_prefix : forall prefix suffix n, stacked n (prefix ++ suffix) -> stacked n prefix.
Proof.
  induction prefix as [|[a c] tail IH];intros suffix n Live;[exact I|].
  destruct Live as [Bound Rest]. exact (conj Bound (IH suffix _ Rest)).
Qed.

Theorem new_part_stacked : forall t clock, live t ->
  stacked (next t) (new_part clock (memory t)).
Proof.
  intros t clock Live. apply (stacked_prefix _ (old_part clock (memory t))).
  rewrite <- (boundary_partition _ _ Live clock). exact Live.
Qed.

Theorem fresh_extension : forall E s t, live t -> next s <= next t ->
  replay_caller (State (inherited s t) (next s))
    (construct_fresh E (next s) (next t) (new_part (next s) (memory t))) = Some t.
Proof.
  intros * Live Clock.
  rewrite (construct_fresh_exact _ _ _ _ _ Clock (new_part_stacked _ _ Live) (new_part_lower _ _)).
  unfold inherited. rewrite <- (boundary_partition _ _ Live (next s)). now destruct t.
Qed.
