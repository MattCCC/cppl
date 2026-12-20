(* An index is interpreted in the current order. A script may leave
   dependent edits in place while reordering independent neighbours. *)
From Stdlib Require Import List Bool Arith Lia ZArith Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxFrames NativeCxxOperands NativeKernelCallerLifetime NativeKernelCallerHistory.
From CppL Require Import NativeKernelCallerInstruction NativeKernelCallerReplay.
From CppL Require Import NativeKernelCallerStackEffect NativeKernelCallerGenerations.
From CppL Require Import NativeKernelCallerExpiry.
From CppL Require Import NativeKernelBorrowWindow NativeKernelSlotReplacement NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart.
From CppL Require Import NativeKernelAssignProjection.
From CppL Require Import NativeKernelBorrowFrame NativeKernelProjectionExchange NativeKernelSelectorExchange NativeKernelWritableProjection NativeKernelPathExchange.
From CppL Require Import NativeKernelCallerExchange.
From CppL Require Import NativeKernelCallerPermutation.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint swap_edit i ops :=
  match i,ops with
  | 0,a::b::tail => if independent_edits a b then Some (b::a::tail) else None
  | S j,x::rest => option_map (cons x) (swap_edit j rest)
  | _,_ => None
  end.

Fixpoint edit_swaps script ops :=
  match script with
  | [] => Some ops
  | i::rest =>
      match swap_edit i ops with None => None | Some next => edit_swaps rest next end
  end.

Theorem swap_edit_exact : forall i ops result,
  swap_edit i ops = Some result <->
  exists prefix a b tail, length prefix = i /\ ops = prefix ++ a::b::tail /\
    result = prefix ++ b::a::tail /\ independent_edits a b = true.
Proof.
  induction i as [|i IH];intros ops result;split.
  - destruct ops as [|a [|b tail]];try discriminate. cbn [swap_edit].
    destruct (independent_edits a b) eqn:Test; [|discriminate].
    intros H. injection H as <-. now exists [],a,b,tail.
  - intros ([|x prefix] & a & b & tail & Size & -> & -> & Ready);[|discriminate].
    cbn [app swap_edit]. now rewrite Ready.
  - destruct ops as [|x rest];[discriminate|]. cbn [swap_edit].
    destruct (swap_edit i rest) as [changed|] eqn:Step; [|discriminate].
    intro Eq. injection Eq as <-.
    apply IH in Step as (prefix & a & b & tail & Size & -> & -> & Ready).
    exists (x::prefix),a,b,tail. cbn [length app]. now rewrite Size.
  - intros ([|x prefix] & a & b & tail & Size & -> & -> & Ready);[discriminate|].
    injection Size as Eq. cbn [app swap_edit].
    assert (Step : swap_edit i (prefix ++ a::b::tail) = Some (prefix ++ b::a::tail)).
    { apply IH. now exists prefix,a,b,tail. }
    now rewrite Step.
Qed.

Theorem swap_edit_inverse : forall i ops result,
  swap_edit i ops = Some result -> swap_edit i result = Some ops.
Proof.
  intros * Run. apply swap_edit_exact in Run as (prefix & a & b & tail & Size & -> & -> & Ready).
  apply swap_edit_exact. exists prefix,b,a,tail. rewrite independent_symmetry. auto.
Qed.

Theorem swap_edit_permutation : forall i ops result,
  swap_edit i ops = Some result -> Permutation ops result.
Proof.
  intros * Run. apply swap_edit_exact in Run as (prefix & a & b & tail & _ & -> & -> & _).
  apply Permutation_app_head,perm_swap.
Qed.

Theorem swap_edit_bound : forall i ops, S i >= length ops -> swap_edit i ops = None.
Proof.
  intros i ops Short. destruct (swap_edit i ops) as [result|] eqn:Step; [|reflexivity].
  apply swap_edit_exact in Step as (prefix & a & b & tail & Size & -> & _).
  rewrite length_app in Short. cbn [length] in Short. lia.
Qed.

Theorem swap_edit_replay : forall i ops result, swap_edit i ops = Some result ->
  forall s, replay_caller s ops = replay_caller s result.
Proof.
  intros * Run. apply swap_edit_exact in Run as (prefix & a & b & tail & _ & -> & -> & Ready).
  induction prefix as [|x rest IH];intro s.
  - exact (independent_swap_exact _ _ _ _ Ready).
  - cbn [app replay_caller]. destruct (caller_step s x); [apply IH|reflexivity].
Qed.

Theorem edit_swaps_join : forall left right ops result,
  edit_swaps (left ++ right) ops = Some result <->
  exists mid, edit_swaps left ops = Some mid /\ edit_swaps right mid = Some result.
Proof.
  induction left as [|i rest IH];intros right ops result.
  - cbn [app edit_swaps]. split;[now exists ops|].
    intros (mid & Eq & More). now injection Eq as <-.
  - cbn [app edit_swaps]. destruct (swap_edit i ops) as [mid|]; [apply IH|].
    split;[discriminate|intros (mid & Bad & _);discriminate].
Qed.

Theorem edit_swaps_reverse : forall script ops result,
  edit_swaps script ops = Some result -> edit_swaps (rev script) result = Some ops.
Proof.
  induction script as [|i rest IH];intros ops result Run.
  - injection Run as <-. reflexivity.
  - cbn [edit_swaps] in Run. destruct (swap_edit i ops) as [mid|] eqn:Step; [|discriminate].
    cbn [rev]. apply edit_swaps_join. exists mid. split;[now apply IH|].
    cbn [edit_swaps]. now rewrite (swap_edit_inverse _ _ _ Step).
Qed.

Theorem edit_swaps_sound : forall script ops result, edit_swaps script ops = Some result ->
  Permutation ops result /\ forall s, replay_caller s ops = replay_caller s result.
Proof.
  induction script as [|i rest IH];intros ops result Run.
  - injection Run as <-. split;reflexivity.
  - cbn [edit_swaps] in Run. destruct (swap_edit i ops) as [mid|] eqn:Step;[|discriminate].
    destruct (IH _ _ Run) as [P Same]. split.
    + exact (Permutation_trans (swap_edit_permutation _ _ _ Step) P).
    + intro s. now rewrite (swap_edit_replay _ _ _ Step),Same.
Qed.
