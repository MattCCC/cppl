(* Pull one selected instruction back through a swap. The residual
   script either performs the same exchange or omits it when the
   selected instruction was itself one of the neighbours. *)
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
From CppL Require Import NativeKernelCallerSwaps.
From CppL Require Import NativeKernelSwapCoverage.
From CppL Require Import NativeKernelEditSelection.
From CppL Require Import NativeKernelEditFront.
From CppL Require Import NativeKernelEditPlan.
Import ListNotations.
Local Open Scope nat_scope.

Theorem select_successor : forall i x xs y rest,
  select_edit (S i) (x::xs) = Some (y,rest) <->
  exists tail, rest = x::tail /\ independent_edits x y = true /\
    select_edit i xs = Some (y,tail).
Proof.
  intros. cbn [select_edit]. split.
  - destruct (select_edit i xs) as [[op more]|];[|discriminate].
    destruct (independent_edits x op) eqn:OK;[|discriminate].
    intro Eq. injection Eq as <- <-. now exists more.
  - intros (tail & -> & OK & Step). now rewrite Step,OK.
Qed.

Lemma selection_cross_pair : forall a b tail, independent_edits a b = true ->
  forall i y rest, select_edit i (b::a::tail) = Some (y,rest) ->
  exists j pending script, select_edit j (a::b::tail) = Some (y,pending) /\
    edit_swaps script pending = Some rest /\ j + length script <= i + 1.
Proof.
  intros a b tail Apart [|[|i]] y rest Run.
  - injection Run as <- <-. exists 1,(a::tail),[]. cbn [select_edit]. rewrite Apart. split;[reflexivity|]. split;[reflexivity|]. cbn [length]. lia.
  - apply select_successor in Run as (more & -> & Pass & Step).
    injection Step as <- <-. exists 0,(b::tail),[]. repeat split;try reflexivity;cbn [length];lia.
  - apply select_successor in Run as (more & -> & PassB & Step).
    apply select_successor in Step as (last & -> & PassA & Choice).
    exists (S (S i)),(a::b::last),[0]. split.
    + apply select_successor. exists (b::last). split; [reflexivity|]. split;[exact PassA|].
      apply select_successor. now exists last.
    + cbn [edit_swaps swap_edit]. rewrite Apart. split;[reflexivity|cbn [length];lia].
Qed.

Theorem selection_before_swap : forall k ops next, swap_edit k ops = Some next ->
  forall i y rest, select_edit i next = Some (y,rest) ->
  exists j pending script, select_edit j ops = Some (y,pending) /\
    edit_swaps script pending = Some rest /\ j + length script <= i + 1.
Proof.
  induction k as [|k IH];intros ops next Swap i y rest Choice.
  - destruct ops as [|a [|b tail]];try discriminate. cbn [swap_edit] in Swap.
    destruct (independent_edits a b) eqn:Apart;[|discriminate].
    injection Swap as <-. exact (selection_cross_pair _ _ _ Apart _ _ _ Choice).
  - destruct ops as [|x xs];[discriminate|]. cbn [swap_edit] in Swap.
    destruct (swap_edit k xs) as [ys|] eqn:Step; [|discriminate].
    injection Swap as <-. destruct i as [|i].
    + injection Choice as <- <-. exists 0,xs,[k]. cbn [edit_swaps]. now rewrite Step.
    + apply select_successor in Choice as (tail & -> & Pass & At).
      destruct (IH _ _ Step _ _ _ At) as (j & pending & script & Hit & Run & Size).
      exists (S j),(x::pending),(map S script). split.
      * apply select_successor. now exists pending.
      * rewrite length_map. split;[now apply swaps_skip|lia].
Qed.

Theorem selection_before_swaps : forall script ops result, edit_swaps script ops = Some result ->
  forall i y rest, select_edit i result = Some (y,rest) ->
  exists j pending residual, select_edit j ops = Some (y,pending) /\
    edit_swaps residual pending = Some rest /\ j + length residual <= i + length script.
Proof.
  induction script as [|k script IH];intros ops result Run i y rest Choice.
  - injection Run as <-. exists i,rest,[]. split;[exact Choice|split;[reflexivity|cbn [length];lia]].
  - cbn [edit_swaps] in Run. destruct (swap_edit k ops) as [mid|] eqn:Swap;[|discriminate].
    destruct (IH _ _ Run _ _ _ Choice) as (j & tail & later & Hit & Last & Bound).
    destruct (selection_before_swap _ _ _ Swap _ _ _ Hit)
      as (rank & pending & first & Head & Next & Size).
    exists rank,pending,(first ++ later). split;[exact Head|]. split.
    + apply edit_swaps_join. now exists tail.
    + rewrite length_app. cbn [length]. lia.
Qed.

Theorem head_residual : forall script ops y rest, edit_swaps script ops = Some (y::rest) ->
  exists j pending residual, select_edit j ops = Some (y,pending) /\
    edit_swaps residual pending = Some rest /\ j + length residual <= length script.
Proof.
  intros * Run. exact (selection_before_swaps _ _ _ Run 0 y rest eq_refl).
Qed.

Theorem swaps_as_plan : forall result script ops, edit_swaps script ops = Some result ->
  exists plan, order_edits plan ops = Some result.
Proof.
  induction result as [|y rest IH];intros script ops Run.
  - pose proof (proj1 (edit_swaps_sound _ _ _ Run)) as Perm.
    apply Permutation_sym,Permutation_nil in Perm. subst ops. now exists [].
  - destruct (head_residual _ _ _ _ Run) as (i & pending & residual & Choice & More & _).
    destruct (IH _ _ More) as [plan Valid].
    exists (i::plan). apply plan_step. now exists y,pending,rest.
Qed.

Theorem mixed_order_coverage : forall ops result,
  (exists plan, order_edits plan ops = Some result) <->
  (exists script, edit_swaps script ops = Some result).
Proof.
  intros. split.
  - intros [plan Valid]. exists (compile_edits plan). now apply plan_compiled.
  - intros [script Run]. exact (swaps_as_plan _ _ _ Run).
Qed.
