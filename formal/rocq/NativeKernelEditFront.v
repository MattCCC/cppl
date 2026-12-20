(* The compiler moves a selected edit to the front by adjacent swaps.
   It leaves the rank of every remaining edit relative to its peers. *)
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
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint front_script n :=
  match n with
  | 0 => []
  | S k => map S (front_script k) ++ [0]
  end.

Theorem front_script_size : forall n, length (front_script n) = n.
Proof.
  induction n;[reflexivity|]. cbn [front_script]. rewrite length_app,length_map,IHn.
  cbn [length]. lia.
Qed.

Theorem front_script_bounds : forall n j, In j (front_script n) <-> j < n.
Proof.
  induction n as [|n IH];intros j; [split;[contradiction|lia]|].
  cbn [front_script]. rewrite in_app_iff,in_map_iff. cbn [In]. split.
  - intros [(k & <- & At)|[<-|[]]];[apply IH in At|];lia.
  - intro Lt. destruct j as [|k]; [right;now left|]. left. exists k.
    split;[reflexivity|]. apply IH. lia.
Qed.

Theorem compile_selection : forall n ops y rest, select_edit n ops = Some (y,rest) ->
  edit_swaps (front_script n) ops = Some (y::rest).
Proof.
  induction n as [|n IH];intros [|x tail] y rest Hit;try discriminate.
  - injection Hit as -> ->. reflexivity.
  - cbn [select_edit] in Hit.
    destruct (select_edit n tail) as [[op more]|] eqn:Step; [|discriminate].
    destruct (independent_edits x op) eqn:Pass;[|discriminate].
    injection Hit as <- <-. cbn [front_script]. apply edit_swaps_join.
    exists (x::op::more). split;[apply swaps_skip;now apply IH|].
    cbn [edit_swaps swap_edit]. now rewrite Pass.
Qed.

Theorem front_script_reflects : forall n ops result, n < length ops ->
  edit_swaps (front_script n) ops = Some result ->
  exists y rest, result = y::rest /\ select_edit n ops = Some (y,rest).
Proof.
  induction n as [|n IH]; intros [|x tail] result Bound Done; cbn [length] in Bound;try lia.
  - injection Done as <-. now exists x,tail.
  - cbn [front_script] in Done. apply edit_swaps_join in Done as (mid & First & Last).
    assert (Smaller : n < length tail) by lia.
    assert (Lift : forall script, edit_swaps (map S script) (x::tail) = Some mid ->
      exists xs, mid = x::xs /\ edit_swaps script tail = Some xs).
    { clear First Last Bound Smaller IH. intros script. revert tail mid. induction script as [|j rest Rec];intros tail mid Part.
      - injection Part as <-. now exists tail.
      - cbn [map edit_swaps swap_edit] in Part.
        destruct (swap_edit j tail) as [next|] eqn:Change;[|discriminate].
        destruct (Rec _ _ Part) as (xs & -> & More). exists xs. cbn [edit_swaps]. now rewrite Change. }
    destruct (Lift _ First) as (xs & -> & More).
    destruct (IH _ _ Smaller More) as (y & rest & -> & Hit).
    cbn [edit_swaps swap_edit] in Last. destruct (independent_edits x y) eqn:Pass;[|discriminate].
    injection Last as <-. exists y,(x::rest). cbn [select_edit]. now rewrite Hit,Pass.
Qed.

Theorem selection_permutation : forall n ops y rest, select_edit n ops = Some (y,rest) ->
  Permutation ops (y::rest).
Proof.
  intros * Step. exact (proj1 (edit_swaps_sound _ _ _ (compile_selection _ _ _ _ Step))).
Qed.

Theorem selection_replay : forall n ops y rest, select_edit n ops = Some (y,rest) ->
  forall s, replay_caller s ops = replay_caller s (y::rest).
Proof.
  intros * Step. exact (proj2 (edit_swaps_sound _ _ _ (compile_selection _ _ _ _ Step))).
Qed.
