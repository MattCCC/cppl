(* The rank plan must consume the entire pending list. *)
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
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint order_edits plan ops :=
  match plan with
  | [] => match ops with [] => Some [] | _ => None end
  | i::rest =>
      match select_edit i ops with
      | None => None
      | Some (y,tail) => option_map (cons y) (order_edits rest tail)
      end
  end.

Fixpoint compile_edits plan :=
  match plan with
  | [] => []
  | i::rest => front_script i ++ map S (compile_edits rest)
  end.

Fixpoint ranks_in_range plan :=
  match plan with
  | [] => true
  | i::rest => (i <=? length rest) && ranks_in_range rest
  end.

Theorem plan_step : forall i plan ops result,
  order_edits (i::plan) ops = Some result <->
  exists y rest tail, select_edit i ops = Some (y,rest) /\ result = y::tail /\
    order_edits plan rest = Some tail.
Proof.
  intros. cbn [order_edits]. split.
  - destruct (select_edit i ops) as [[y rest]|]; [|discriminate].
    destruct (order_edits plan rest) as [tail|] eqn:Step; [|discriminate].
    intros Eq. injection Eq as <-. now exists y,rest,tail.
  - intros (y & rest & tail & -> & -> & ->). reflexivity.
Qed.

Theorem plan_compiled : forall plan ops result, order_edits plan ops = Some result ->
  edit_swaps (compile_edits plan) ops = Some result.
Proof.
  induction plan as [|i plan IH];intros ops result Run.
  - destruct ops;[exact Run|discriminate].
  - apply plan_step in Run as (y & rest & tail & Choice & -> & More).
    cbn [compile_edits]. apply edit_swaps_join. exists (y::rest).
    split;[now apply compile_selection|]. apply swaps_skip. now apply IH.
Qed.

Theorem plan_permutation : forall plan ops result, order_edits plan ops = Some result ->
  Permutation ops result.
Proof.
  intros * Run. exact (proj1 (edit_swaps_sound _ _ _ (plan_compiled _ _ _ Run))).
Qed.

Theorem plan_well_formed : forall plan ops result, order_edits plan ops = Some result ->
  length plan = length ops /\ ranks_in_range plan = true.
Proof.
  induction plan as [|i plan IH];intros ops result Run.
  - destruct ops;[now split|discriminate].
  - apply plan_step in Run as (y & rest & tail & Choice & -> & More).
    destruct (IH _ _ More) as [Size Valid]. destruct (selection_size _ _ _ _ Choice) as [Le Count].
    cbn [length ranks_in_range]. rewrite andb_true_iff,Nat.leb_le. split;[lia|now split;auto;lia].
Qed.

Theorem plan_replay : forall plan ops result, order_edits plan ops = Some result ->
  forall s prefix suffix, replay_caller s (prefix ++ ops ++ suffix) =
    replay_caller s (prefix ++ result ++ suffix).
Proof.
  intros * Run s prefix suffix.
  exact (proj2 (edit_swaps_sound _ _ _ (swaps_in_context _ _ _
    (plan_compiled _ _ _ Run) prefix suffix)) s).
Qed.

Theorem plan_history : forall plan ops result, order_edits plan ops = Some result ->
  forall s t, check_history s ops t = check_history s result t.
Proof.
  intros * Run s t. unfold check_history.
  now rewrite (proj2 (edit_swaps_sound _ _ _ (plan_compiled _ _ _ Run))).
Qed.

Theorem identity_edit_plan : forall ops, order_edits (List.repeat 0 (length ops)) ops = Some ops.
Proof.
  induction ops as [|x rest IH];[reflexivity|]. cbn [length List.repeat order_edits select_edit].
  now rewrite IH.
Qed.

Theorem plan_cost : forall plan,
  length (compile_edits plan) = fold_right Nat.add 0 plan.
Proof.
  induction plan as [|i rest IH];[reflexivity|]. cbn [compile_edits fold_right].
  now rewrite length_app,length_map,front_script_size,IH.
Qed.

Theorem plan_cost_bound : forall plan ops result, order_edits plan ops = Some result ->
  2 * length (compile_edits plan) <= length ops * (length ops - 1).
Proof.
  induction plan as [|i plan IH]; intros ops result Run.
  - cbn [compile_edits length]. lia.
  - apply plan_step in Run as (y & rest & tail & Choice & -> & More).
    specialize (IH _ _ More). destruct (selection_size _ _ _ _ Choice) as [Bound Size].
    cbn [compile_edits]. rewrite length_app,length_map,front_script_size. nia.
Qed.
