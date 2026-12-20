(* The rank plan for a reachable edit order is unique, even when
   commands repeat. Its compilation is a shortest legal swap script. *)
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
From CppL Require Import NativeKernelEditPlanCoverage NativeKernelResidualSwap.
Import ListNotations.
Local Open Scope nat_scope.

Lemma independent_irreflexive : forall x, independent_edits x x = false.
Proof.
  intros [v|key|b p v|E ds reply];try reflexivity.
  unfold independent_edits,misses_place. rewrite Nat.eqb_refl.
  assert (Same : divergent (path p) (path p) = false).
  { rewrite <- not_true_iff_false,divergent_exact. unfold NativeKernelPathOrder.apart_paths. intros [Apart _].
    apply (Apart []). now rewrite app_nil_r. }
  now rewrite Same,!andb_false_r.
Qed.

Theorem selection_unique : forall ops i j y xs ys,
  select_edit i ops = Some (y,xs) -> select_edit j ops = Some (y,ys) ->
  i = j /\ xs = ys.
Proof.
  induction ops as [|x tail IH];intros [|i] [|j] y xs ys Left Right;try discriminate.
  - cbn [select_edit] in Left,Right. split;congruence.
  - injection Left as -> ->. apply select_successor in Right as (more & _ & Pass & _).
    rewrite independent_irreflexive in Pass. discriminate.
  - injection Right as -> ->. apply select_successor in Left as (more & _ & Pass & _).
    rewrite independent_irreflexive in Pass. discriminate.
  - apply select_successor in Left as (l & -> & _ & A).
    apply select_successor in Right as (r & -> & _ & B).
    destruct (IH _ _ _ _ _ A B) as [-> ->]. now split.
Qed.

Theorem edit_plan_unique : forall first second ops result,
  order_edits first ops = Some result -> order_edits second ops = Some result -> first = second.
Proof.
  induction first as [|i first IH];intros [|j second] ops result A B.
  - reflexivity.
  - pose proof (proj1 (plan_well_formed _ _ _ A)).
    pose proof (proj1 (plan_well_formed _ _ _ B)). cbn [length] in *. lia.
  - pose proof (proj1 (plan_well_formed _ _ _ A)).
    pose proof (proj1 (plan_well_formed _ _ _ B)). cbn [length] in *. lia.
  - apply plan_step in A as (x & front & xs & One & -> & Earlier).
    apply plan_step in B as (y & back & ys & Two & Eq & Later). injection Eq as <- <-.
    destruct (selection_unique _ _ _ _ _ _ One Two) as [-> ->].
    now rewrite (IH _ _ _ Earlier Later).
Qed.

Theorem edit_order_compression : forall result script ops,
  edit_swaps script ops = Some result ->
  exists plan, order_edits plan ops = Some result /\ length (compile_edits plan) <= length script.
Proof.
  induction result as [|x tail IH];intros script ops Run.
  - pose proof (proj1 (edit_swaps_sound _ _ _ Run)) as Perm.
    apply Permutation_sym,Permutation_nil in Perm. subst ops. exists [].
    split; [reflexivity|cbn [length compile_edits];lia].
  - destruct (head_residual _ _ _ _ Run) as (rank & pending & rest & Step & More & Bound).
    destruct (IH _ _ More) as (plan & Hit & Cost).
    exists (rank::plan). split.
    + apply plan_step. now exists x,pending,tail.
    + cbn [compile_edits]. rewrite length_app,length_map,front_script_size. lia.
Qed.

Theorem edit_plan_minimum : forall ops result plan,
  order_edits plan ops = Some result ->
  edit_swaps (compile_edits plan) ops = Some result /\
  forall script, edit_swaps script ops = Some result ->
    length (compile_edits plan) <= length script.
Proof.
  intros * Run. split;[now apply plan_compiled|]. intros script Done.
  destruct (edit_order_compression _ _ _ Done) as (other & Same & Bound).
  now rewrite (edit_plan_unique _ _ _ _ Run Same).
Qed.

Theorem optimal_edit_length : forall ops result plan,
  order_edits plan ops = Some result ->
  forall n, (exists script, edit_swaps script ops = Some result /\ length script <= n) <->
    fold_right Nat.add 0 plan <= n.
Proof.
  intros * Run n. rewrite <- plan_cost. destruct (edit_plan_minimum _ _ _ Run) as [Done Best].
  split.
  - intros (script & Hit & Size). specialize (Best _ Hit). lia.
  - intros Size. now exists (compile_edits plan).
Qed.

Theorem zero_edit_distance : forall ops result plan, order_edits plan ops = Some result ->
  (length (compile_edits plan) = 0 <-> ops = result).
Proof.
  intros * Run. destruct (edit_plan_minimum _ _ _ Run) as [Done Best]. split.
  - intros Zero. destruct (compile_edits plan); [|discriminate]. injection Done as Eq. exact Eq.
  - intros Eq. subst result. specialize (Best [] eq_refl). cbn [length] in Best. lia.
Qed.

Theorem reverse_edit_distance : forall ops result plan, order_edits plan ops = Some result ->
  exists other, order_edits other result = Some ops /\
    length (compile_edits other) = length (compile_edits plan).
Proof.
  intros * Run. destruct (edit_plan_minimum _ _ _ Run) as [Done Best].
  destruct (edit_order_compression _ _ _ (edit_swaps_reverse _ _ _ Done)) as (other & Back & Size).
  exists other. split;[exact Back|].
  pose proof (Best _ (edit_swaps_reverse _ _ _ (plan_compiled _ _ _ Back))) as Lower.
  rewrite !length_rev in *. lia.
Qed.
