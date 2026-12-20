From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Compilation depends on positions alone, even for effectful operands. *)
Fixpoint read_plan (plan : list nat) (us : list operand) : list operand :=
  match plan,us with
  | i::ps,head::tail =>
      let '(ls,u,rs) := take_operand i head tail in
      u::read_plan ps (ls ++ rs)
  | _,_ => us
  end.

Fixpoint compile_plan (A : Type) (plan : list nat) (us : list operand) : evaluation A :=
  match plan,us with
  | i::ps,head::tail =>
      let '(ls,u,rs) := take_operand i head tail in
      advance A ls u (fun _ => compile_plan A ps (ls ++ rs))
  | _,_ => in_turn false us
  end.

Theorem compiled_arrangement : forall A plan us,
  arranged A us (read_plan plan us) (compile_plan A plan us).
Proof.
  intros A plan. induction plan as [|i ps IH];intros us;[apply source_order|].
  destruct us as [|head tail];[apply source_order|].
  cbn [read_plan compile_plan].
  destruct (take_operand i head tail) as [[ls u] rs] eqn:Pick.
  rewrite (proj1 (take_operand_split _ _ _ _ _ _ Pick)).
  exact (choose_argument A ls u rs _ _ (IH (ls ++ rs))).
Qed.

Theorem plan_permutation : forall plan us, Permutation (read_plan plan us) us.
Proof.
  intros. exact (arrangement_permutation rv _ _ _ (compiled_arrangement rv plan us)).
Qed.

Theorem positions_run : forall A plan us,
  valid_positions (length us) plan ->
  forall pick history, follows pick (length history) plan ->
  forall k d s, choose_remaining A pick (length us) history us k d s =
    compile_plan A plan us k d s.
Proof.
  intros A plan. induction plan as [|i ps IH];intros [|head tail] Good pick history Policy k d s;
    try reflexivity;try solve [destruct Good as [Bad _];discriminate].
  apply plan_step in Good. destruct Good as [Range Good].
  cbn [choose_remaining compile_plan length].
  rewrite (Policy 0 i eq_refl history s head tail ltac:(lia)).
  destruct (take_operand i head tail) as [[ls u] rs] eqn:Pick.
  pose proof (take_operand_length _ _ _ _ _ _ Pick) as Size.
  unfold advance,chain. destruct (act u d s) as [[t r|t e| |]|];try reflexivity.
  rewrite <- Size. apply IH;[now rewrite Size|].
  exact (follows_next _ _ _ _ Policy).
Qed.

Theorem compiled_replay : forall A plan us, valid_positions (length us) plan ->
  forall k d s, adaptive_order A (scripted plan) us k d s = compile_plan A plan us k d s.
Proof.
  intros A plan us Good. exact (positions_run A plan us Good _ [] (script_follows plan)).
Qed.

Theorem compiled_surjection : forall A us order run, arranged A us order run ->
  exists plan, valid_positions (length us) plan /\ read_plan plan us = order /\
  forall k d s, compile_plan A plan us k d s = run k d s.
Proof.
  intros * Arr. induction Arr as [|ls u rs order run Tail IH].
  - exists []. split;[apply plan_zero;reflexivity|]. split;reflexivity.
  - destruct IH as (ps & Good & Order & Same).
    exists (length ls::ps).
    assert (Size : length (ls ++ u::rs) = S (length (ls ++ rs))).
    { rewrite !length_app. cbn [length]. lia. }
    split.
    + rewrite Size,plan_step. split;[rewrite length_app;lia|exact Good].
    + remember (ls ++ u::rs) as us eqn:Split. destruct us as [|head tail];[discriminate|].
      cbn [read_plan compile_plan]. rewrite (take_at_position _ _ _ _ _ Split),Order.
      split;[reflexivity|]. intros k d s. unfold advance,chain.
      destruct (act u d s) as [[t r|t e| |]|];try reflexivity. apply Same.
Qed.

Theorem ballot_covers_order : forall order us, Permutation order us ->
  exists plan, In plan (ballots (length us)) /\ read_plan plan us = order.
Proof.
  intros order us Perm. destruct (every_order rv order us Perm) as [run Run].
  destruct (compiled_surjection _ _ _ _ Run) as (plan & Good & Same & _).
  exists plan. split;[now apply ballot_membership|assumption].
Qed.

Theorem adaptive_ballot : forall A pick us d s,
  exists plan, In plan (ballots (length us)) /\
  forall k, adaptive_order A pick us k d s = compile_plan A plan us k d s.
Proof.
  intros. destruct (adaptive_arranged A pick us d s) as (order & run & Arr & _ & Run).
  destruct (compiled_surjection _ _ _ _ Arr) as (plan & Good & _ & Same).
  exists plan. split;[now apply ballot_membership|]. intros k. now rewrite Run,Same.
Qed.
