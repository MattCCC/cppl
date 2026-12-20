From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations
  NativeCxxArgumentOrder NativeCxxOperandSelection.
From CppL Require Import NativeKernelOperandChoice.
From CppL Require Import NativeKernelAdaptiveOrder.
From CppL Require Import NativeKernelScriptedOrder.
From CppL Require Import NativeKernelOrderBallots.
From CppL Require Import NativeKernelOrderCompiler.
From CppL Require Import NativeKernelOrderUniform NativeKernelOrderStability.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Include the attempted position at a blocked or throwing operation. There
   is no position for a continuation that never ran. Indices are relative
   to the remaining list at each step. *)
Fixpoint attempts (pick : next_pick) fuel history us d s : list nat :=
  match fuel,us with
  | S more,head::tail =>
    let '(ls,u,rs) := take_operand (pick history s head tail) head tail in
    length ls ::
    match act u d s with
    | Some (Returned t r) => attempts pick more (r::history) (ls ++ rs) d t
    | _ => []
    end
  | _,_ => []
  end.

Definition itinerary pick us d s := attempts pick (length us) [] us d s.

Definition partial_positions count (steps : list nat) :=
  length steps <= count /\ forall i p, nth_error steps i = Some p -> i + p < count.

Lemma step_empty : forall count, partial_positions count [].
Proof. intros. split;[cbn;lia|intros [|i];discriminate]. Qed.

Lemma step_cons : forall count p steps,
  partial_positions (S count) (p::steps) <-> p <= count /\ partial_positions count steps.
Proof.
  intros. unfold partial_positions. cbn [length]. split.
  - intros [Size Bound]. split.
    + specialize (Bound 0 p eq_refl). lia.
    + split;[lia|]. intros i x Hit. specialize (Bound (S i) x Hit). lia.
  - intros [First [Size Bound]]. split;[lia|].
    intros [|i] x Hit.
    + injection Hit as <-. lia.
    + specialize (Bound i x Hit). lia.
Qed.

Lemma extend_positions : forall count steps,
  partial_positions count steps <->
  valid_positions count (steps ++ List.repeat 0 (count - length steps)).
Proof.
  intros count steps. revert count. induction steps as [|p ps IH];intros n.
  - split;[|intros;apply step_empty]. intros _. cbn [length app]. rewrite Nat.sub_0_r.
    split;[apply repeat_length|]. intros i x Hit.
    assert (Lt : i < length (List.repeat 0 n)).
    { apply nth_error_Some. congruence. }
    rewrite repeat_length in Lt. apply nth_error_In,repeat_spec in Hit. lia.
  - destruct n as [|n].
    + split;intros [Bad _];cbn [length app] in Bad;lia.
    + cbn [app length Nat.sub]. rewrite step_cons,plan_step,IH. reflexivity.
Qed.

Lemma positions_prefix : forall count prefix suffix,
  valid_positions count (prefix ++ suffix) -> partial_positions count prefix.
Proof.
  intros * [Size Limit]. rewrite length_app in Size. split;[lia|].
  intros i x Hit. apply (Limit i). rewrite nth_error_app1;[exact Hit|].
  apply nth_error_Some. congruence.
Qed.

Theorem partial_iff : forall n steps, partial_positions n steps <->
  exists suffix, In (steps ++ suffix) (ballots n).
Proof.
  intros. split.
  - intros Good. exists (List.repeat 0 (n - length steps)).
    now rewrite ballot_membership,<- extend_positions.
  - intros [suffix Inside]. apply ballot_membership in Inside.
    exact (positions_prefix _ _ _ Inside).
Qed.

Theorem attempts_bounded : forall pick fuel history us d s,
  partial_positions (length us) (attempts pick fuel history us d s).
Proof.
  intros pick fuel. induction fuel as [|fuel IH];intros history [|head tail] d s;
    try apply step_empty.
  cbn [length attempts]. destruct (take_operand (pick history s head tail) head tail)
    as [[ls u] rs] eqn:Pick.
  apply step_cons. split.
  - rewrite (proj2 (take_operand_split _ _ _ _ _ _ Pick)). apply Nat.le_min_r.
  - rewrite <- (take_operand_length _ _ _ _ _ _ Pick).
    destruct (act u d s) as [[t r|t e| |]|];try apply step_empty. apply IH.
Qed.

Theorem itinerary_prefix : forall pick us d s,
  exists suffix, In (itinerary pick us d s ++ suffix) (ballots (length us)).
Proof. intros. apply partial_iff. apply attempts_bounded. Qed.

Theorem attempts_budget : forall pick fuel history us d s,
  length (attempts pick fuel history us d s) <= fuel.
Proof.
  intros pick fuel. induction fuel as [|fuel IH];intros history [|head tail] d s;
    try solve [cbn [attempts length];lia].
  cbn [attempts]. destruct (take_operand (pick history s head tail) head tail)
    as [[ls u] rs]. cbn [length]. apply le_n_S.
  destruct (act u d s) as [[t r|t e| |]|];try apply IH;cbn;lia.
Qed.

Theorem attempts_length : forall pick fuel history us d s t r,
  choose_remaining rv pick fuel history us (fun _ => ret r) d s = Some (Returned t r) ->
  length (attempts pick fuel history us d s) = length us.
Proof.
  intros pick fuel. induction fuel as [|fuel IH];intros history [|head tail] d s t r Done;
    try reflexivity;try discriminate.
  cbn [attempts choose_remaining] in *.
  destruct (take_operand (pick history s head tail) head tail) as [[ls u] rs] eqn:Pick.
  unfold advance,chain in Done. destruct (act u d s) as [[w x|w e| |]|];try discriminate.
  cbn [length]. f_equal. rewrite <- (take_operand_length _ _ _ _ _ _ Pick).
  exact (IH _ _ _ _ t r Done).
Qed.
