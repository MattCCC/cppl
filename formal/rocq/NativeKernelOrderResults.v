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
From CppL Require Import NativeKernelOrderTrace.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


(* Results arrive in execution order. Reinsertion restores parameter
   positions. The inverse selects from the still-unconsumed positions. *)
Fixpoint restore (steps : list nat) (vs : list rv) : list rv :=
  match steps,vs with
  | i::ps,r::rs => put_result i r (restore ps rs)
  | _,_ => vs
  end.

Definition erase_result (i : nat) (xs : list rv) := firstn i xs ++ skipn (S i) xs.

Fixpoint fetch (steps : list nat) (xs : list rv) : list rv :=
  match steps with
  | [] => xs
  | i::ps =>
    match nth_error xs i with
    | None => []
    | Some r => r::fetch ps (erase_result i xs)
    end
  end.

Lemma insert_permutation : forall i r xs, Permutation (put_result i r xs) (r::xs).
Proof.
  intros. unfold put_result.
  pose proof (Permutation_middle (firstn i xs) (skipn i xs) r) as Move.
  rewrite firstn_skipn in Move. now symmetry.
Qed.

Lemma insert_length : forall i r xs, length (put_result i r xs) = S (length xs).
Proof. intros. exact (Permutation_length (insert_permutation i r xs)). Qed.

Lemma select_inserted : forall i r xs, i <= length xs ->
  nth_error (put_result i r xs) i = Some r /\ erase_result i (put_result i r xs) = xs.
Proof.
  induction i as [|i IH];intros r [|x xs] Le;try solve [split;reflexivity].
  - cbn [length] in Le. lia.
  - change (nth_error (put_result i r xs) i = Some r /\
      x::erase_result i (put_result i r xs) = x::xs).
    destruct (IH r xs ltac:(cbn [length] in Le;lia)) as [Hit Rest]. now rewrite Rest.
Qed.

Lemma reinsert_selected : forall i xs r, nth_error xs i = Some r ->
  put_result i r (erase_result i xs) = xs.
Proof.
  induction i as [|i IH];intros [|x xs] r Hit;try discriminate.
  - injection Hit as <-. reflexivity.
  - change (x::put_result i r (erase_result i xs) = x::xs).
    f_equal. exact (IH _ _ Hit).
Qed.

Lemma erase_length : forall i xs, i < length xs -> S (length (erase_result i xs)) = length xs.
Proof.
  intros * Lt. assert (Hit : nth_error xs i <> None) by (now apply nth_error_Some).
  destruct (nth_error xs i) as [x|] eqn:E;[|contradiction].
  rewrite <- (insert_length i x), (reinsert_selected _ _ _ E). reflexivity.
Qed.

Theorem restore_permutation : forall plan vs, Permutation (restore plan vs) vs.
Proof.
  induction plan as [|i ps IH];intros [|r rs];try apply Permutation_refl.
  cbn [restore]. eapply Permutation_trans;[apply insert_permutation|]. constructor. apply IH.
Qed.

Theorem restore_length : forall plan vs, length (restore plan vs) = length vs.
Proof. intros. apply Permutation_length,restore_permutation. Qed.

Theorem fetch_restore : forall plan vs, valid_positions (length vs) plan ->
  fetch plan (restore plan vs) = vs.
Proof.
  induction plan as [|i ps IH];intros [|r rs] Good;try reflexivity.
  - destruct Good as [Bad _]. discriminate.
  - apply plan_step in Good as [Le Good].
    destruct (select_inserted i r (restore ps rs) ltac:(now rewrite restore_length)) as [Hit Rest].
    cbn [fetch restore]. now rewrite Hit,Rest,IH.
Qed.

Theorem restore_fetch : forall plan xs, valid_positions (length xs) plan ->
  restore plan (fetch plan xs) = xs.
Proof.
  induction plan as [|i ps IH];intros [|x xs] Good;try reflexivity.
  - destruct Good as [Bad _]. discriminate.
  - apply plan_step in Good as [Le Good].
    assert (Lt : i < length (x::xs)) by (apply le_n_S;exact Le).
    assert (Hit : nth_error (x::xs) i <> None) by (now apply nth_error_Some).
    cbn [fetch]. destruct (nth_error (x::xs) i) as [r|] eqn:E;[|contradiction].
    cbn [restore]. rewrite IH;[now apply reinsert_selected|].
    pose proof (erase_length _ _ Lt) as Size. cbn [length] in Size.
    injection Size as ->. exact Good.
Qed.

Theorem fetch_permutation : forall plan xs, valid_positions (length xs) plan ->
  Permutation (fetch plan xs) xs.
Proof.
  intros * Good. pose proof (restore_permutation plan (fetch plan xs)) as P.
  rewrite (restore_fetch _ _ Good) in P. now symmetry.
Qed.

Theorem restore_injective : forall plan xs ys, valid_positions (length xs) plan ->
  restore plan xs = restore plan ys -> xs = ys.
Proof.
  intros * Good Equal.
  assert (Size : length xs = length ys) by
    (rewrite <- (restore_length plan xs),<- (restore_length plan ys);now rewrite Equal).
  rewrite <- (fetch_restore plan xs Good),Equal. rewrite Size in Good. now apply fetch_restore.
Qed.
