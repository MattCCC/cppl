(* A rank refers to the current pending list. An edit may pass exactly
   those predecessors that are independent of it. *)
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
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint select_edit i ops :=
  match i,ops with
  | _,[] => None
  | 0,x::tail => Some (x,tail)
  | S k,x::tail =>
      match select_edit k tail with
      | Some (y,rest) => if independent_edits x y then Some (y,x::rest) else None
      | None => None
      end
  end.

Definition can_pass op front := forall x, In x front -> independent_edits x op = true.

Theorem select_edit_exact : forall i ops y rest, select_edit i ops = Some (y,rest) <->
  exists front back, length front = i /\ ops = front ++ y::back /\
    rest = front ++ back /\ can_pass y front.
Proof.
  induction i as [|i IH];intros ops y rest;split.
  - destruct ops as [|x tail];[discriminate|]. intro Hit. injection Hit as -> ->.
    exists [],rest. repeat split. intros z [].
  - intros ([|x front] & back & Size & -> & -> & Pass);[reflexivity|discriminate].
  - destruct ops as [|x tail];[discriminate|]. cbn [select_edit].
    destruct (select_edit i tail) as [[op more]|] eqn:Step; [|discriminate].
    destruct (independent_edits x op) eqn:Allowed;[|discriminate].
    intro Hit. injection Hit as <- <-.
    apply IH in Step as (front & back & Size & -> & -> & Pass).
    exists (x::front),back. cbn [app length]. rewrite Size. repeat split.
    intros z [<-|Member];[exact Allowed|now apply Pass].
  - intros ([|x front] & back & Size & -> & -> & Pass);[discriminate|].
    injection Size as Count. cbn [app select_edit].
    assert (Hit : select_edit i (front ++ y::back) = Some (y,front ++ back)).
    { apply IH. exists front,back. repeat split; [exact Count|].
      intros z Member. apply Pass. now right. }
    now rewrite Hit,(Pass x (or_introl eq_refl)).
Qed.

Theorem select_edit_index : forall i ops y rest, select_edit i ops = Some (y,rest) ->
  nth_error ops i = Some y /\ rest = firstn i ops ++ skipn (S i) ops.
Proof.
  intros * Step. apply select_edit_exact in Step as (front & back & <- & -> & -> & Pass).
  split.
  - rewrite nth_error_app2 by lia. now rewrite Nat.sub_diag.
  - rewrite firstn_app,Nat.sub_diag,firstn_all,firstn_O,app_nil_r,skipn_app.
    assert (Empty : skipn (S (length front)) front = []) by (apply skipn_all2;lia).
    rewrite Empty. replace (S (length front) - length front) with 1 by lia. reflexivity.
Qed.

Theorem selection_size : forall i ops y rest, select_edit i ops = Some (y,rest) ->
  i < length ops /\ length ops = S (length rest).
Proof.
  intros * Step. apply select_edit_exact in Step as (front & back & <- & -> & -> & Pass).
  rewrite !length_app. cbn [length]. lia.
Qed.

Theorem selection_enabled : forall i ops y, nth_error ops i = Some y ->
  ((exists rest, select_edit i ops = Some (y,rest)) <-> can_pass y (firstn i ops)).
Proof.
  intros i ops y At. split.
  - intros [rest Hit]. apply select_edit_exact in Hit as (front & back & <- & -> & _ & Pass).
    now rewrite firstn_app,Nat.sub_diag,firstn_all,firstn_O,app_nil_r.
  - intro Pass. exists (firstn i ops ++ skipn (S i) ops). apply select_edit_exact.
    exists (firstn i ops),(skipn (S i) ops).
    assert (Le : i < length ops) by (apply nth_error_Some;congruence).
    split;[rewrite length_firstn;lia|]. split;[|now split].
    clear -At. revert i At. induction ops as [|x tail IH];intros [|i] At; try discriminate.
    + injection At as ->. reflexivity.
    + cbn [firstn skipn app]. f_equal. exact (IH _ At).
Qed.

Theorem selection_blocked : forall front x middle y tail,
  independent_edits x y = false ->
  select_edit (length (front ++ x::middle)) ((front ++ x::middle) ++ y::tail) = None.
Proof.
  intros * Bad. set (prefix := front ++ x::middle).
  destruct (select_edit (length prefix) (prefix ++ y::tail)) as [[op rest]|] eqn:Step;
    [|reflexivity].
  pose proof (proj1 (select_edit_index _ _ _ _ Step)) as At.
  rewrite nth_error_app2 in At by lia. rewrite Nat.sub_diag in At. injection At as <-.
  assert (Before : can_pass y (firstn (length prefix) (prefix ++ y::tail))).
  { apply (proj1 (selection_enabled _ _ _ (proj1 (select_edit_index _ _ _ _ Step)))).
    now exists rest. }
  rewrite firstn_app,Nat.sub_diag,firstn_all,firstn_O,app_nil_r in Before.
  assert (Member : In x prefix) by (unfold prefix;apply in_or_app;right;now left).
  rewrite (Before x Member) in Bad. discriminate.
Qed.
