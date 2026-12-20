From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform
  NativeCxxMachine NativeCxxFrames NativeCxxHeapLogic NativeCxxMaps.
Import ListNotations.
Local Open Scope nat_scope.

(* A normal search result is in range even when comparisons have effects.
   The bound does not require the comparator to implement a strict order. *)
Theorem position_interval : forall less x rows start d s s' i hit,
  position less x rows start d s = Some (Returned s' (i,hit)) ->
  start <= i /\ i <= start + length rows /\ (hit = true -> i < start + length rows).
Proof.
  intros less x rows. induction rows as [|[key val] rows IH]; intros * R.
  - cbn [position ret] in R. injection R as <- <- <-.
    cbn [length]. split; [lia|]. split; [lia|discriminate].
  - cbn [position] in R. unfold chain in R.
    destruct (less key x d s) as [[m before| | |]|] eqn:C; try discriminate.
    cbn [length]. destruct before.
    + destruct (IH _ _ _ _ _ _ R) as [L [U H]]. split; [lia|]. split; [lia|]. intro Yes. specialize (H Yes). lia.
    + destruct (less x key d m) as [[u after| | |]|] eqn:D; try discriminate.
      injection R as <- <- <-. split; [lia|]. split; [lia|]. intro. lia.
Qed.

Lemma position_at_hit : forall less x rows d s s' i,
  position less x rows 0 d s = Some (Returned s' (i,true)) ->
  exists row, nth_error rows i = Some row.
Proof.
  intros * Run. destruct (position_interval _ _ _ _ _ _ _ _ _ Run) as [_ [_ Lt]].
  specialize (Lt eq_refl). cbn [Nat.add] in Lt.
  apply nth_error_Some in Lt. destruct (nth_error rows i); [eauto|contradiction].
Qed.

Lemma position_at_miss : forall less x rows d s s' i,
  position less x rows 0 d s = Some (Returned s' (i,false)) -> i <= length rows.
Proof.
  intros * Run. exact (proj1 (proj2 (position_interval _ _ _ _ _ _ _ _ _ Run))).
Qed.

Theorem insertion_position : forall less x y rows d s s' i,
  position less x rows 0 d s = Some (Returned s' (i,false)) ->
  nth_error (insert_at i (x,y) rows) i = Some (x,y) /\
  length (insert_at i (x,y) rows) = S (length rows).
Proof.
  intros * Run. split; [apply nth_insert_at|apply length_insert_at];
    eapply position_at_miss; exact Run.
Qed.

Theorem erased_position_length : forall less x rows d s s' i,
  position less x rows 0 d s = Some (Returned s' (i,true)) ->
  S (length (remove_at i rows)) = length rows.
Proof.
  intros * Run. apply length_remove_at.
  exact (proj2 (proj2 (position_interval _ _ _ _ _ _ _ _ _ Run)) eq_refl).
Qed.
