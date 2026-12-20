(* Swapping two updates preserves the entire resulting storage. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxOperands.
From CppL Require Import NativeKernelSlotReplacement.
From CppL Require Import NativeKernelSelectorReplacement.
Import ListNotations.
Local Open Scope nat_scope.

Theorem list_overwrite : forall A i (v : A) xs ys, list_set i v xs = Some ys ->
  forall w, list_set i w ys = list_set i w xs.
Proof.
  intros A i. induction i as [|i IH];intros v [|x xs] ys Run w;try discriminate.
  - injection Run as <-. reflexivity.
  - cbn [list_set] in Run. destruct (list_set i v xs) as [tail|] eqn:SetAt;[|discriminate].
    injection Run as <-. cbn [list_set]. now rewrite (IH _ _ _ SetAt).
Qed.

Theorem list_slot_swap : forall A i (u : A) xs first,
  list_set i u xs = Some first ->
  forall j v second, list_set j v xs = Some second -> i <> j ->
  exists both, list_set j v first = Some both /\ list_set i u second = Some both.
Proof.
  intros A i. induction i as [|i IH]; intros u [|x xs] first One [|j] v second Two Ne;
    try discriminate; try contradiction.
  - injection One as <-. cbn [list_set] in Two.
    destruct (list_set j v xs) as [tail|] eqn:At; [|discriminate].
    injection Two as <-. exists (u::tail). cbn [list_set]. now rewrite At.
  - injection Two as <-. cbn [list_set] in One.
    destruct (list_set i u xs) as [tail|] eqn:At;[|discriminate].
    injection One as <-. exists (v::tail). cbn [list_set]. now rewrite At.
  - cbn [list_set] in One,Two.
    destruct (list_set i u xs) as [lefts|] eqn:A1;[|discriminate].
    destruct (list_set j v xs) as [rights|] eqn:A2;[|discriminate].
    injection One as <-. injection Two as <-.
    destruct (IH _ _ _ A1 _ _ _ A2 ltac:(congruence)) as (joined & L & R).
    exists (x::joined). cbn [list_set]. now rewrite L,R.
Qed.

Lemma list_slot_exists : forall A i (v w : A) xs, nth_error xs i = Some v ->
  exists ys, list_set i w xs = Some ys.
Proof.
  intros * Get. apply list_replacement_exists. apply nth_error_Some. congruence.
Qed.

Theorem field_overwrite : forall f v xs ys, field_set f v xs = Some ys ->
  forall w, field_set f w ys = field_set f w xs.
Proof.
  intros f v xs. induction xs as [|[key x] xs IH]; intros ys Run w; [discriminate|].
  cbn [field_set] in Run |- *. destruct (Pos.eqb f key) eqn:Test.
  - injection Run as <-. cbn [field_set]. now rewrite Test.
  - destruct (field_set f v xs) as [tail|] eqn:At;[|discriminate].
    injection Run as <-. cbn [field_set]. now rewrite Test,(IH _ eq_refl).
Qed.

Theorem field_slot_swap : forall xs f u first, field_set f u xs = Some first ->
  forall g v second, field_set g v xs = Some second -> f <> g ->
  exists both, field_set g v first = Some both /\ field_set f u second = Some both.
Proof.
  induction xs as [|[key x] xs IH]; intros f u first One g v second Two Ne;[discriminate|].
  cbn [field_set] in One,Two.
  destruct (Pos.eqb f key) eqn:Left, (Pos.eqb g key) eqn:Right.
  - apply Pos.eqb_eq in Left,Right. congruence.
  - injection One as <-. destruct (field_set g v xs) as [tail|] eqn:At; [|discriminate].
    injection Two as <-. exists ((key,u)::tail). cbn [field_set]. now rewrite Left,Right,At.
  - injection Two as <-. destruct (field_set f u xs) as [tail|] eqn:At;[|discriminate].
    injection One as <-. exists ((key,v)::tail). cbn [field_set]. now rewrite Left,Right,At.
  - destruct (field_set f u xs) as [lefts|] eqn:A1;[|discriminate].
    destruct (field_set g v xs) as [rights|] eqn:A2;[|discriminate].
    injection One as <-. injection Two as <-.
    destruct (IH _ _ _ A1 _ _ _ A2 Ne) as (joined & L & R).
    exists ((key,x)::joined). cbn [field_set]. now rewrite Left,Right,L,R.
Qed.

Theorem field_slot_exists : forall f v w xs, field_get f xs = Some v ->
  exists ys, field_set f w xs = Some ys.
Proof.
  intros f v w xs. induction xs as [|[key x] xs IH]; intros At; [discriminate|].
  cbn [field_get] in At. cbn [field_set]. destruct (Pos.eqb f key).
  - now exists ((key,w)::xs).
  - destruct (IH At) as [ys Step]. rewrite Step. now exists ((key,x)::ys).
Qed.

Theorem row_slot_swap : forall i j order k t rows u v first second,
  step_set (PRow i) u (VMap order k t rows) = Some first ->
  step_set (PRow j) v (VMap order k t rows) = Some second -> i <> j ->
  exists both, step_set (PRow j) v first = Some both /\ step_set (PRow i) u second = Some both.
Proof.
  intros * One Two Ne.
  destruct (row_replacement _ _ _ _ _ _ _ One) as (a & f & x & g & y & lefts & -> & -> & A1).
  destruct (row_replacement _ _ _ _ _ _ _ Two) as (b & h & r & l & s & rights & -> & -> & A2).
  destruct (list_slot_swap _ _ _ _ _ A1 _ _ _ A2 Ne) as (joined & L & R).
  exists (VMap order k t joined). cbn [step_set]. now rewrite L,R.
Qed.
