(* Rows are read back as canonical pairs even when the new value had
   different object or field labels. All other projections preserve it. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxOperands.
From CppL Require Import NativeKernelSlotReplacement.
Import ListNotations.
Local Open Scope nat_scope.

Definition projected_write st w :=
  match st,w with
  | PRow _, VObj _ [(_,a);(_,b)] => VPair a b
  | _,_ => w
  end.

Theorem row_replacement : forall i w order k t rows changed,
  step_set (PRow i) w (VMap order k t rows) = Some changed ->
  exists tag f a g b updated, w = VObj tag [(f,a);(g,b)] /\
    changed = VMap order k t updated /\ list_set i (a,b) rows = Some updated.
Proof.
  intros * Step. destruct w; try discriminate.
  match goal with
  | H : step_set _ (VObj _ ?fs) _ = _ |- _ =>
      destruct fs as [|[f a] [|[g b] [|other tail]]]; try discriminate
  end.
  cbn [step_set] in Step. destruct (list_set i (a,b) rows) as [updated|] eqn:SetAt;
    [|discriminate]. injection Step as <-. repeat eexists; eauto.
Qed.

Theorem selector_replacement : forall st w v changed,
  step_set st w v = Some changed -> forall q,
  step_get q changed =
    if step_same q st then Some (projected_write st w) else step_get q v.
Proof.
  intros st w v changed Step q.
  destruct st as [f|i|i| | | |i|];
    destruct v as [ki z|tag z|str|c fs|t xs|t opt|t e ok y|u|j y|own|shared|
      order k t rows|ptr|ref|p first count|p i0|cmp|xs| | |ki]; try discriminate.
  - cbn [step_set] in Step. destruct (field_set f w fs) as [updated|] eqn:Fields;[|discriminate].
    injection Step as <-. destruct q;try reflexivity. exact (field_replacement _ _ _ _ Fields _).
  - cbn [step_set] in Step. destruct (Nat.eqb i j) eqn:Test;[|discriminate].
    apply Nat.eqb_eq in Test. subst j. injection Step as <-.
    destruct q as [|index| | | | | |];try reflexivity.
    cbn [step_get step_same projected_write]. now destruct (Nat.eqb index i).
  - cbn [step_set] in Step. destruct (list_set i w xs) as [updated|] eqn:Items;[|discriminate].
    injection Step as <-. destruct q;try reflexivity. exact (list_replacement _ _ _ _ _ Items _).
  - destruct opt;[|discriminate]. injection Step as <-. now destruct q.
  - destruct ok;[|discriminate]. injection Step as <-. now destruct q.
  - destruct ok;[discriminate|]. injection Step as <-. now destruct q.
  - destruct own;[|discriminate]. injection Step as <-. now destruct q.
  - destruct (row_replacement _ _ _ _ _ _ _ Step)
      as (tag & f & a & g & b & updated & -> & -> & Items).
    destruct q as [| | | | | |index|]; try reflexivity.
    cbn [step_get step_same projected_write].
    rewrite (list_replacement _ _ _ _ _ Items index). now destruct (Nat.eqb index i).
Qed.

Theorem selector_readback : forall st w v changed, step_set st w v = Some changed ->
  step_get st changed = Some (projected_write st w).
Proof.
  intros * Hit. rewrite (selector_replacement _ _ _ _ Hit).
  now rewrite (proj2 (step_same_iff st st) eq_refl).
Qed.

Theorem selector_sibling : forall st w v changed, step_set st w v = Some changed ->
  forall q, q <> st -> step_get q changed = step_get q v.
Proof.
  intros * Hit q Ne. rewrite (selector_replacement _ _ _ _ Hit).
  destruct (step_same q st) eqn:Test;[|reflexivity]. apply step_same_iff in Test. contradiction.
Qed.

Theorem selector_stable_pair : forall st a b w changed,
  step_set st w (VPair a b) = Some changed -> exists x y, changed = VPair x y.
Proof.
  intros * Hit. destruct st as [f| | | | | | |];try discriminate.
  cbn [VPair step_set] in Hit.
  destruct (field_set f w [(s_first,a);(s_second,b)]) as [fields|] eqn:SetAt;[|discriminate].
  injection Hit as <-. destruct (pair_shape_preserved _ _ _ _ _ SetAt) as (x & y & ->).
  now exists x,y.
Qed.

Theorem selector_row_shape : forall i v x, step_get (PRow i) v = Some x ->
  exists a b, x = VPair a b.
Proof.
  intros * Hit. destruct v; try discriminate.
  cbn [step_get] in Hit.
  match type of Hit with context [nth_error ?xs i] => destruct (nth_error xs i) as [[a b]|] end;
    [|discriminate]. injection Hit as <-. now exists a,b.
Qed.

Example unlabeled_row : forall k t a b x y,
  step_set (PRow 0) (VObj s_first [(s_second,a);(s_first,b)])
    (VMap None k t [(x,y)]) = Some (VMap None k t [(a,b)]) /\
  step_get (PRow 0) (VMap None k t [(a,b)]) = Some (VPair a b) /\
  VPair a b <> VObj s_first [(s_second,a);(s_first,b)].
Proof. intros. split;[reflexivity|]. split;[reflexivity|discriminate]. Qed.
