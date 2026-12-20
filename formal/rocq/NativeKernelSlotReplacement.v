(* The primitive updates used by path_set. A field lookup selects
   the first occurrence of its name, including in malformed objects. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeCxxValue NativeCxxMachine NativeCxxOperands.
Import ListNotations.
Local Open Scope nat_scope.

Theorem list_replacement : forall A i (v : A) xs ys, list_set i v xs = Some ys ->
  forall j, nth_error ys j = if Nat.eqb j i then Some v else nth_error xs j.
Proof.
  intros A i. induction i as [|i IH];intros v [|x xs] ys Hit j;try discriminate.
  - injection Hit as <-. now destruct j.
  - cbn [list_set] in Hit. destruct (list_set i v xs) as [tail|] eqn:SetAt; [|discriminate].
    injection Hit as <-. destruct j as [|j]; [reflexivity|]. exact (IH _ _ _ SetAt j).
Qed.

Theorem list_replacement_exists : forall A i (v : A) xs,
  (exists ys, list_set i v xs = Some ys) <-> i < length xs.
Proof.
  intros A i. induction i as [|i IH]; intros v [|x xs]; cbn [list_set length].
  - split; [intros [ys Bad]; discriminate|lia].
  - split; [intros;lia|intros;now exists (v::xs)].
  - split; [intros [ys Bad]; discriminate|lia].
  - assert (Bounded : (exists ys, list_set i v xs = Some ys) <-> S i < S (length xs)).
    { rewrite IH. lia. } split.
    + destruct (list_set i v xs) as [tail|] eqn:Step; [|intros [ys Bad];discriminate].
      intros _. apply (proj1 Bounded). now exists tail.
    + intros Bound. apply (proj2 Bounded) in Bound as [tail Step].
      rewrite Step. now exists (x::tail).
Qed.

Theorem list_replacement_identity : forall A i (v : A) xs, nth_error xs i = Some v ->
  list_set i v xs = Some xs.
Proof.
  intros A i. induction i as [|i IH]; intros v [|x xs] At; try discriminate.
  - injection At as ->. reflexivity.
  - cbn [list_set]. rewrite (IH _ _ At). reflexivity.
Qed.

Theorem field_replacement : forall f v fields changed,
  field_set f v fields = Some changed ->
  forall g, field_get g changed = if Pos.eqb g f then Some v else field_get g fields.
Proof.
  intros f v fields. induction fields as [|[key x] tail IH];intros changed Hit g; [discriminate|].
  cbn [field_set] in Hit. destruct (Pos.eqb f key) eqn:Here.
  - apply Pos.eqb_eq in Here. subst key. injection Hit as <-.
    cbn [field_get]. now destruct (Pos.eqb g f).
  - destruct (field_set f v tail) as [rest|] eqn:More;[|discriminate].
    injection Hit as <-. cbn [field_get]. rewrite (IH _ eq_refl g).
    destruct (Pos.eqb g key) eqn:Test; [|reflexivity].
    apply Pos.eqb_eq in Test. subst key. rewrite Pos.eqb_sym,Here. reflexivity.
Qed.

Theorem field_names_preserved : forall f v fields changed,
  field_set f v fields = Some changed -> map fst changed = map fst fields.
Proof.
  intros f v fields. induction fields as [|[key x] tail IH];intros changed Hit; [discriminate|].
  cbn [field_set] in Hit. destruct (Pos.eqb f key).
  - injection Hit as <-. reflexivity.
  - destruct (field_set f v tail) as [rest|] eqn:More;[|discriminate].
    injection Hit as <-. cbn [map]. now rewrite (IH _ eq_refl).
Qed.

Theorem field_replacement_identity : forall f v fields, field_get f fields = Some v ->
  field_set f v fields = Some fields.
Proof.
  intros f v fields. induction fields as [|[key x] tail IH]; intro Hit; [discriminate|].
  cbn [field_set field_get] in *. destruct (Pos.eqb f key).
  - injection Hit as ->. reflexivity.
  - rewrite (IH Hit). reflexivity.
Qed.

Theorem pair_shape_preserved : forall f v a b fields,
  field_set f v [(s_first,a);(s_second,b)] = Some fields ->
  exists x y, fields = [(s_first,x);(s_second,y)].
Proof.
  intros * Step. pose proof (field_names_preserved _ _ _ _ Step) as Shape.
  destruct fields as [|[g x] [|[h y] [|other tail]]]; try discriminate.
  cbn [map fst] in Shape. injection Shape as -> ->. now exists x,y.
Qed.
