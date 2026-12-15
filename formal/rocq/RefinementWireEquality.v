(* Equality checks compare complete structural observations, never a digest
   or pretty-printed description. Exhausting the bound refuses equality. *)
From Stdlib Require Import List String Bool Arith NArith ZArith.
From CppL Require Import RefinementWire.
Import ListNotations RefinementWire.
Local Open Scope string_scope.
Module WireEquality.
Fixpoint equal_list {A} (eq : A -> A -> bool) xs ys :=
  match xs,ys with
  | [],[] => true
  | x::xs,y::ys => eq x y && equal_list eq xs ys
  | _,_ => false end.
Lemma equal_list_sound : forall A (eq : A -> A -> bool) xs ys,
  (forall x y, eq x y = true -> x = y) -> equal_list eq xs ys = true -> xs = ys.
Proof.
  intros A eq xs. induction xs as [|x xs IH]; intros [|y ys] H E; simpl in E; try discriminate; auto.
  apply andb_true_iff in E as [X Y]. f_equal; auto.
Qed.
Lemma equal_list_refl : forall A (eq : A -> A -> bool) xs,
  (forall x, In x xs -> eq x x = true) -> equal_list eq xs xs = true.
Proof.
  intros A eq xs. induction xs as [|x xs IH]; intro H; simpl; auto.
  apply andb_true_iff. split; [apply H; simpl; auto|apply IH; intros; apply H; simpl; auto].
Qed.
Fixpoint equal (fuel : nat) (a b : datum) : bool :=
  match fuel with
  | O => false
  | S k => match a,b with
    | DRecord x xs,DRecord y ys => String.eqb x y && equal_list (equal k) xs ys
    | DList xs,DList ys => equal_list (equal k) xs ys
    | DNone,DNone => true
    | DSome x,DSome y => equal k x y
    | DNat x,DNat y => N.eqb x y
    | DInt x,DInt y => Z.eqb x y
    | DBool x,DBool y => Bool.eqb x y
    | DBytes xs,DBytes ys => equal_list N.eqb xs ys
    | _,_ => false end
  end.
Theorem equal_sound : forall fuel a b, equal fuel a b = true -> a = b.
Proof.
  induction fuel as [|k IH]; intros a b E; [discriminate|].
  destruct a as [x xs|xs| |x|x|x|x|xs]; destruct b as [y ys|ys| |y|y|y|y|ys];
    simpl in E; try discriminate; try reflexivity.
  - apply andb_true_iff in E as [T F]. apply String.eqb_eq in T. subst. f_equal.
    eapply equal_list_sound; eauto.
  - f_equal. eapply equal_list_sound; eauto.
  - f_equal. now apply IH.
  - f_equal. now apply N.eqb_eq.
  - f_equal. now apply Z.eqb_eq.
  - f_equal. now apply Bool.eqb_true_iff.
  - f_equal. apply (equal_list_sound _ N.eqb); [intros x y H; now apply N.eqb_eq|exact E].
Qed.
Fixpoint self_bounded fuel d :=
  match fuel with
  | O => false
  | S k => match d with
    | DRecord _ xs | DList xs => forallb (self_bounded k) xs
    | DSome x => self_bounded k x
    | _ => true end end.
Theorem equal_reflexive_bounded : forall fuel d,
  self_bounded fuel d = true -> equal fuel d d = true.
Proof.
  induction fuel as [|k IH]; intros d E; [discriminate|].
  destruct d; simpl in *; try reflexivity; try apply N.eqb_refl; try apply Z.eqb_refl;
    try (destruct b; reflexivity); try (apply IH; assumption).
  - rewrite String.eqb_refl. simpl. apply equal_list_refl. intros. apply IH. now apply forallb_forall with (x:=x) in E.
  - apply equal_list_refl. intros. apply IH. now apply forallb_forall with (x:=x) in E.
  - apply equal_list_refl. intros. apply N.eqb_refl.
Qed.
Definition in_list fuel a xs := existsb (equal fuel a) xs.
Lemma in_list_sound : forall fuel a xs, in_list fuel a xs = true -> In a xs.
Proof.
  intros fuel a xs E. apply existsb_exists in E as [x [I E]]. apply equal_sound in E. now subst.
Qed.
Fixpoint unique fuel xs := match xs with [] => true | x::rest => negb (in_list fuel x rest) && unique fuel rest end.
Lemma unique_sound_bounded : forall fuel xs,
  Forall (fun d => self_bounded fuel d = true) xs -> unique fuel xs = true -> NoDup xs.
Proof.
  intros fuel xs H. induction H as [|x xs B H IH]; intro U; simpl in U; [constructor|].
  apply andb_true_iff in U as [N T]. constructor; [|auto]. intro I.
  assert (E : in_list fuel x xs = true).
  { apply existsb_exists. exists x. split; [exact I|now apply equal_reflexive_bounded]. }
  rewrite E in N. discriminate.
Qed.
Definition same_keys fuel a b := equal_list (equal fuel) a b.
Theorem same_keys_exact : forall fuel a b, same_keys fuel a b = true -> a = b.
Proof. unfold same_keys. intros. eapply equal_list_sound; [apply equal_sound|eassumption]. Qed.
End WireEquality.
