(* A lossless, typed wire vocabulary for observations of the native compiler.
   Tags identify constructor names, not hashes or presentation strings. A wire
   observation does not authorize compilation. The consumer must check shape,
   decode the meaning and establish the corresponding semantic obligations. *)
From Stdlib Require Import List String Bool Arith NArith ZArith Ascii Lia.
Import ListNotations.
Local Open Scope string_scope.

Module RefinementWire.
Inductive datum : Type :=
| DRecord : string -> list datum -> datum
| DList : list datum -> datum
| DNone : datum
| DSome : datum -> datum
| DNat : N -> datum
| DInt : Z -> datum
| DBool : bool -> datum
| DBytes : list N -> datum.

Definition valid_byte (x : N) := (x <? 256)%N.
Fixpoint decode_bytes (xs : list N) : option string :=
  match xs with
  | [] => Some EmptyString
  | x::rest => if valid_byte x then
      option_map (String (ascii_of_nat (N.to_nat x))) (decode_bytes rest)
      else None
  end.
Fixpoint encode_bytes (s : string) : list N :=
  match s with
  | EmptyString => []
  | String c rest => N.of_nat (nat_of_ascii c)::encode_bytes rest
  end.
Lemma decode_bytes_encode : forall s, decode_bytes (encode_bytes s) = Some s.
Proof.
  induction s as [|c s IH]; cbn [decode_bytes encode_bytes]; [reflexivity|].
  unfold valid_byte. assert (B : (N.of_nat (nat_of_ascii c) <? 256)%N = true).
  { apply N.ltb_lt. pose proof (nat_ascii_bounded c). lia. }
  rewrite B, Nat2N.id, ascii_nat_embedding, IH. reflexivity.
Qed.
Lemma decode_bytes_valid : forall xs s, decode_bytes xs = Some s -> Forall (fun n => (n < 256)%N) xs.
Proof.
  induction xs as [|x xs IH]; intros s E; cbn [decode_bytes] in E; [constructor|].
  destruct (valid_byte x) eqn:B; [|discriminate].
  destruct (decode_bytes xs) as [rest|] eqn:R; [|discriminate].
  constructor; [now apply N.ltb_lt|eapply IH; reflexivity].
Qed.
Definition natural d := match d with DNat n => Some (N.to_nat n) | _ => None end.
Definition integer d := match d with DInt n => Some n | _ => None end.
Definition boolean d := match d with DBool b => Some b | _ => None end.
Definition bytes d := match d with DBytes xs => decode_bytes xs | _ => None end.
Definition sequence d := match d with DList xs => Some xs | _ => None end.
Definition fields tag d := match d with DRecord k xs => if String.eqb k tag then Some xs else None | _ => None end.
Definition field tag n d := match fields tag d with Some xs => nth_error xs n | None => None end.
Definition bind {A B} (x : option A) (f : A -> option B) : option B :=
  match x with Some a => f a | None => None end.
Definition pair {A B} (x : option A) (y : option B) : option (A*B) :=
  bind x (fun a => option_map (fun b => (a,b)) y).
Local Notation "x <- a ;; b" := (bind a (fun x => b)) (at level 100, a at next level, right associativity).
Fixpoint decode_list {A} (f : datum -> option A) xs : option (list A) :=
  match xs with
  | [] => Some []
  | x::rest => a <- f x ;; ys <- decode_list f rest ;; Some (a::ys)
  end.
Definition list_of {A} (f : datum -> option A) (d : datum) := bind (sequence d) (decode_list f).
Definition optional {A} (f : datum -> option A) (d : datum) : option (option A) :=
  match d with DNone => Some None | DSome x => option_map Some (f x) | _ => None end.

Lemma fields_exact : forall tag d xs, fields tag d = Some xs <-> d = DRecord tag xs.
Proof.
  intros tag d xs. destruct d as [name ys| | | | | | |]; simpl; try (split; discriminate).
  destruct (String.eqb name tag) eqn:B.
  - apply String.eqb_eq in B. subst name. split; congruence.
  - apply String.eqb_neq in B. split; [discriminate|congruence].
Qed.
Lemma field_exact : forall tag d n v, field tag n d = Some v ->
  exists xs, d = DRecord tag xs /\ nth_error xs n = Some v.
Proof.
  intros tag d n v E. unfold field in E. destruct (fields tag d) as [xs|] eqn:F; [|discriminate].
  apply fields_exact in F. exists xs. auto.
Qed.
Lemma decode_list_exact : forall A (f : datum -> option A) xs ys,
  decode_list f xs = Some ys <-> Forall2 (fun x y => f x = Some y) xs ys.
Proof.
  intros A f xs. induction xs as [|x xs IH]; intros ys; cbn [decode_list bind].
  - split; intro H; [inversion H; constructor|inversion H; reflexivity].
  - split.
    + destruct (f x) as [a|] eqn:E; [|discriminate].
      destruct (decode_list f xs) as [as_|] eqn:R; [|discriminate].
      intro H; inversion H; subst. constructor; [exact E|now apply IH].
    + intro H. inversion H as [|x' a xs' as_ E R]; subst.
      rewrite E. apply IH in R. now rewrite R.
Qed.
Lemma decode_list_length : forall A (f : datum -> option A) xs ys,
  decode_list f xs = Some ys -> List.length ys = List.length xs.
Proof. intros. apply decode_list_exact in H. induction H; simpl; congruence. Qed.
Lemma decode_list_lookup : forall A (f : datum -> option A) xs ys i x,
  decode_list f xs = Some ys -> nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ f x = Some y.
Proof.
  intros A f xs ys i x E. apply decode_list_exact in E. revert i x.
  induction E as [|a b xs ys H T IH]; intros [|i] x N; simpl in *; try discriminate.
  - inversion N; subst x. exists b. auto.
  - now apply IH in N.
Qed.
Lemma list_of_exact : forall A (f : datum -> option A) d ys,
  list_of f d = Some ys <-> exists xs, d = DList xs /\ Forall2 (fun x y => f x = Some y) xs ys.
Proof.
  intros A f d ys. destruct d; cbn [list_of sequence bind]; try (split; [discriminate|intros [xs [E _]]; discriminate]).
  rewrite decode_list_exact. split; [intro H; eauto|intros [xs [E H]]; inversion E; subst; exact H].
Qed.
Lemma optional_exact : forall A (f : datum -> option A) d v,
  optional f d = Some v <-> (d = DNone /\ v = None) \/
  exists x y, d = DSome x /\ f x = Some y /\ v = Some y.
Proof.
  intros A f d v. destruct d; cbn [optional]; try (split; [discriminate|intros [[E _]|[x [y [E _]]]]; discriminate]).
  - split; intro H; [inversion H; auto|destruct H as [[_ ->]|[x [y [E _]]]]; [reflexivity|discriminate]].
  - destruct (f d) as [a|] eqn:E; cbn [option_map]; split; intro H.
    + inversion H; subst. right. exists d,a. auto.
    + destruct H as [[X _]|[x [y [X [Y ->]]]]]; [discriminate|]. inversion X; subst x. congruence.
    + discriminate.
    + destruct H as [[X _]|[x [y [X [Y _]]]]]; [discriminate|]. inversion X; subst x. congruence.
Qed.

(* The shape checker is independent of the native writer. Fuel limits the
   depth of hostile or extremely large observations. Refusal is not success. *)
Inductive shape := SNat | SInt | SBool | SBytes
| SRecord : string -> shape
| SChoice : list string -> shape
| SList : shape -> shape
| SOption : shape -> shape.
Definition schema := string -> option (list shape).
Fixpoint all_fields (check : shape -> datum -> bool) (ss : list shape) (ds : list datum) :=
  match ss,ds with
  | [],[] => true
  | s::rest,d::tail => check s d && all_fields check rest tail
  | _,_ => false end.
Lemma all_fields_exact : forall check ss ds,
  all_fields check ss ds = true <-> Forall2 (fun s d => check s d = true) ss ds.
Proof.
  intros check ss. induction ss as [|s ss IH]; intros [|d ds]; simpl;
    try (split; [discriminate|intro H; inversion H]); try (split; intro H; [constructor|reflexivity]).
  rewrite andb_true_iff, IH. split; [intros [H T]; constructor; assumption|intro H; inversion H; auto].
Qed.
Fixpoint check_shape (sig : schema) (fuel : nat) (s : shape) (d : datum) : bool :=
  match fuel with
  | O => false
  | S k =>
    let nested := check_shape sig k in
    let check_record tag xs := match sig tag with
      | Some ss => all_fields nested ss xs | None => false end in
    match s,d with
    | SNat,DNat _ | SInt,DInt _ | SBool,DBool _ => true
    | SBytes,DBytes xs => forallb valid_byte xs
    | SRecord name,DRecord tag xs => String.eqb name tag && check_record tag xs
    | SChoice names,DRecord tag xs => existsb (String.eqb tag) names && check_record tag xs
    | SList t,DList xs => forallb (nested t) xs
    | SOption _,DNone => true
    | SOption t,DSome x => nested t x
    | _,_ => false end
  end.
Inductive shaped (sig : schema) : shape -> datum -> Prop :=
| ShNat : forall n, shaped sig SNat (DNat n)
| ShInt : forall n, shaped sig SInt (DInt n)
| ShBool : forall b, shaped sig SBool (DBool b)
| ShBytes : forall xs, Forall (fun n => (n < 256)%N) xs -> shaped sig SBytes (DBytes xs)
| ShRecord : forall tag ss xs, sig tag = Some ss -> Forall2 (shaped sig) ss xs ->
    shaped sig (SRecord tag) (DRecord tag xs)
| ShChoice : forall tags tag ss xs, In tag tags -> sig tag = Some ss -> Forall2 (shaped sig) ss xs ->
    shaped sig (SChoice tags) (DRecord tag xs)
| ShList : forall s xs, Forall (shaped sig s) xs -> shaped sig (SList s) (DList xs)
| ShNone : forall s, shaped sig (SOption s) DNone
| ShSome : forall s x, shaped sig s x -> shaped sig (SOption s) (DSome x).
Lemma forall2_impl_local : forall A B (P Q : A -> B -> Prop) xs ys,
  (forall a b, P a b -> Q a b) -> Forall2 P xs ys -> Forall2 Q xs ys.
Proof. intros A B P Q xs ys H R. induction R; constructor; auto. Qed.
Lemma shape_bytes_exact : forall xs,
  forallb valid_byte xs = true <-> Forall (fun n => (n < 256)%N) xs.
Proof.
  intro xs. rewrite forallb_forall, Forall_forall. unfold valid_byte.
  split; intros H x X; specialize (H x X); [now apply N.ltb_lt in H|now apply N.ltb_lt].
Qed.
Lemma shape_choice_member : forall names tag,
  existsb (String.eqb tag) names = true <-> In tag names.
Proof.
  intros. rewrite existsb_exists. split.
  - intros [x [I E]]. apply String.eqb_eq in E. now subst.
  - intro I. exists tag. split; [exact I|apply String.eqb_refl].
Qed.
Theorem check_shape_sound : forall sig fuel s d,
  check_shape sig fuel s d = true -> shaped sig s d.
Proof.
  intros sig fuel. induction fuel as [|k IH]; intros s d E; [discriminate|].
  destruct s as [| | | |name|names|s|s]; destruct d as [tag xs|xs| |x|n|z|b|bs];
    cbn [check_shape] in E; try discriminate; try solve [constructor].
  - constructor. now apply shape_bytes_exact.
  - apply andb_true_iff in E as [N E]. apply String.eqb_eq in N. subst name.
    destruct (sig tag) as [ss|] eqn:S; [|discriminate]. econstructor; [exact S|].
    apply all_fields_exact in E. eapply forall2_impl_local; [exact IH|exact E].
  - apply andb_true_iff in E as [N E]. apply shape_choice_member in N.
    destruct (sig tag) as [ss|] eqn:S; [|discriminate]. econstructor; [exact N|exact S|].
    apply all_fields_exact in E. eapply forall2_impl_local; [exact IH|exact E].
  - constructor. apply Forall_forall. intros d D. apply IH. rewrite forallb_forall in E. auto.
  - constructor. now apply IH.
Qed.
Lemma all_fields_monotone : forall f g ss ds,
  (forall s d, f s d = true -> g s d = true) ->
  all_fields f ss ds = true -> all_fields g ss ds = true.
Proof. intros. apply all_fields_exact. apply all_fields_exact in H0. eapply forall2_impl_local; [exact H|exact H0]. Qed.
Theorem check_shape_more_fuel : forall sig fuel s d,
  check_shape sig fuel s d = true -> check_shape sig (S fuel) s d = true.
Proof.
  intros sig fuel. induction fuel as [|k IH]; intros s d E; [discriminate|].
  destruct s as [| | | |name|names|t|t]; destruct d as [tag xs|xs| |x|n|z|b|bs]; cbn [check_shape] in *; try discriminate; try assumption; try reflexivity.
  - apply andb_true_iff in E as [A B]. apply andb_true_iff. split; [exact A|].
    destruct (sig tag); [eapply all_fields_monotone; eauto|discriminate].
  - apply andb_true_iff in E as [A B]. apply andb_true_iff. split; [exact A|].
    destruct (sig tag); [eapply all_fields_monotone; eauto|discriminate].
  - apply forallb_forall. intros x X. apply IH. rewrite forallb_forall in E. auto.
  - now apply IH.
Qed.
Theorem check_shape_monotone : forall sig a b s d,
  a <= b -> check_shape sig a s d = true -> check_shape sig b s d = true.
Proof.
  intros sig a b s d L. induction L; intro E; [exact E|].
  apply check_shape_more_fuel, IHL, E.
Qed.
Lemma shaped_record_field : forall sig tag xs i s,
  shaped sig (SRecord tag) (DRecord tag xs) ->
  (exists ss, sig tag = Some ss /\ nth_error ss i = Some s) ->
  exists d, nth_error xs i = Some d /\ shaped sig s d.
Proof.
  intros sig tag xs i s H [ss [S N]]. inversion H; subst.
  match goal with R : Forall2 _ ?ts xs |- _ =>
    assert (ts = ss) by congruence; subst ts; clear -R N;
    revert i s N; induction R as [|a b l r H T IH]; intros [|i] s N; simpl in *; try discriminate end.
  - inversion N; subst. exists b. auto.
  - exact (IH i s N).
Qed.
End RefinementWire.
