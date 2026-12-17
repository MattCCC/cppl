(* Copying and comparing the kernel's syntax objects: a copy of one always has
   a value, and C++'s memberwise == on two of them is equality of the trees. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Certificate NativeTypeAdmission NativeCxxSyntax NativeCxxValue NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding.
Import ListNotations.
Local Open Scope nat_scope.

Definition copying_all := fix all (vs : list value) : copy_result :=
  match vs with [] => CopyOk | v :: vs => match copying v with CopyOk => all vs | r => r end end.
Lemma copying_vector : forall t vs, copying (VVec t vs) = copying_all vs.
Proof. reflexivity. Qed.
Lemma copying_all_ok : forall A (enc : A -> value) l,
  Forall (fun a => copying (enc a) = CopyOk) l -> copying_all (map enc l) = CopyOk.
Proof. intros A enc l H. induction H as [|a l Ha _ IH]; [reflexivity|]. cbn [map copying_all]. rewrite Ha. exact IH. Qed.

Definition same_all := fix all (xs ys : list value) : option bool :=
  match xs, ys with
  | [], [] => Some true
  | x :: xs, y :: ys => match same_value x y with Some true => all xs ys | r => r end
  | _, _ => Some false end.
Lemma same_vector : forall t u xs ys, same_value (VVec t xs) (VVec u ys) =
  if Nat.eqb (List.length xs) (List.length ys) then same_all xs ys else Some false.
Proof. reflexivity. Qed.

(* == of a and b has an answer, and it is whether they are the same. *)
Definition compares {A} (enc : A -> value) (a b : A) : Prop :=
  exists r, same_value (enc a) (enc b) = Some r /\ (r = true <-> a = b).

Lemma compares_list : forall A (enc : A -> value) t u l,
  Forall (fun a => forall b, compares enc a b) l -> forall m,
  compares (fun l => VVec t (map enc l)) l m ->
  exists r, same_value (VVec t (map enc l)) (VVec u (map enc m)) = Some r /\ (r = true <-> l = m).
Proof. intros A enc t u l H m C. rewrite same_vector. exact C. Qed.

Lemma lists_compare : forall A (P : A -> Prop) (enc : A -> value) t u l,
  Forall (fun a => forall b, P b -> compares enc a b) l -> forall m, Forall P m ->
  exists r, same_value (VVec t (map enc l)) (VVec u (map enc m)) = Some r /\ (r = true <-> l = m).
Proof.
  intros A P enc t u l H m Hm. rewrite same_vector, !length_map.
  destruct (Nat.eqb_spec (List.length l) (List.length m)) as [E|E].
  - revert m Hm E. induction H as [|a l Ha _ IH]; intros [|b m] Hm E; try discriminate E.
    + exists true. split; [reflexivity | tauto].
    + inversion Hm; subst. cbn [map same_all]. destruct (Ha b) as [r [-> R]]; [assumption|].
      destruct r.
      * destruct (IH m) as [q [-> Q]]; [assumption | cbn in E; lia |]. exists q. split; [reflexivity|].
        rewrite Q. assert (a = b) by (apply R; reflexivity). subst. split; [intros ->; reflexivity | intros [= ->]; reflexivity].
      * exists false. split; [reflexivity|]. split; [discriminate|]. intros [= ? ?]. now apply R.
  - exists false. split; [reflexivity|]. split; [discriminate|]. intros ->. congruence.
Qed.

(* Memberwise comparison, one member at a time. *)
Definition same_fields := fix fields (xs ys : list (sym * value)) : option bool :=
  match xs, ys with
  | [], [] => Some true
  | (f, x) :: xs, (g, y) :: ys =>
      if Pos.eqb f g then match same_value x y with Some true => fields xs ys | r => r end else None
  | _, _ => None end.
Lemma same_object : forall c xs ys, same_value (VObj c xs) (VObj c ys) = same_fields xs ys.
Proof. intros. change (same_value (VObj c xs) (VObj c ys)) with (if Pos.eqb c c then same_fields xs ys else None). now rewrite Pos.eqb_refl. Qed.
Lemma same_fields_nil : same_fields [] [] = Some true.
Proof. reflexivity. Qed.
(* A comparison r of x and y that decides P, among the rest. *)
Definition decides (o : option bool) (P : Prop) : Prop := exists r, o = Some r /\ (r = true <-> P).
Lemma decides_iff : forall o P Q, decides o P -> (P <-> Q) -> decides o Q.
Proof. intros o P Q [r [E R]] H. exists r. split; [exact E | tauto]. Qed.
Lemma decides_nil : decides (same_fields [] []) True.
Proof. exists true. split; [reflexivity | tauto]. Qed.
Lemma decides_field : forall f x y xs ys P Q,
  decides (same_value x y) P -> decides (same_fields xs ys) Q -> decides (same_fields ((f, x) :: xs) ((f, y) :: ys)) (P /\ Q).
Proof.
  intros f x y xs ys P Q [r [E R]] H. cbn [same_fields]. rewrite Pos.eqb_refl, E.
  destruct r; [destruct H as [q [-> S]]; exists q | exists false]; (split; [reflexivity|]); intuition congruence.
Qed.
Lemma decides_object : forall c xs ys P, decides (same_fields xs ys) P -> decides (same_value (VObj c xs) (VObj c ys)) P.
Proof. intros. rewrite same_object. assumption. Qed.
Lemma decides_alternative : forall i v w P, decides (same_value v w) P -> decides (same_value (VAlt i v) (VAlt i w)) P.
Proof. intros i v w P H. cbn [same_value]. rewrite Nat.eqb_refl. exact H. Qed.
Lemma decides_other_alternative : forall i j v w (P : Prop), i <> j -> ~ P -> decides (same_value (VAlt i v) (VAlt j w)) P.
Proof.
  intros i j v w P N H. cbn [same_value]. rewrite (proj2 (Nat.eqb_neq _ _) N). exists false. split; [reflexivity|].
  split; [discriminate | contradiction].
Qed.
Lemma decides_int : forall k x y, decides (same_value (VInt k x) (VInt k y)) (x = y).
Proof.
  intros k x y. exists (x =? y)%Z. split; [|apply Z.eqb_eq]. cbn [same_value].
  replace (ikind_eqb k k) with true; [reflexivity|]. destruct k; cbn; rewrite ?Z.eqb_refl; reflexivity.
Qed.
Lemma decides_nat : forall k x y, decides (same_value (VInt k (Z.of_nat x)) (VInt k (Z.of_nat y))) (x = y).
Proof. intros. eapply decides_iff; [apply decides_int | lia]. Qed.
Lemma decides_enum : forall e x y, decides (same_value (VEnum e (Z.of_nat x)) (VEnum e (Z.of_nat y))) (x = y).
Proof.
  intros e x y. exists (Z.of_nat x =? Z.of_nat y)%Z. split; [cbn; rewrite Pos.eqb_refl; reflexivity|].
  rewrite Z.eqb_eq. lia.
Qed.
Lemma decides_string : forall s t, decides (same_value (VStr s) (VStr t)) (s = t).
Proof. intros s t. exists (String.eqb s t). split; [reflexivity | apply String.eqb_eq]. Qed.
Lemma decides_box : forall v w P, decides (same_value v w) P -> decides (same_value (box v) (box w)) P.
Proof.
  intros v w P H. unfold box. apply decides_object. eapply decides_iff; [apply decides_field; [exact H | apply decides_nil] | tauto].
Qed.
Lemma decides_bool : forall a b, decides (same_value (VInt KBool (Z.b2z a)) (VInt KBool (Z.b2z b))) (a = b).
Proof. intros [|] [|]; (eexists; split; [reflexivity|]); cbn; intuition congruence. Qed.

Ltac decide_members :=
  eapply decides_iff;
  [ apply decides_alternative, decides_object; repeat (first [apply decides_nil | eapply decides_field]);
    try first [apply decides_nat | apply decides_enum | apply decides_int | apply decides_string]
  | ].

Lemma int_compares : forall w s v t, decides (same_value (enc_int w s) (enc_int v t)) (w = v /\ s = t).
Proof.
  intros. eapply decides_iff; [apply decides_object; repeat eapply decides_field; eauto using decides_nat, decides_enum, decides_nil | tauto].
Qed.

Lemma type_compares : forall T, fits_type T -> forall U, fits_type U -> decides (same_value (enc_type T) (enc_type U)) (T = U).
Proof.
  induction T as [w s | i ts H | k ts H | F |] using raw_type_ind'; intros FT U FU; [ | | | | destruct FT];
    unfold enc_type; apply decides_object;
    (eapply decides_iff; [eapply decides_field; [|apply decides_nil] | split; [intros [X _]; exact X | intros X; split; [exact X | exact Logic.I]]]);
    destruct U as [w' s' | i' ts' | k' ts' | F' |]; try (destruct FU; fail); cbn [enc_type_node];
    try (apply decides_other_alternative; congruence).
  - apply decides_alternative. eapply decides_iff; [apply int_compares | intuition congruence].
  - destruct FT as [_ [_ FT]], FU as [_ [_ FU]]. apply every_forall in FT, FU. rewrite Forall_forall in H, FT.
    decide_members.
    + apply (lists_compare _ fits_type enc_type); [|exact FU]. rewrite Forall_forall. intros T HT U HU. apply H; auto.
    + intuition congruence.
  - destruct FT as [_ [_ FT]], FU as [_ [_ FU]]. apply every_forall in FT, FU. rewrite Forall_forall in H, FT.
    decide_members.
    + apply (lists_compare _ fits_type enc_type); [|exact FU]. rewrite Forall_forall. intros T HT U HU. apply H; auto.
    + intuition congruence.
  - decide_members. intuition congruence.
Qed.

Lemma terms_compare : forall ts us,
  Forall (fun t => fits_term t -> forall u, fits_term u -> decides (same_value (enc_term t) (enc_term u)) (t = u)) ts ->
  every fits_term ts -> every fits_term us ->
  decides (same_value (VVec (RClass C_Term) (map enc_term ts)) (VVec (RClass C_Term) (map enc_term us))) (ts = us).
Proof.
  intros ts us H FT FU. apply every_forall in FT, FU. rewrite Forall_forall in H, FT.
  apply (lists_compare _ fits_term enc_term); [|exact FU]. rewrite Forall_forall. intros t Ht u Hu. apply H; auto.
Qed.
Lemma term_compares : forall t, fits_term t -> forall u, fits_term u -> decides (same_value (enc_term t) (enc_term u)) (t = u).
Proof.
  induction t as [i | w s v | d ts H | o w s ts H | D i ts H | D ts H | F b | o T ts H] using native_term_ind';
    intros FT u FU; unfold enc_term; apply decides_object;
    (eapply decides_iff; [eapply decides_field; [|apply decides_nil] | split; [intros [X _]; exact X | intros X; split; [exact X | exact Logic.I]]]);
    destruct u as [i' | w' s' v' | d' ts' | o' w' s' ts' | D' i' ts' | D' ts' | F' b' | o' T' ts'];
    cbn [enc_term_node];
    try (apply decides_other_alternative; congruence); cbn [fits_term] in FT, FU; decide_members;
    try (apply int_compares); try (apply type_compares; tauto); try (apply terms_compare; tauto);
    try (apply decides_object; eapply decides_field; [apply decides_nat | apply decides_nil]); intuition congruence.
Qed.

Lemma prop_compares : forall P, fits_prop P -> forall Q, fits_prop Q -> decides (same_value (enc_prop P) (enc_prop Q)) (P = Q).
Proof.
  induction P as [T a b | T P IH | P IHP Q IHQ | P IHP Q IHQ | P IHP Q IHQ | | T P IH];
    intros FP R FR; unfold enc_prop; apply decides_object;
    (eapply decides_iff; [eapply decides_field; [|apply decides_nil] | split; [intros [X _]; exact X | intros X; split; [exact X | exact Logic.I]]]);
    destruct R as [T' a' b' | T' P' | P' Q' | P' Q' | P' Q' | | T' P'];
    cbn [enc_prop_node]; try (apply decides_other_alternative; congruence); cbn [fits_prop] in FP, FR; decide_members;
    try (apply type_compares; tauto); try (apply term_compares; tauto);
    try (apply decides_box; first [apply IH | apply IHP | apply IHQ]; tauto); intuition congruence.
Qed.

(* Copies. *)
Definition copying_fields := fix fields (fs : list (sym * value)) : copy_result :=
  match fs with [] => CopyOk | (_, v) :: fs => match copying v with CopyOk => fields fs | r => r end end.
Lemma copies_object : forall c fs, copying_fields fs = CopyOk -> copying (VObj c fs) = CopyOk.
Proof. intros c fs H. exact H. Qed.
Lemma copies_nil : copying_fields [] = CopyOk.
Proof. reflexivity. Qed.
Lemma copies_field : forall f v fs, copying v = CopyOk -> copying_fields fs = CopyOk -> copying_fields ((f, v) :: fs) = CopyOk.
Proof. intros f v fs H. cbn [copying_fields]. rewrite H. auto. Qed.
Lemma copies_alternative : forall i v, copying v = CopyOk -> copying (VAlt i v) = CopyOk.
Proof. intros i v H. exact H. Qed.
Definition is_pointer (v : value) : bool := match v with VPtr _ => true | _ => false end.
Lemma copies_box : forall v, is_pointer v = false -> copying v = CopyOk -> copying (box v) = CopyOk.
Proof. intros v N H. unfold box. apply copies_object, copies_field; [destruct v; try exact H; discriminate | reflexivity]. Qed.
Lemma copies_cons : forall t v vs, copying v = CopyOk -> copying (VVec t vs) = CopyOk -> copying (VVec t (v :: vs)) = CopyOk.
Proof. intros t v vs H K. rewrite copying_vector in *. cbn [copying_all]. rewrite H. exact K. Qed.
Lemma copies_vector : forall A (enc : A -> value) (P : A -> Prop) t l,
  Forall (fun a => P a -> copying (enc a) = CopyOk) l -> every P l -> copying (VVec t (map enc l)) = CopyOk.
Proof.
  intros A enc P t l H F. rewrite copying_vector. apply copying_all_ok. apply every_forall in F.
  rewrite Forall_forall in *. auto.
Qed.
Lemma copies_vector_all : forall A (enc : A -> value) (P : A -> Prop) t l,
  (forall a, P a -> copying (enc a) = CopyOk) -> every P l -> copying (VVec t (map enc l)) = CopyOk.
Proof. intros A enc P t l H F. eapply copies_vector; [|exact F]. rewrite Forall_forall. auto. Qed.
Ltac copy_with known := repeat first [reflexivity | known | apply copies_alternative | apply copies_object | apply copies_nil | apply copies_field | apply copies_box; [reflexivity|]].

Lemma int_copies : forall w s, copying (enc_int w s) = CopyOk.
Proof. reflexivity. Qed.
Lemma type_copies : forall T, fits_type T -> copying (enc_type T) = CopyOk.
Proof.
  induction T as [w s | i ts H | k ts H | F |] using raw_type_ind'; intros FT; try reflexivity; [ | | destruct FT];
    unfold enc_type; cbn [enc_type_node fits_type] in *; copy_with fail;
    refine (copies_vector _ enc_type _ _ _ H _); tauto.
Qed.
Lemma term_copies : forall t, fits_term t -> copying (enc_term t) = CopyOk.
Proof.
  induction t as [i | w s v | d ts H | o w s ts H | D i ts H | D ts H | F b | o T ts H] using native_term_ind';
    intros FT; try reflexivity; unfold enc_term; cbn [enc_term_node fits_term] in *; copy_with ltac:(apply type_copies; tauto);
    refine (copies_vector _ enc_term _ _ _ H _); tauto.
Qed.
Lemma prop_copies : forall P, fits_prop P -> copying (enc_prop P) = CopyOk.
Proof.
  induction P; intros FP; unfold enc_prop; cbn [enc_prop_node fits_prop] in *; 
    copy_with ltac:(first [apply type_copies; tauto | apply term_copies; tauto | apply IHP; tauto | apply IHP1; tauto | apply IHP2; tauto]).
Qed.
Lemma rows_copy : forall k t l, copying (VVec t (map (enc_row k) l)) = CopyOk.
Proof. intros. rewrite copying_vector. apply copying_all_ok. rewrite Forall_forall. reflexivity. Qed.
Lemma certificate_copies : forall k, copying (enc_certificate k) = CopyOk.
Proof.
  induction k as [ms | ts c a IHa b IHb | i a IHa b IHb]; unfold enc_certificate; cbn [enc_certificate_node]; 
    copy_with ltac:(first [apply rows_copy | exact IHa | exact IHb]).
Qed.
