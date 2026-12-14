(* A universal order theorem for Normalize's represented C++ comparison.
   Compare the same fields, in the same order, by embedding them into a
   lexicographic sequence of exact integers. Delimiters terminate byte and
   term sequences, including empty sequences; numeric payloads may be negative.
   The delimiter is examined only at a sequence boundary, not inside a field.
   Described-type equality is deliberately not identified with structural
   equality: that requires a separate injectivity theorem for describe(Type).
   This establishes strict weak ordering even without that stronger theorem. *)
From Stdlib Require Import List String Ascii Bool Arith ZArith Lia.
From CppL Require Import Syntax Normalize.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope Z_scope.

Fixpoint order_code_cmp (a b : list Z) : comparison :=
  match a,b with
  | [],[] => Eq | [],_ => Lt | _,[] => Gt
  | x::xs,y::ys => lex (Z.compare x y) (order_code_cmp xs ys)
  end.
Lemma order_lex_assoc : forall a b c, lex (lex a b) c = lex a (lex b c).
Proof. destruct a; reflexivity. Qed.
Lemma order_code_cmp_eq : forall a b, order_code_cmp a b = Eq <-> a=b.
Proof.
  induction a as [|x xs IH]; intros [|y ys]; cbn [order_code_cmp];
    try (split; congruence).
  destruct (Z.compare x y) eqn:C; cbn [lex].
  - apply Z.compare_eq_iff in C. subst y. rewrite IH. split; congruence.
  - split; [discriminate|intro E; assert (x=y) by congruence; subst y; rewrite Z.compare_refl in C; discriminate].
  - split; [discriminate|intro E; assert (x=y) by congruence; subst y; rewrite Z.compare_refl in C; discriminate].
Qed.
Lemma order_code_cmp_self : forall a, order_code_cmp a a = Eq.
Proof. intro a. apply order_code_cmp_eq. reflexivity. Qed.
Lemma order_code_cmp_reverse : forall a b,
  order_code_cmp a b = CompOpp (order_code_cmp b a).
Proof.
  induction a as [|x xs IH]; intros [|y ys]; cbn [order_code_cmp]; try reflexivity.
  rewrite (Z.compare_antisym x y). destruct (Z.compare x y); cbn [lex CompOpp]; auto.
Qed.
Lemma order_code_cmp_trans : forall a b c,
  order_code_cmp a b = Lt -> order_code_cmp b c = Lt -> order_code_cmp a c = Lt.
Proof.
  induction a as [|x xs IH]; intros [|y ys] [|z zs] A B;
    cbn [order_code_cmp] in *; try discriminate; try reflexivity.
  destruct (Z.compare x y) eqn:X; destruct (Z.compare y z) eqn:Y;
    cbn [lex] in A,B; try discriminate.
  - apply Z.compare_eq_iff in X,Y. subst y z. rewrite Z.compare_refl.
    cbn [lex]. eapply IH; eauto.
  - apply Z.compare_eq_iff in X. subst y. rewrite Y. reflexivity.
  - apply Z.compare_eq_iff in Y. subst z. rewrite X. reflexivity.
  - apply Z.compare_lt_iff in X,Y.
    assert (C : Z.compare x z = Lt) by (apply Z.compare_lt_iff; exact (Z.lt_trans _ _ _ X Y)).
    rewrite C. reflexivity.
Qed.

(* The left and right continuations may be different. They are compared only
   when the complete field compares equal, even when one byte string is a
   proper prefix of the other. The sentinel is below every unsigned byte. *)
Definition byte_code (a : ascii) : Z := Z.of_N (Ascii.N_of_ascii a).
Lemma byte_code_nonnegative : forall a, 0 <= byte_code a.
Proof. intro a. unfold byte_code. destruct (Ascii.N_of_ascii a); simpl; lia. Qed.
Lemma byte_code_exact : forall a b, Z.compare (byte_code a) (byte_code b) = Ascii.compare a b.
Proof. intros. unfold byte_code, Ascii.compare. apply N2Z.inj_compare. Qed.
Fixpoint string_order_code (s : string) : list Z :=
  match s with EmptyString => [-1] | String a t => byte_code a :: string_order_code t end.
Lemma string_code_prefix : forall a b l r,
  order_code_cmp (string_order_code a ++ l) (string_order_code b ++ r) =
  lex (String.compare a b) (order_code_cmp l r).
Proof.
  induction a as [|x xs IH]; intros [|y ys] l r;
    cbn [string_order_code app order_code_cmp String.compare].
  - reflexivity.
  - assert (E : Z.compare (-1) (byte_code y) = Lt) by
        (apply Z.compare_lt_iff; pose proof (byte_code_nonnegative y); lia).
    rewrite E. reflexivity.
  - assert (E : Z.compare (byte_code x) (-1) = Gt) by
        (apply Z.compare_gt_iff; pose proof (byte_code_nonnegative x); lia).
    rewrite E. reflexivity.
  - rewrite byte_code_exact, IH. destruct (Ascii.compare x y); reflexivity.
Qed.
Definition signed_order_code (s : bool) : Z := if s then 0 else 1.
Lemma signed_code_exact : forall a b,
  Z.compare (signed_order_code a) (signed_order_code b) = bcmp a b.
Proof. destruct a,b; reflexivity. Qed.

(* There is no delimiter after a fixed-width field. A type spelling has its
   own byte delimiter and every argument list has its own term delimiter.
   A term's first code is its tag, in the C++ variant's declaration order. *)
Fixpoint term_order_code (t : term) : list Z :=
  let fix args (ts : list term) : list Z :=
    match ts with [] => [-1] | x::xs => term_order_code x ++ args xs end in
  match t with
  | Var i => [0;Z.of_nat i]
  | Lit w s z => [1;Z.of_nat w;signed_order_code s;z]
  | Call d ts => [2;Z.of_nat d] ++ args ts
  | Prim o w s ts => [3;Z.of_nat (op_rank o);Z.of_nat w;signed_order_code s] ++ args ts
  | Proj D i u => [4] ++ string_order_code (type_order_key D) ++ [Z.of_nat i] ++ term_order_code u
  | Elem D u x => [5] ++ string_order_code (type_order_key D) ++ term_order_code u ++ term_order_code x
  | FLit F z => [6;Z.of_nat (fmt_rank F);z]
  | FPrim o T ts => [7;Z.of_nat (fop_rank o)] ++ string_order_code (type_order_key T) ++ args ts
  end.
Fixpoint arguments_order_code (ts : list term) : list Z :=
  match ts with [] => [-1] | t::rest => term_order_code t ++ arguments_order_code rest end.
Lemma term_code_tag : forall t, exists rest, term_order_code t = Z.of_nat (rank t) :: rest.
Proof. destruct t; cbn [term_order_code rank app]; eexists; reflexivity. Qed.
Lemma term_rank_nonnegative : forall t, 0 <= Z.of_nat (rank t).
Proof. intros; lia. Qed.
Definition term_code_prefix_property (a : term) : Prop :=
  forall b l r, order_code_cmp (term_order_code a ++ l) (term_order_code b ++ r) =
    lex (tcmp a b) (order_code_cmp l r).
Lemma argument_code_prefix : forall ts,
  Forall term_code_prefix_property ts -> forall us l r,
  order_code_cmp (arguments_order_code ts ++ l) (arguments_order_code us ++ r) =
    lex (lcmp ts us) (order_code_cmp l r).
Proof.
  intros ts H. induction H as [|t ts P All IH]; intros [|u us] l r.
  - reflexivity.
  - cbn [arguments_order_code lcmp].
    destruct (term_code_tag u) as [tail T]. rewrite T. cbn [app order_code_cmp].
    assert (E : Z.compare (-1) (Z.of_nat (rank u)) = Lt) by (apply Z.compare_lt_iff; lia).
    rewrite E. reflexivity.
  - cbn [arguments_order_code lcmp]. destruct (term_code_tag t) as [tail T]. rewrite T.
    cbn [app order_code_cmp].
    assert (E : Z.compare (Z.of_nat (rank t)) (-1) = Gt) by (apply Z.compare_gt_iff; lia).
    rewrite E. reflexivity.
  - cbn [arguments_order_code lcmp]. rewrite <- !app_assoc.
    unfold term_code_prefix_property in P. rewrite P, IH. symmetry. apply order_lex_assoc.
Qed.

Theorem term_code_prefix : forall a, term_code_prefix_property a.
Proof.
  induction a as [i|w s z|d ts H|o w s ts H|D i u IH|D u x IHu IHx|F z|o T ts H]
    using term_ind'; unfold term_code_prefix_property in *;
    intros b l r; destruct b as [j|w' s' z'|d' us|o' w' s' us|D' j u'|D' u' x'|F' z'|o' T' us];
    try reflexivity.
  - match goal with |- _ = ?rhs => change (lex (Z.compare (Z.of_nat i) (Z.of_nat j)) (order_code_cmp l r) = rhs) end.
    rewrite Nat2Z.inj_compare. reflexivity.
  - match goal with |- _ = ?rhs => change (lex (Z.compare (Z.of_nat w) (Z.of_nat w'))
      (lex (Z.compare (signed_order_code s) (signed_order_code s'))
        (lex (Z.compare z z') (order_code_cmp l r))) = rhs) end.
    rewrite Nat2Z.inj_compare, signed_code_exact. cbn [tcmp].
    now rewrite <- !order_lex_assoc.
  - match goal with |- _ = ?rhs => change (lex (Z.compare (Z.of_nat d) (Z.of_nat d'))
      (order_code_cmp (arguments_order_code ts ++ l) (arguments_order_code us ++ r)) = rhs) end.
    rewrite Nat2Z.inj_compare, (argument_code_prefix ts H us l r).
    match goal with |- ?lhs = _ => change (lhs = lex (lex (Nat.compare d d') (lcmp ts us)) (order_code_cmp l r)) end.
    symmetry. apply order_lex_assoc.
  - match goal with |- _ = ?rhs => change (lex (Z.compare (Z.of_nat (op_rank o)) (Z.of_nat (op_rank o')))
      (lex (Z.compare (Z.of_nat w) (Z.of_nat w'))
        (lex (Z.compare (signed_order_code s) (signed_order_code s'))
          (order_code_cmp (arguments_order_code ts ++ l) (arguments_order_code us ++ r)))) = rhs) end.
    rewrite !Nat2Z.inj_compare, signed_code_exact, (argument_code_prefix ts H us l r).
    match goal with |- ?lhs = _ => change (lhs = lex (lex (Nat.compare (op_rank o) (op_rank o'))
      (lex (Nat.compare w w') (lex (bcmp s s') (lcmp ts us)))) (order_code_cmp l r)) end.
    now rewrite !order_lex_assoc.
  - match goal with |- _ = ?rhs => change (order_code_cmp ((string_order_code (type_order_key D) ++ Z.of_nat i :: term_order_code u) ++ l)
      ((string_order_code (type_order_key D') ++ Z.of_nat j :: term_order_code u') ++ r) = rhs) end.
    rewrite <- !app_assoc, string_code_prefix. cbn [app order_code_cmp].
    rewrite Nat2Z.inj_compare, IH. cbn [tcmp type_order_cmp]. now rewrite !order_lex_assoc.
  - match goal with |- _ = ?rhs => change (order_code_cmp ((string_order_code (type_order_key D) ++ term_order_code u ++ term_order_code x) ++ l)
      ((string_order_code (type_order_key D') ++ term_order_code u' ++ term_order_code x') ++ r) = rhs) end.
    rewrite <- !app_assoc, string_code_prefix, IHu, IHx.
    cbn [tcmp type_order_cmp]. now rewrite !order_lex_assoc.
  - match goal with |- _ = ?rhs => change (lex (Z.compare (Z.of_nat (fmt_rank F)) (Z.of_nat (fmt_rank F')))
      (lex (Z.compare z z') (order_code_cmp l r)) = rhs) end.
    rewrite Nat2Z.inj_compare. cbn [tcmp]. symmetry. apply order_lex_assoc.
  - match goal with |- _ = ?rhs => change (lex (Z.compare (Z.of_nat (fop_rank o)) (Z.of_nat (fop_rank o')))
      (order_code_cmp ((string_order_code (type_order_key T) ++ arguments_order_code ts) ++ l)
        ((string_order_code (type_order_key T') ++ arguments_order_code us) ++ r)) = rhs) end.
    rewrite Nat2Z.inj_compare, <- !app_assoc, string_code_prefix, (argument_code_prefix ts H us l r).
    match goal with |- ?lhs = _ => change (lhs = lex (lex (Nat.compare (fop_rank o) (fop_rank o'))
      (lex (type_order_cmp T T') (lcmp ts us))) (order_code_cmp l r)) end.
    unfold type_order_cmp. now rewrite !order_lex_assoc.
Qed.
Lemma order_lex_end : forall c, lex c Eq = c.
Proof. destruct c; reflexivity. Qed.
Theorem term_order_code_exact : forall a b,
  tcmp a b = order_code_cmp (term_order_code a) (term_order_code b).
Proof.
  intros a b. pose proof (term_code_prefix a b [] []) as H.
  rewrite !app_nil_r in H. cbn [order_code_cmp] in H. rewrite order_lex_end in H. symmetry; exact H.
Qed.
Theorem term_compare_self : forall a, tcmp a a = Eq.
Proof. intros. rewrite term_order_code_exact. apply order_code_cmp_self. Qed.
Theorem term_compare_reverse : forall a b, tcmp a b = CompOpp (tcmp b a).
Proof. intros. rewrite !term_order_code_exact. apply order_code_cmp_reverse. Qed.
Theorem term_compare_trans : forall a b c, tcmp a b = Lt -> tcmp b c = Lt -> tcmp a c = Lt.
Proof. intros a b c. rewrite !term_order_code_exact. apply order_code_cmp_trans. Qed.
Theorem term_compare_equivalence : forall a b,
  tcmp a b = Eq <-> term_order_code a = term_order_code b.
Proof. intros. rewrite term_order_code_exact. apply order_code_cmp_eq. Qed.
Theorem term_compare_equivalent_left : forall a b c, tcmp a b = Eq -> tcmp a c = tcmp b c.
Proof. intros a b c E. apply term_compare_equivalence in E. rewrite !term_order_code_exact, E. reflexivity. Qed.
Theorem term_compare_equivalent_right : forall a b c, tcmp a b = Eq -> tcmp c a = tcmp c b.
Proof. intros a b c E. apply term_compare_equivalence in E. rewrite !term_order_code_exact, E. reflexivity. Qed.
Theorem argument_order_code_exact : forall a b,
  lcmp a b = order_code_cmp (arguments_order_code a) (arguments_order_code b).
Proof.
  intros a b. assert (H : Forall term_code_prefix_property a) by (apply Forall_forall; intros; apply term_code_prefix).
  pose proof (argument_code_prefix a H b [] []) as K. rewrite !app_nil_r in K.
  cbn [order_code_cmp] in K. rewrite order_lex_end in K. symmetry; exact K.
Qed.
Definition degree_order_code (fs : list term) := Z.of_nat (List.length fs) :: arguments_order_code fs.
Definition degree_order (a b : list term) := lex (Nat.compare (List.length a) (List.length b)) (lcmp a b).
Theorem degree_order_code_exact : forall a b, degree_order a b = order_code_cmp (degree_order_code a) (degree_order_code b).
Proof. intros. unfold degree_order, degree_order_code. cbn [order_code_cmp]. rewrite Nat2Z.inj_compare, <- argument_order_code_exact. reflexivity. Qed.
Theorem degree_order_self : forall a, degree_order a a = Eq.
Proof. intros. rewrite degree_order_code_exact. apply order_code_cmp_self. Qed.
Theorem degree_order_reverse : forall a b, degree_order a b = CompOpp (degree_order b a).
Proof. intros. rewrite !degree_order_code_exact. apply order_code_cmp_reverse. Qed.
Theorem degree_order_trans : forall a b c, degree_order a b = Lt -> degree_order b c = Lt -> degree_order a c = Lt.
Proof. intros a b c. rewrite !degree_order_code_exact. apply order_code_cmp_trans. Qed.
Theorem degree_order_equivalence : forall a b, degree_order a b = Eq <-> degree_order_code a = degree_order_code b.
Proof. intros. rewrite degree_order_code_exact. apply order_code_cmp_eq. Qed.
Theorem degree_order_incomparability : forall a b,
  degree_order a b <> Lt -> degree_order b a <> Lt -> degree_order_code a = degree_order_code b.
Proof.
  intros a b A B. apply degree_order_equivalence.
  destruct (degree_order a b) eqn:C; try reflexivity; [contradiction|].
  rewrite degree_order_reverse in C. destruct (degree_order b a); discriminate || contradiction.
Qed.
Theorem degree_order_strict_weak :
  (forall a, degree_order a a <> Lt) /\
  (forall a b c, degree_order a b = Lt -> degree_order b c = Lt -> degree_order a c = Lt) /\
  (forall a b c, degree_order a b <> Lt -> degree_order b a <> Lt ->
     degree_order b c <> Lt -> degree_order c b <> Lt ->
     degree_order a c <> Lt /\ degree_order c a <> Lt).
Proof.
  split; [intro a; rewrite degree_order_self; discriminate|]. split; [apply degree_order_trans|].
  intros a b c A B C D. apply degree_order_incomparability in A; [|exact B].
  apply degree_order_incomparability in C; [|exact D]. rewrite !degree_order_code_exact, C, A.
  rewrite order_code_cmp_self. split; discriminate.
Qed.

Example nested_string_prefix_is_ordered :
  tcmp (Proj (TValue "a"%string [TInt 8 true]) 1 (Var 9))
       (Proj (TValue "a;"%string [TInt 8 true]) 0 (Var 0)) = Lt.
Proof. vm_compute. reflexivity. Qed.
Example nested_negative_literal_order :
  degree_order [Call 0 [Lit 32 true (-5)]] [Call 0 [Lit 32 true (-4)]] = Lt.
Proof. vm_compute. reflexivity. Qed.
