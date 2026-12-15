(* The mathematical integers @Z and @N as the obligations generator states them
   in the core (docs/rfcs/0026-mathematical-integers.md; membership in
   compiler/obligations/src/contracts_build.cpp, Definedness::Natural in
   compiler/obligations/src/definedness.cpp, lower_type in
   compiler/obligations/src/generate_terms.cpp), and what each statement means.

   @Z is z, the integer type of width 0 signed. @N is no type of the core: it
   is z at its nonnegative values. A binder of @N ranges over z with 0 <= n
   supposed of it (for all) or stated of it (exists); a - b at @N owes b <= a;
   @N(x) owes 0 <= x at the type x has; + and * at @N, and / and %, owe
   nothing of the kind. @Z(x) and @N(x) are the conversion into z, exact. The
   core can convert z back into a machine type, which wraps; it is the value
   exactly where the value is in the type's range, which a proof has to show.
   The kernel admits induction for @N by checking a nonnegative guard of
   the quantified variable, including underneath later universal binders.

   These are statements about the model's semantics and checker. That the
   generator states what these definitions name rests, as every lowering does,
   on the transcription (TRUST.md, correspondence TCB). *)

From Stdlib Require Import ZArith List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Checker.

Open Scope Z_scope.

(* ------------------------------------------------------------------------ *)
(* What the obligations generator states.                                   *)

(* A literal of z. *)
Definition zlit (v : Z) : term := Lit 0 true v.

(* holds(op, type, lhs, rhs) in definedness.cpp: the condition op(lhs, rhs)
   at the type, as a proposition. *)
Definition holds_cmp (o : op) (w : nat) (s : bool) (a b : term) : prop := pred (Prim o w s [a; b]) true.

(* The membership of a value of @N: an integer at least 0. *)
Definition nat_member (t : term) : prop := holds_cmp OLe 0 true (zlit 0) t.

(* forall (@N n) P and exists (@N n) P: the binder is of z, its membership
   supposed and stated. *)
Definition nat_all (P : prop) : prop := PAll z_ty (PImp (nat_member (Var 0)) P).
Definition nat_ex (P : prop) : prop := PEx z_ty (PAnd (nat_member (Var 0)) P).

(* What a natural owes where it is formed: a - b at @N owes b <= a, and @N(x)
   owes 0 <= x at the type x has. *)
Definition nat_sub_owes (a b : term) : prop := holds_cmp OLe 0 true b a.
Definition nat_of_owes (w : nat) (s : bool) (x : term) : prop := holds_cmp OLe w s (Lit w s 0) x.

(* @Z(x) and @N(x): the conversion into z. *)
Definition to_z (x : term) : term := Prim OConvert 0 true [x].

Section Domains.

Variable Abs : Type.
Variable I : interp Abs.

Abbreviation ev := (eval Abs I).
Abbreviation zval := (zv Abs).

Lemma b2v_one : forall b, b2v Abs b = VZ 1 <-> b = true.
Proof. intros []; cbn; split; intros H; try reflexivity; inversion H. Qed.

Lemma holds_le : forall rho w s a b,
  holds Abs I rho (holds_cmp OLe w s a b) <-> zval (ev rho a) <= zval (ev rho b).
Proof.
  intros rho w s a b. unfold holds_cmp, pred. cbn [strip_not holds eval map prim_eval].
  rewrite b2v_one. apply Z.leb_le.
Qed.

(* @N's membership means 0 <= n, and is well formed of a term of z. *)
Theorem nat_member_sound : forall rho t,
  (holds Abs I rho (nat_member t) <-> 0 <= zval (ev rho t)) /\
  forall sig G, type_of sig G t = Some z_ty -> valid sig G (nat_member t) = true.
Proof.
  intros rho t. split.
  - unfold nat_member. rewrite holds_le. reflexivity.
  - intros sig G H. cbn. rewrite H. reflexivity.
Qed.

(* A quantifier over @N ranges over the naturals. *)
Theorem nat_quantifiers : forall rho P,
  (holds Abs I rho (nat_all P) <-> forall n, 0 <= n -> holds Abs I (VZ n :: rho) P) /\
  (holds Abs I rho (nat_ex P) <-> exists n, 0 <= n /\ holds Abs I (VZ n :: rho) P).
Proof.
  intros rho P. unfold nat_all, nat_ex. cbn [holds]. split; split.
  - intros H n Hn. apply H; [exists n; split; [reflexivity|exact Logic.I]|].
    apply (proj1 (nat_member_sound _ _)). exact Hn.
  - intros H v [n [-> _]] M. apply H.
    apply (proj1 (nat_member_sound _ _)) in M. exact M.
  - intros [v [[n [-> _]] [M Hp]]]. exists n. split; [|exact Hp].
    apply (proj1 (nat_member_sound _ _)) in M. exact M.
  - intros [n [Hn Hp]]. exists (VZ n). split; [exists n; split; [reflexivity|exact Logic.I]|].
    split; [|exact Hp]. apply (proj1 (nat_member_sound _ _)). exact Hn.
Qed.

(* +, *, / and % of naturals are natural, a zero divisor's total quotient and
   remainder included: none of them owes a membership. *)
Theorem nat_closed : forall rho o a b, In o [AddWrap; MulWrap; OQuot; ORem] ->
  holds Abs I rho (nat_member a) -> holds Abs I rho (nat_member b) ->
  holds Abs I rho (nat_member (Prim o 0 true [a; b])).
Proof.
  intros rho o a b Ho Ha Hb. apply (proj1 (nat_member_sound _ _)) in Ha, Hb.
  apply (proj1 (nat_member_sound _ _)).
  destruct Ho as [<-|[<-|[<-|[<-|[]]]]]; cbn [eval map prim_eval zv twrap];
    set (x := zval (ev rho a)) in *; set (y := zval (ev rho b)) in *.
  - lia.
  - nia.
  - destruct (y =? 0) eqn:Y; [lia|]. apply Z.eqb_neq in Y. apply Z.quot_pos; lia.
  - destruct (y =? 0) eqn:Y; [lia|]. apply Z.eqb_neq in Y. apply Z.rem_nonneg; lia.
Qed.

(* a - b at @N is natural exactly where its obligation b <= a holds. *)
Theorem nat_sub_defined : forall rho a b,
  holds Abs I rho (nat_sub_owes a b) <-> holds Abs I rho (nat_member (Prim SubWrap 0 true [a; b])).
Proof.
  intros rho a b. unfold nat_sub_owes. rewrite holds_le, (proj1 (nat_member_sound _ _)).
  cbn [eval map prim_eval zv twrap]. lia.
Qed.

Section Typed.

(* The interpretation's conditions type soundness rests on (Typing.v). *)
Variable sig : nat -> option (list ty * ty).
Hypothesis proj_ok : forall id obs i v T,
  ty_ok (TValue id obs) = true -> dom Abs I (TValue id obs) v ->
  nth_error obs i = Some T -> dom Abs I T (i_proj Abs I (TValue id obs) i v).
Hypothesis elem_ok : forall D X U v x,
  ty_ok D = true -> element_result D X = Some U -> dom Abs I D v ->
  dom Abs I X x -> dom Abs I U (i_elem Abs I D v x).
Hypothesis call_ok : forall d ps R args,
  sig d = Some (ps, R) -> Forall2 (dom Abs I) ps args -> dom Abs I R (i_call Abs I d args).

Abbreviation tyof := (type_of sig).

Lemma typed_value : forall G rho t w s, env_ok Abs I G rho -> tyof G t = Some (TInt w s) ->
  ev rho t = VZ (zval (ev rho t)) /\ tin_range w s (zval (ev rho t)).
Proof. intros G rho t w s Henv Ht. apply (dom_int Abs I). eapply type_sound; eauto. Qed.

(* @N(x) is natural exactly where its obligation 0 <= x, at the type of x,
   holds; at an unsigned machine type it always does. *)
Theorem nat_of_defined : forall G rho w s x, env_ok Abs I G rho ->
  (holds Abs I rho (nat_of_owes w s x) <-> holds Abs I rho (nat_member (to_z x))) /\
  (int_ok w = true -> tyof G x = Some (TInt w false) -> holds Abs I rho (nat_of_owes w false x)).
Proof.
  intros G rho w s x Henv. split.
  - unfold nat_of_owes, to_z. rewrite holds_le, (proj1 (nat_member_sound _ _)).
    cbn [eval map prim_eval zv twrap]. reflexivity.
  - intros Hw Hx. unfold nat_of_owes. rewrite holds_le. cbn [eval zv].
    destruct (typed_value G rho x w false Henv Hx) as [_ R].
    apply (tin_range_machine w false _ (int_ok_width w Hw)) in R.
    unfold in_range, min_int in R. lia.
Qed.

(* @Z(x) of a machine integer x is of z and is x's value exactly, and the
   conversion back into x's type gives x. *)
Theorem z_embedding : forall G rho w s x, env_ok Abs I G rho -> int_ok w = true ->
  tyof G x = Some (TInt w s) ->
  tyof G (to_z x) = Some z_ty /\ ev rho (to_z x) = ev rho x /\
  ev rho (Prim OConvert w s [to_z x]) = ev rho x.
Proof.
  intros G rho w s x Henv Hw Hx.
  destruct (typed_value G rho x w s Henv Hx) as [E R].
  apply (tin_range_machine w s _ (int_ok_width w Hw)) in R.
  split; [unfold to_z; cbn [type_of]; rewrite Hx; reflexivity|].
  unfold to_z. cbn [eval map prim_eval zv twrap].
  rewrite twrap_machine by (apply int_ok_width; exact Hw).
  rewrite wrap_small by (first [apply int_ok_width; exact Hw|exact R]).
  split; symmetry; exact E.
Qed.

(* A value of z converted into a machine type wraps; it is the same value
   exactly where it lies in the type's range, which is what a proof that
   relates the two has to show. *)
Theorem z_narrow : forall G rho w s t, env_ok Abs I G rho -> int_ok w = true ->
  tyof G t = Some z_ty ->
  holds Abs I rho (PEq z_ty (to_z (Prim OConvert w s [t])) t) <->
  holds Abs I rho (PAnd (holds_cmp OLe 0 true (zlit (min_int w s)) t) (holds_cmp OLe 0 true t (zlit (max_int w s)))).
Proof.
  intros G rho w s t Henv Hw Ht. pose proof (int_ok_width w Hw) as W.
  destruct (typed_value G rho t 0 true Henv Ht) as [E _].
  cbn [holds]. rewrite !holds_le. unfold to_z. cbn [eval map prim_eval zv twrap zlit].
  rewrite twrap_machine by exact W. rewrite E at 2.
  set (x := zval (ev rho t)). split.
  - intros H. injection H as H. pose proof (wrap_in_range w s x W) as R. rewrite H in R.
    unfold in_range in R. exact R.
  - intros R. f_equal. apply wrap_small; [exact W|exact R].
Qed.

End Typed.

End Domains.

(* Induction over z is admitted only for a body guarded by nonnegative
   membership of that very binder. A guard for any other variable is not
   enough, nor one occurring in a position not traversed by strip_nat_guard. *)
Theorem z_no_induction : forall sig nf cert lin_ok G H Q e1 e2,
  strip_nat_guard 0 Q = None ->
  chk sig nf cert lin_ok G H (PAll z_ty Q) (EInd cert z_ty e1 e2) = false.
Proof.
  intros sig nf cert lin_ok G H Q e1 e2 N.
  cbn [chk z_ty]. rewrite N. rewrite ?andb_false_r. reflexivity.
Qed.
