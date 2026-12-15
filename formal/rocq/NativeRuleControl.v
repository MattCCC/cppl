(* A compositional success relation for all 19 evidence forms of check_under,
   with induction's finite and natural motives as two derivation rules.
   This is a proof-facing operational interface, not a second executable
   checker. Successful native subcomputations must be connected to these
   premises by a C++ representation/execution refinement; that theorem is
   still open. Resource-limit failures can remove derivations, not add them.
   Normalization and arithmetic are explicit leaf interfaces. *)
From Stdlib Require Import ZArith List Bool Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear
  Normalize FloatFacts IntFacts CheckedSubstitution NativeArithmeticCertificate BoundedKernel.
From CppL Require Import EvidenceArguments NativeNaturalInduction.
Import ListNotations.
Local Open Scope nat_scope.

Definition total_normal (n : term -> option term) (t : term) : term :=
  match n t with Some r => r | None => t end.

Definition checked_ind_base m w Q := checked_pinst m (Lit w false 0%Z) 0 Q.
Definition checked_ind_step m w Q : option prop :=
  match checked_pshift m 1 1 Q with
  | Some shifted =>
      lift1 (fun next => PAll (TInt w false)
        (PImp (pred (Prim OLt w false [Var 0; Lit w false (max_int w false)]) true)
              (PImp Q next)))
        (checked_pinst m (Prim AddWrap w false [Var 0; Lit w false 1%Z]) 0 shifted)
  | None => None
  end.

Lemma checked_ind_base_refines : forall m w Q r,
  checked_ind_base m w Q = Some r -> r = ind_base w Q.
Proof. intros. unfold checked_ind_base in H. unfold ind_base. eapply checked_pinst_refines; eauto. Qed.
Lemma checked_ind_step_refines : forall m w Q r,
  checked_ind_step m w Q = Some r -> r = ind_step w Q.
Proof.
  intros m w Q r E. unfold checked_ind_step in E.
  destruct (checked_pshift m 1 1 Q) as [s|] eqn:S; [|discriminate].
  apply checked_pshift_refines in S. subst s.
  destruct (checked_pinst m (Prim AddWrap w false [Var 0; Lit w false 1%Z]) 0
                         (pshift 1 1 Q)) as [p|] eqn:P; cbn [lift1] in E; [|discriminate].
  apply checked_pinst_refines in P. subst p. inversion E. reflexivity.
Qed.

(* induction_motive in kernel/src/proof.cpp: a finite unsigned binder takes the
   goal's body itself, z takes it without its nonnegative guard, and every
   other binder type has no principle. The two case builders are used only on
   a binder that has a motive. *)
Definition checked_motive m T Q : option prop :=
  match T with TInt w s =>
      if s then (if Nat.eqb w 0 then checked_strip_nat_guard m 0 Q else None)
      else if int_ok w then Some Q else None
  | _ => None end.
Definition checked_motive_base m T B : option prop :=
  match T with TInt w s => if s then checked_natural_base m B else checked_ind_base m w B
  | _ => None end.
Definition checked_motive_step m T B : option prop :=
  match T with TInt w s => if s then checked_natural_step m B else checked_ind_step m w B
  | _ => None end.
Lemma checked_motive_cases : forall m T Q B, checked_motive m T Q = Some B ->
  (exists w, T = TInt w false /\ int_ok w = true /\ B = Q) \/
  (T = TInt 0 true /\ checked_strip_nat_guard m 0 Q = Some B).
Proof.
  intros m T Q B E. destruct T as [w s|id obs|U n|F]; try discriminate E.
  destruct s; cbn [checked_motive] in E.
  - destruct w; [|discriminate E]. right. split; [reflexivity|exact E].
  - left. exists w. destruct (int_ok w) eqn:W; [|discriminate E]. injection E as <-. auto.
Qed.

Section Control.
Variable sig : nat -> option (list ty * ty).
Variable normal : term -> option term.
Variable arithmetic_accept : list ty -> list prop -> prop -> certificate -> bool.
Variable m : nat.

(* The native vectors of locals and hypotheses are read newest first by
   the mathematical interface. Their storage/order representation is a
   separate obligation, not asserted here. *)
Inductive native_rule_accept : list ty -> list (prop * nat) -> prop -> evid certificate -> Prop :=
| NRRefl : forall G H T a b x y,
    normal a = Some x -> normal b = Some y -> term_eqb x y = true ->
    native_rule_accept G H (PEq T a b) ERefl
| NRAllI : forall G H T T' Q e,
    ty_eqb T T' = true -> native_rule_accept (T'::G) H Q e ->
    native_rule_accept G H (PAll T' Q) (EAllI T e)
| NRAllE : forall G H T B e t R P,
    Typing.valid sig G (PAll T B) = true -> native_rule_accept G H (PAll T B) e ->
    teq (type_of sig G t) T = true -> checked_pinst m t 0 B = Some R -> prop_eqb R P = true ->
    native_rule_accept G H P (EAllE (PAll T B) e t)
| NRHyp : forall G H k A n R P,
    nth_error H k = Some (A,n) -> n <= length G ->
    checked_pshift m (length G-n) 0 A = Some R -> prop_eqb R P = true ->
    native_rule_accept G H P (EHyp k)
| NRImpI : forall G H A A' B e,
    prop_eqb A A' = true -> native_rule_accept G ((A',length G)::H) B e ->
    native_rule_accept G H (PImp A' B) (EImpI A e)
| NRImpE : forall G H A B e1 e2 P,
    Typing.valid sig G (PImp A B) = true -> native_rule_accept G H (PImp A B) e1 ->
    native_rule_accept G H A e2 -> prop_eqb B P = true ->
    native_rule_accept G H P (EImpE (PImp A B) e1 e2)
| NREqE : forall G H T a b motive e1 e2 R S P,
    Typing.valid sig G (PEq T a b) = true -> native_rule_accept G H (PEq T a b) e1 ->
    Typing.valid sig (T::G) motive = true -> checked_pinst m b 0 motive = Some R ->
    native_rule_accept G H R e2 -> checked_pinst m a 0 motive = Some S -> prop_eqb S P = true ->
    native_rule_accept G H P (EEqE T a b motive e1 e2)
| NRCond : forall G H w s c t f motive e1 e2 S Rtrue Rfalse P,
    teq (type_of sig G (Prim OSelect w s [c;t;f])) (TInt w s) = true ->
    Typing.valid sig (TInt w s::G) motive = true ->
    checked_pinst m (Prim OSelect w s [c;t;f]) 0 motive = Some S -> prop_eqb S P = true ->
    checked_pinst m t 0 motive = Some Rtrue -> checked_pinst m f 0 motive = Some Rfalse ->
    native_rule_accept G H (PImp (pred c true) Rtrue) e1 ->
    native_rule_accept G H (PImp (pred c false) Rfalse) e2 ->
    native_rule_accept G H P (ECond (TInt w s) c t f motive e1 e2)
| NRLin : forall G H fs k P,
    is_eq_or_false P = true -> native_fact_accept G H fs ->
    arithmetic_accept G (map fst fs) P k = true -> native_rule_accept G H P (ELin fs k)
| NRAndI : forall G H A B e1 e2,
    native_rule_accept G H A e1 -> native_rule_accept G H B e2 ->
    native_rule_accept G H (PAnd A B) (EAndI e1 e2)
| NRAndE : forall G H A B e (side : bool) P,
    Typing.valid sig G (PAnd A B) = true -> native_rule_accept G H (PAnd A B) e ->
    prop_eqb (if side then B else A) P = true -> native_rule_accept G H P (EAndE (PAnd A B) e side)
| NROrI : forall G H A B e (side : bool),
    native_rule_accept G H (if side then B else A) e ->
    native_rule_accept G H (POr A B) (EOrI e side)
| NROrE : forall G H A B e0 e1 e2 P,
    Typing.valid sig G (POr A B) = true -> native_rule_accept G H (POr A B) e0 ->
    native_rule_accept G H (PImp A P) e1 -> native_rule_accept G H (PImp B P) e2 ->
    native_rule_accept G H P (EOrE (POr A B) e0 e1 e2)
| NRFalseE : forall G H P e,
    native_rule_accept G H PFalse e -> native_rule_accept G H P (EFalseE e)
| NRInd : forall G H w T Q b s e1 e2,
    ty_eqb T (TInt w false) = true -> checked_ind_base m w Q = Some b ->
    native_rule_accept G H b e1 -> checked_ind_step m w Q = Some s -> native_rule_accept G H s e2 ->
    native_rule_accept G H (PAll (TInt w false) Q) (EInd T e1 e2)
| NRNat : forall G H T Q B b s e1 e2,
    ty_eqb T (TInt 0 true) = true -> checked_strip_nat_guard m 0 Q = Some B ->
    checked_natural_base m B = Some b -> native_rule_accept G H b e1 ->
    checked_natural_step m B = Some s -> native_rule_accept G H s e2 ->
    native_rule_accept G H (PAll (TInt 0 true) Q) (EInd T e1 e2)
| NRExI : forall G H T t B e R P,
    Typing.valid sig G (PEx T B) = true -> prop_eqb (PEx T B) P = true ->
    teq (type_of sig G t) T = true -> checked_pinst m t 0 B = Some R -> native_rule_accept G H R e ->
    native_rule_accept G H P (EExI T t B e)
| NRExE : forall G H T B e1 e2 R P,
    Typing.valid sig G (PEx T B) = true -> native_rule_accept G H (PEx T B) e1 ->
    checked_pshift m 1 0 P = Some R -> native_rule_accept G H (PAll T (PImp B R)) e2 ->
    native_rule_accept G H P (EExE (PEx T B) e1 e2)
| NRFloat : forall G H k ts Q P,
    float_row k ts = Some Q -> prop_eqb Q P = true -> native_rule_accept G H P (EFloat k ts)
| NRInt : forall G H k ts Q P,
    int_row k ts = Some Q -> prop_eqb Q P = true -> native_rule_accept G H P (EInt k ts)
with native_fact_accept : list ty -> list (prop * nat) -> list (prop * evid certificate) -> Prop :=
| NFactNil : forall G H, native_fact_accept G H []
| NFactCons : forall G H F e fs,
    Typing.valid sig G F = true -> is_eq F = true -> native_rule_accept G H F e ->
    native_fact_accept G H fs -> native_fact_accept G H ((F,e)::fs).

Scheme native_rule_ind := Induction for native_rule_accept Sort Prop
  with native_fact_ind := Induction for native_fact_accept Sort Prop.
Combined Scheme native_rule_fact_ind from native_rule_ind, native_fact_ind.

(* Without the guard no induction evidence derives a goal over z. *)
Theorem unguarded_induction_underivable : forall G H Q T e1 e2,
  strip_nat_guard 0 Q = None -> ~ native_rule_accept G H (PAll (TInt 0 true) Q) (EInd T e1 e2).
Proof.
  intros G H Q T e1 e2 N D. inversion D; subst.
  match goal with X : checked_strip_nat_guard _ _ _ = Some _ |- _ =>
    apply checked_strip_nat_guard_refines in X; congruence end.
Qed.

Definition facts_bool_with_normal (spec : term -> term) (decide : list ty -> list prop -> prop -> certificate -> bool) G H
    : list (prop * evid certificate) -> bool :=
  fix go (fs : list (prop * evid certificate)) : bool :=
  match fs with
  | [] => true
  | (F,e)::rest => Typing.valid sig G F && is_eq F &&
      chk sig spec certificate decide G H F e && go rest
  end.

Definition facts_bool_with := facts_bool_with_normal (total_normal normal).
Definition facts_bool := facts_bool_with arithmetic_accept.

(* Only local operation results and recursive successes are premises. No
   premise says the native kernel is correct or that its verdict matches Coq. *)
Local Ltac substitute_success :=
  repeat match goal with
  | H : checked_pinst _ _ _ _ = Some ?r |- _ => apply checked_pinst_refines in H; subst r
  | H : checked_pshift _ _ _ _ = Some ?r |- _ => apply checked_pshift_refines in H; subst r
  | H : checked_ind_base _ _ _ = Some ?r |- _ => apply checked_ind_base_refines in H; subst r
  | H : checked_ind_step _ _ _ = Some ?r |- _ => apply checked_ind_step_refines in H; subst r
  | H : checked_natural_base _ _ = Some ?r |- _ => apply checked_natural_base_exact in H; subst r
  | H : checked_natural_step _ _ = Some ?r |- _ => apply checked_natural_step_exact in H; subst r
  | H : checked_strip_nat_guard _ _ _ = Some _ |- _ => apply checked_strip_nat_guard_refines in H
  end.
Local Ltac rewrite_success :=
  repeat match goal with
  | H : ?x = Some ?y |- context[?x] => progress rewrite H
  | H : ?x = true |- context[?x] => progress rewrite H
  end.

Theorem native_control_refines_with_normal : forall (spec : term -> term) decide,
  (forall t r, normal t = Some r -> spec t = r) ->
  (forall G Fs P k, arithmetic_accept G Fs P k = true -> decide G Fs P k = true) ->
  (forall G H P e, native_rule_accept G H P e ->
    chk sig spec certificate decide G H P e = true) /\
  (forall G H fs, native_fact_accept G H fs -> facts_bool_with_normal spec decide G H fs = true).
Proof.
  intros spec decide Normal Refines.
  apply native_rule_fact_ind; intros; substitute_success; cbn [chk facts_bool_with_normal].
  - repeat match goal with
      | H : normal ?t = Some ?r |- context[spec ?t] => rewrite (Normal t r H)
      end. rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - (* The nested list traversal in chk and facts_bool are definitionally identical. *)
    match goal with
    | B : facts_bool_with_normal spec decide ?G ?H ?fs = true,
      E : arithmetic_accept ?G (map fst ?fs) ?P ?k = true |- _ =>
        apply Refines in E;
        change (is_eq_or_false P && facts_bool_with_normal spec decide G H fs && decide G (map fst fs) P k = true)
    end.
    rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. destruct w; reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - rewrite_success. reflexivity.
  - reflexivity.
  - rewrite_success. reflexivity.
Qed.

(* Keep the original API; callers with a partial normalizer may instead
   supply the successful-result correspondence to an independent normalizer. *)
Theorem native_control_refines_to : forall decide,
  (forall G Fs P k, arithmetic_accept G Fs P k = true -> decide G Fs P k = true) ->
  (forall G H P e, native_rule_accept G H P e ->
    chk sig (total_normal normal) certificate decide G H P e = true) /\
  (forall G H fs, native_fact_accept G H fs -> facts_bool_with decide G H fs = true).
Proof.
  intros decide D. unfold facts_bool_with.
  apply native_control_refines_with_normal; [|exact D].
  intros t r E. unfold total_normal. now rewrite E.
Qed.

Corollary native_rule_refines_with_normal : forall (spec : term -> term) decide,
  (forall t r, normal t = Some r -> spec t = r) ->
  (forall G Fs P k, arithmetic_accept G Fs P k = true -> decide G Fs P k = true) ->
  forall G H P e, native_rule_accept G H P e ->
  chk sig spec certificate decide G H P e = true.
Proof. intros spec decide N A. exact (proj1 (native_control_refines_with_normal spec decide N A)). Qed.

Corollary native_rule_refines_to : forall decide,
  (forall G Fs P k, arithmetic_accept G Fs P k = true -> decide G Fs P k = true) ->
  forall G H P e, native_rule_accept G H P e ->
  chk sig (total_normal normal) certificate decide G H P e = true.
Proof. intros decide H. exact (proj1 (native_control_refines_to decide H)). Qed.

Theorem native_control_refines :
  (forall G H P e, native_rule_accept G H P e ->
    chk sig (total_normal normal) certificate arithmetic_accept G H P e = true) /\
  (forall G H fs, native_fact_accept G H fs -> facts_bool G H fs = true).
Proof. apply native_control_refines_to. auto. Qed.

Corollary native_rule_refines : forall G H P e,
  native_rule_accept G H P e -> chk sig (total_normal normal) certificate arithmetic_accept G H P e = true.
Proof. exact (proj1 native_control_refines). Qed.
End Control.

(* Closed instance with the existing Coq normalizer, translator and the
   bounded certificate algorithm. This establishes soundness of the entire
   proof-facing control relation in this instance. It does NOT prove that
   native C++ execution produces a derivation of the relation. *)
Theorem bounded_control_sound : forall (C : context) (M : model C) m P e,
  Typing.valid (c_sig C) [] P = true ->
  native_rule_accept (c_sig C) (fun t => Some (nf (c_sig C) (c_body C) t))
    (lin_ok_with native_check_certificate (c_sig C) (c_body C)) m [] [] P e ->
  Semantics.holds (m_carrier C M) (m_interp C M) [] P.
Proof.
  intros C M m P e V R. apply (bounded_kernel_sound C M P e).
  unfold bounded_kernel_check. revert R.
  generalize (nf (c_sig C) (c_body C))
    (lin_ok_with native_check_certificate (c_sig C) (c_body C)).
  intros normal decide R. unfold check. rewrite V. cbn [andb].
  exact (native_rule_refines _ _ _ _ _ _ _ _ R).
Qed.
