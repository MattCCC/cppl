(* Derived rules: the compositions of kernel rules that proof statements
   elaborate to, each stated as the rule it is used as (KERNEL.md 17).

   The obligations generator (compiler/obligations/src/generate_proofs.cpp)
   hands the kernel nothing but evidence built from the kernel's own rules, so
   a proof statement adds no rule and no trust: the kernel checks the
   composition rule by rule, and check_sound covers it already. What is stated
   here is the rule the composition amounts to. The checker accepts the
   composed evidence exactly when it accepts the parts, so the construct is
   neither weaker nor stronger than its specification says, and the rule is
   sound read on its own.

   Automation composes kernel rules the same way where it rewrites, closes a
   goal by definition, takes cases, or links a contract's theorem to its body,
   and the generator where it closes a proof over the trusted laws it rests on,
   discharges them where that proof is used, and closes an omitted case; those
   compositions are stated here too. Termination measures are not composed:
   each descent is an obligation of its own, and what is proven of them is that
   the order they descend in is well founded, and that a recursion group whose
   calls all descend supports well-founded induction over its invocations.
   Which calls a body makes is a matter of VIR's execution, which the model
   does not state.

   That the generator builds these compositions, and no others, rests on
   reading it: the definitions below name the C++ function each one mirrors. *)

From Stdlib Require Import ZArith Zwf List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear.

Lemma op_eqb_refl : forall o, op_eqb o o = true.
Proof. destruct o; reflexivity. Qed.

Lemma fop_eqb_refl : forall o, fop_eqb o o = true.
Proof. destruct o; reflexivity. Qed.

Lemma term_eqb_refl : forall t, term_eqb t t = true.
Proof.
  induction t using term_ind'; simpl.
  - apply Nat.eqb_refl.
  - rewrite Nat.eqb_refl, Bool.eqb_reflx, Z.eqb_refl. reflexivity.
  - rewrite Nat.eqb_refl. simpl.
    induction H as [|x xs Hx _ IH]; [reflexivity|]. simpl. rewrite Hx. exact IH.
  - rewrite op_eqb_refl, Nat.eqb_refl, Bool.eqb_reflx. simpl.
    induction H as [|x xs Hx _ IH]; [reflexivity|]. simpl. rewrite Hx. exact IH.
  - rewrite ty_eqb_refl, Nat.eqb_refl, IHt. reflexivity.
  - rewrite ty_eqb_refl, IHt1, IHt2. reflexivity.
  - rewrite (proj2 (fmt_eqb_eq Fl Fl) eq_refl), Z.eqb_refl. reflexivity.
  - rewrite fop_eqb_refl, ty_eqb_refl. simpl.
    induction H as [|x xs Hx _ IH]; [reflexivity|]. simpl. rewrite Hx. exact IH.
Qed.

Lemma prop_eqb_refl : forall P, prop_eqb P P = true.
Proof.
  induction P; simpl; rewrite ?ty_eqb_refl, ?term_eqb_refl, ?IHP, ?IHP1, ?IHP2; reflexivity.
Qed.

(* A term or proposition shifted past a binder and instantiated at it is what
   it was: the binder never occurs. *)
Lemma inst_shift : forall t a k, inst a k (shift 1 k t) = t.
Proof.
  induction t using term_ind'; intros a k; simpl.
  - destruct (Nat.ltb i k) eqn:E; simpl.
    + apply Nat.ltb_lt in E.
      destruct (Nat.eqb i k) eqn:E2; [apply Nat.eqb_eq in E2; lia|].
      destruct (Nat.ltb k i) eqn:E3; [apply Nat.ltb_lt in E3; lia|reflexivity].
    + apply Nat.ltb_ge in E.
      destruct (Nat.eqb (i + 1) k) eqn:E2; [apply Nat.eqb_eq in E2; lia|].
      destruct (Nat.ltb k (i + 1)) eqn:E3; [|apply Nat.ltb_ge in E3; lia].
      f_equal. lia.
  - reflexivity.
  - f_equal. rewrite map_map. induction H as [|x xs Hx _ IH]; simpl; [reflexivity|].
    rewrite Hx. f_equal. exact IH.
  - f_equal. rewrite map_map. induction H as [|x xs Hx _ IH]; simpl; [reflexivity|].
    rewrite Hx. f_equal. exact IH.
  - f_equal. apply IHt.
  - f_equal; [apply IHt1|apply IHt2].
  - reflexivity.
  - f_equal. rewrite map_map. induction H as [|x xs Hx _ IH]; simpl; [reflexivity|].
    rewrite Hx. f_equal. exact IH.
Qed.

Lemma pinst_pshift : forall P a k, pinst a k (pshift 1 k P) = P.
Proof.
  induction P; intros a k; simpl; f_equal; auto using inst_shift.
Qed.

(* Shifting past n binders and then past m more, at a cutoff the first shift
   has already cleared, is shifting past all of them at once. *)
Lemma shift_shift0 : forall t n m c, (c <= n)%nat -> shift m c (shift n 0 t) = shift (n + m) 0 t.
Proof.
  induction t using term_ind'; intros n m c Hc; simpl.
  - destruct (Nat.ltb (i + n) c) eqn:E; [apply Nat.ltb_lt in E; lia|]. f_equal. lia.
  - reflexivity.
  - f_equal. rewrite map_map. induction H as [|x xs Hx _ IH]; simpl; [reflexivity|].
    rewrite Hx by exact Hc. f_equal. exact IH.
  - f_equal. rewrite map_map. induction H as [|x xs Hx _ IH]; simpl; [reflexivity|].
    rewrite Hx by exact Hc. f_equal. exact IH.
  - f_equal. apply IHt, Hc.
  - f_equal; [apply IHt1, Hc|apply IHt2, Hc].
  - reflexivity.
  - f_equal. rewrite map_map. induction H as [|x xs Hx _ IH]; simpl; [reflexivity|].
    rewrite Hx by exact Hc. f_equal. exact IH.
Qed.

Lemma shift_succ : forall t k, shift 1 k (shift k 0 t) = shift (S k) 0 t.
Proof. intros t k. rewrite shift_shift0 by lia. f_equal. lia. Qed.

Lemma shift_one_succ : forall t k, shift 1 0 (shift (S k) 0 t) = shift (S (S k)) 0 t.
Proof. intros t k. rewrite shift_shift0 by lia. f_equal. lia. Qed.

(* A rewrite's context (make_rewrite_context in generate_evidence.cpp): the
   goal restated beneath the hole, then every occurrence of the target, as the
   kernel compares terms, taken out of it for the hole. Calls and primitives
   are searched; nothing else is (abstract_occurrences). *)
Fixpoint abst (x : term) (k : nat) (t : term) : term :=
  if term_eqb t x then Var k
  else match t with
       | Call d ts => Call d (map (abst x k) ts)
       | Prim o w s ts => Prim o w s (map (abst x k) ts)
       | _ => t
       end.

Fixpoint pabst (x : term) (k : nat) (P : prop) : prop :=
  match P with
  | PEq T a b => PEq T (abst x k a) (abst x k b)
  | PAll T Q => PAll T (pabst (shift 1 0 x) (S k) Q)
  | PEx T Q => PEx T (pabst (shift 1 0 x) (S k) Q)
  | PImp A B => PImp (pabst x k A) (pabst x k B)
  | PAnd A B => PAnd (pabst x k A) (pabst x k B)
  | POr A B => POr (pabst x k A) (pabst x k B)
  | PFalse => PFalse
  end.

Definition rewrite_context (P : prop) (a : term) : prop := pabst (shift 1 0 a) 0 (pshift 1 0 P).

Lemma abst_leaf : forall x k t, term_eqb t x = false ->
  match t with Call _ _ | Prim _ _ _ _ => False | _ => True end -> abst x k t = t.
Proof. intros x k t E L. destruct t; cbn [abst]; rewrite E; try reflexivity; cbn in L; contradiction. Qed.

Lemma abst_hit_inst : forall t k a, term_eqb (shift 1 k t) (shift (S k) 0 a) = true ->
  inst a k (abst (shift (S k) 0 a) k (shift 1 k t)) = t.
Proof.
  intros t k a E.
  assert (A : abst (shift (S k) 0 a) k (shift 1 k t) = Var k)
    by (revert E; destruct (shift 1 k t); intros E; cbn [abst]; rewrite E; reflexivity).
  rewrite A. cbn [inst]. rewrite Nat.eqb_refl.
  apply term_eqb_eq in E. rewrite <- shift_succ in E. apply (f_equal (inst a k)) in E.
  rewrite !inst_shift in E. symmetry. exact E.
Qed.

(* Filling the context at the target gives back the term it was taken from. *)
Lemma abst_inst : forall t k a, inst a k (abst (shift (S k) 0 a) k (shift 1 k t)) = t.
Proof.
  induction t using term_ind'; intros k a;
    match goal with |- inst a k (abst ?x k ?u) = _ =>
      destruct (term_eqb u x) eqn:E; [apply abst_hit_inst, E|] end.
  - rewrite abst_leaf; [apply inst_shift|exact E|]. cbn [shift]. destruct (Nat.ltb i k); exact I.
  - rewrite abst_leaf; [apply inst_shift|exact E|exact I].
  - cbn [shift] in E |- *. cbn [abst]. rewrite E. clear E. cbn [inst]. f_equal. rewrite !map_map.
    induction H as [|y ys Hy _ IH]; cbn [map]; [reflexivity|]. rewrite Hy. f_equal. exact IH.
  - cbn [shift] in E |- *. cbn [abst]. rewrite E. clear E. cbn [inst]. f_equal. rewrite !map_map.
    induction H as [|y ys Hy _ IH]; cbn [map]; [reflexivity|]. rewrite Hy. f_equal. exact IH.
  - rewrite abst_leaf; [apply inst_shift|exact E|exact I].
  - rewrite abst_leaf; [apply inst_shift|exact E|exact I].
  - rewrite abst_leaf; [apply inst_shift|exact E|exact I].
  - rewrite abst_leaf; [apply inst_shift|exact E|exact I].
Qed.

Lemma pabst_inst : forall P k a, pinst a k (pabst (shift (S k) 0 a) k (pshift 1 k P)) = P.
Proof.
  induction P; intros k a; cbn [pshift pabst pinst];
    rewrite ?shift_one_succ, ?abst_inst, ?IHP, ?IHP1, ?IHP2; reflexivity.
Qed.

(* So the context a rewrite builds is one the goal is the instance of, at the
   side rewritten. *)
Theorem rewrite_context_inst : forall P a, pinst a 0 (rewrite_context P a) = P.
Proof. intros P a. exact (pabst_inst P 0 a). Qed.

(* The quantifiers a goal leads with, outermost first (under_quantifiers in
   generate_evidence.cpp). *)
Fixpoint palls (Ts : list ty) (Q : prop) : prop :=
  match Ts with
  | [] => Q
  | T :: Ts' => PAll T (palls Ts' Q)
  end.

Section Compositions.

Variable sig : nat -> option (list ty * ty).
Variable nf : term -> term.
Variable cert : Type.
Variable lin_ok : list ty -> list prop -> prop -> cert -> bool.

(* Evidence closed over the goal's quantifiers, the outermost introduced last
   (quantify in generate_evidence.cpp). *)
Fixpoint quantify (Ts : list ty) (e : evid cert) : evid cert :=
  match Ts with
  | [] => e
  | T :: Ts' => EAllI cert T (quantify Ts' e)
  end.

(* `let h : P = ev; rest` (RFC 0024; establish in generate_proofs.cpp): the
   implication P -> Q introduced over the rest of the body and eliminated at
   the evidence for P. *)
Definition elet (P Q : prop) (rest ev : evid cert) : evid cert :=
  EImpE cert (PImp P Q) (EImpI cert P rest) ev.

(* Introducing the goal's quantifiers is checking underneath them. *)
Lemma chk_quantify : forall Ts G H Q e,
  chk sig nf cert lin_ok G H (palls Ts Q) (quantify Ts e) =
  chk sig nf cert lin_ok (rev Ts ++ G) H Q e.
Proof.
  induction Ts as [|T Ts IH]; intros G H Q e; [reflexivity|].
  cbn [palls quantify chk]. rewrite ty_eqb_refl, IH. cbn [rev andb].
  rewrite <- app_assoc. reflexivity.
Qed.

(* PROOF-012 to PROOF-015: the evidence is checked against P in the context
   standing at the `let`, without h; the rest is checked against the goal with
   P added as the newest hypothesis. Nothing else is required, and nothing
   less. *)
Theorem chk_let : forall G H P Q rest ev,
  chk sig nf cert lin_ok G H Q (elet P Q rest ev) =
  valid sig G P && valid sig G Q && chk sig nf cert lin_ok G H P ev &&
  chk sig nf cert lin_ok G ((P, length G) :: H) Q rest.
Proof.
  intros G H P Q rest ev. unfold elet. cbn [chk valid]. rewrite !prop_eqb_refl.
  destruct (valid sig G P), (valid sig G Q), (chk sig nf cert lin_ok G H P ev),
    (chk sig nf cert lin_ok G ((P, length G) :: H) Q rest); reflexivity.
Qed.

(* As the generator closes it: P stated underneath the goal's quantifiers. *)
Theorem chk_let_quantified : forall Ts G H P Q rest ev,
  chk sig nf cert lin_ok G H (palls Ts Q) (quantify Ts (elet P Q rest ev)) =
  valid sig (rev Ts ++ G) P && valid sig (rev Ts ++ G) Q &&
  chk sig nf cert lin_ok (rev Ts ++ G) H P ev &&
  chk sig nf cert lin_ok (rev Ts ++ G) ((P, (length Ts + length G)%nat) :: H) Q rest.
Proof.
  intros. rewrite chk_quantify, chk_let, length_app, length_rev. reflexivity.
Qed.

(* At the top: the `let` is accepted exactly when its evidence proves P and
   its rest proves P -> Q. *)
Theorem check_let : forall P Q rest ev,
  check sig nf cert lin_ok Q (elet P Q rest ev) =
  check sig nf cert lin_ok P ev && check sig nf cert lin_ok (PImp P Q) (EImpI cert P rest).
Proof.
  intros P Q rest ev. unfold check. rewrite chk_let. cbn [chk valid length]. rewrite prop_eqb_refl.
  destruct (valid sig [] P), (valid sig [] Q), (chk sig nf cert lin_ok [] [] P ev),
    (chk sig nf cert lin_ok [] [(P, 0%nat)] Q rest); reflexivity.
Qed.

(* `assume h : A;` (suppose in generate_proofs.cpp): the goal's quantifiers
   introduced, then the premise the goal supposes. Nothing is supposed that the
   goal does not: the rest is checked with exactly A added. *)
Theorem chk_assume : forall Ts G H A B rest,
  chk sig nf cert lin_ok G H (palls Ts (PImp A B)) (quantify Ts (EImpI cert A rest)) =
  chk sig nf cert lin_ok (rev Ts ++ G) ((A, (length Ts + length G)%nat) :: H) B rest.
Proof.
  intros. rewrite chk_quantify. cbn [chk]. rewrite prop_eqb_refl, length_app, length_rev. reflexivity.
Qed.

(* `rewrite e; rest` (transport in generate_proofs.cpp): the goal is the motive
   at the equality's left side, and the rest proves it at the right side. *)
Theorem chk_rewrite : forall G H T a b C e rest,
  chk sig nf cert lin_ok G H (pinst a 0 C) (EEqE cert T a b C e rest) =
  valid sig G (PEq T a b) && chk sig nf cert lin_ok G H (PEq T a b) e &&
  valid sig (T :: G) C && chk sig nf cert lin_ok G H (pinst b 0 C) rest.
Proof.
  intros. cbn [chk]. rewrite prop_eqb_refl, andb_true_r. reflexivity.
Qed.

(* One split of `cases` (prove_cases in generate_cases.cpp): conditional
   elimination at a boolean discriminator whose two arms are both 1, under a
   motive that does not mention them, so each case proves the goal itself with
   the discriminator's truth, or its falsity, supposed. The last case, where
   every discriminator is false, is a `let` of their conjunction. *)
Definition esplit (c : term) (Q : prop) (e1 e2 : evid cert) : evid cert :=
  ECond cert u1 c (Lit 1 false 1) (Lit 1 false 1) (pshift 1 0 Q)
    (EImpI cert (pred c true) e1) (EImpI cert (pred c false) e2).

Lemma teq_select : forall G c,
  teq (type_of sig G (Prim OSelect 1 false [c; Lit 1 false 1; Lit 1 false 1])) (TInt 1 false) =
  teq (type_of sig G c) (TInt 1 false).
Proof.
  intros G c. cbn [type_of]. change u1 with (TInt 1 false). cbn.
  destruct (teq (type_of sig G c) (TInt 1 false)); reflexivity.
Qed.

Theorem chk_split : forall G H c Q e1 e2,
  chk sig nf cert lin_ok G H Q (esplit c Q e1 e2) =
  teq (type_of sig G c) u1 && valid sig G Q &&
  chk sig nf cert lin_ok G ((pred c true, length G) :: H) Q e1 &&
  chk sig nf cert lin_ok G ((pred c false, length G) :: H) Q e2.
Proof.
  intros. unfold esplit, u1. cbn [chk]. rewrite teq_select, !pinst_pshift, !prop_eqb_refl.
  pose proof (valid_pshift sig Q [] [TInt 1 false] G) as V. cbn [app length] in V. rewrite V.
  destruct (teq (type_of sig G c) (TInt 1 false)), (valid sig G Q),
    (chk sig nf cert lin_ok G ((pred c true, length G) :: H) Q e1),
    (chk sig nf cert lin_ok G ((pred c false, length G) :: H) Q e2); reflexivity.
Qed.

(* `contradiction e;` and an omitted case (prove_contradiction in
   generate_detail.hpp): the standing premises and the named evidence refuted
   into False by linear arithmetic, then falsity elimination. The goal takes
   no part: the same evidence closes every goal or none. *)
Definition econtra (fs : list (prop * evid cert)) (k : cert) : evid cert :=
  EFalseE cert (ELin cert fs k).

Theorem chk_contradiction : forall G H Q fs k,
  chk sig nf cert lin_ok G H Q (econtra fs k) = chk sig nf cert lin_ok G H PFalse (ELin cert fs k).
Proof. reflexivity. Qed.

Corollary contradiction_goal_free : forall G H Q Q' fs k,
  chk sig nf cert lin_ok G H Q (econtra fs k) = chk sig nf cert lin_ok G H Q' (econtra fs k).
Proof. reflexivity. Qed.

(* `induction x { zero => ... successor(n) => ... }` (prove_induction in
   generate_cases.cpp): unsigned induction, its step introduced as the binder,
   the range premise and the hypothesis, in that order. *)
Definition range_premise (w : nat) : prop :=
  pred (Prim OLt w false [Var 0; Lit w false (max_int w false)]) true.

Definition successor_goal (w : nat) (Q : prop) : prop :=
  pinst (Prim AddWrap w false [Var 0; Lit w false 1]) 0 (pshift 1 1 Q).

Definition einduction (w : nat) (Q : prop) (zero arm : evid cert) : evid cert :=
  EInd cert (TInt w false) zero
    (EAllI cert (TInt w false) (EImpI cert (range_premise w) (EImpI cert Q arm))).

Theorem chk_induction : forall G H w Q zero arm,
  chk sig nf cert lin_ok G H (PAll (TInt w false) Q) (einduction w Q zero arm) =
  chk sig nf cert lin_ok G H (ind_base w Q) zero &&
  chk sig nf cert lin_ok (TInt w false :: G)
    ((Q, S (length G)) :: (range_premise w, S (length G)) :: H) (successor_goal w Q) arm.
Proof.
  intros. unfold einduction, range_premise, successor_goal. cbn [chk length].
  unfold ind_step. cbv beta iota. rewrite !ty_eqb_refl, !prop_eqb_refl.
  reflexivity.
Qed.

(* The premises an implication chain supposes, outermost first. *)
Fixpoint pimps (As : list prop) (B : prop) : prop :=
  match As with
  | [] => B
  | A :: As' => PImp A (pimps As' B)
  end.

(* `apply q;` (apply in generate_proofs.cpp): the evidence for the chain
   eliminated at each premise in turn, outermost first, each discharged by the
   evidence the statements after it build. *)
Fixpoint eapply (ps : list (prop * evid cert)) (B : prop) (e : evid cert) : evid cert :=
  match ps with
  | [] => e
  | (A, d) :: ps' => eapply ps' B (EImpE cert (PImp A (pimps (map fst ps') B)) e d)
  end.

Theorem chk_apply : forall ps A d G H B e,
  chk sig nf cert lin_ok G H B (eapply ((A, d) :: ps) B e) =
  valid sig G (pimps (A :: map fst ps) B) &&
  chk sig nf cert lin_ok G H (pimps (A :: map fst ps) B) e &&
  forallb (fun p => chk sig nf cert lin_ok G H (fst p) (snd p)) ((A, d) :: ps).
Proof.
  induction ps as [|[A' d'] ps IH]; intros A d G H B e.
  - cbn [eapply map fst snd pimps forallb chk valid]. rewrite prop_eqb_refl.
    destruct (valid sig G A), (valid sig G B), (chk sig nf cert lin_ok G H (PImp A B) e),
      (chk sig nf cert lin_ok G H A d); reflexivity.
  - change (eapply ((A, d) :: (A', d') :: ps) B e) with
      (eapply ((A', d') :: ps) B (EImpE cert (PImp A (pimps (map fst ((A', d') :: ps)) B)) e d)).
    rewrite IH. cbn [map fst snd pimps forallb chk valid]. rewrite prop_eqb_refl.
    destruct (valid sig G A), (valid sig G A'), (valid sig G (pimps (map fst ps) B)),
      (chk sig nf cert lin_ok G H (PImp A (PImp A' (pimps (map fst ps) B))) e),
      (chk sig nf cert lin_ok G H A d), (chk sig nf cert lin_ok G H A' d'),
      (forallb (fun p => chk sig nf cert lin_ok G H (fst p) (snd p)) ps); reflexivity.
Qed.

(* `q(t1, ..., tn)` (instantiate_evidence in generate_evidence.cpp): universal
   elimination at each argument in turn, the proposition instantiated by the
   generator as it goes. *)
Fixpoint instantiated (P : prop) (ts : list term) : option prop :=
  match ts with
  | [] => Some P
  | t :: ts' => match P with PAll _ B => instantiated (pinst t 0 B) ts' | _ => None end
  end.

Fixpoint einst (P : prop) (e : evid cert) (ts : list term) : evid cert :=
  match ts with
  | [] => e
  | t :: ts' => match P with PAll _ B => einst (pinst t 0 B) (EAllE cert P e t) ts' | _ => e end
  end.

(* Each argument has the type its quantifier binds. *)
Fixpoint args_ok (G : list ty) (P : prop) (ts : list term) : bool :=
  match ts with
  | [] => true
  | t :: ts' =>
      match P with
      | PAll T B => teq (type_of sig G t) T && args_ok G (pinst t 0 B) ts'
      | _ => false
      end
  end.

(* Instantiating a proposition keeps it well formed only where every admitted
   definition has a supported result type, as Context::define ensures. *)
Theorem chk_instantiate :
  (forall d ps R, sig d = Some (ps, R) -> ty_ok R = true) ->
  forall ts t G H P e R,
  instantiated P (t :: ts) = Some R ->
  chk sig nf cert lin_ok G H R (einst P e (t :: ts)) =
  valid sig G P && chk sig nf cert lin_ok G H P e && args_ok G P (t :: ts).
Proof.
  intros sig_ok. induction ts as [|t' ts IH]; intros t G H P e R HR;
    (destruct P as [|T B| | | | | ]; try (cbn in HR; discriminate HR)).
  - cbn [instantiated] in HR. injection HR as <-. cbn [einst args_ok chk]. rewrite prop_eqb_refl.
    destruct (valid sig G (PAll T B)), (chk sig nf cert lin_ok G H (PAll T B) e),
      (teq (type_of sig G t) T); reflexivity.
  - change (einst (PAll T B) e (t :: t' :: ts)) with
      (einst (pinst t 0 B) (EAllE cert (PAll T B) e t) (t' :: ts)).
    rewrite (IH t' G H (pinst t 0 B) _ R HR).
    change (args_ok G (PAll T B) (t :: t' :: ts)) with
      (teq (type_of sig G t) T && args_ok G (pinst t 0 B) (t' :: ts)).
    cbn [chk]. rewrite prop_eqb_refl.
    destruct (valid sig G (PAll T B)) eqn:V, (teq (type_of sig G t) T) eqn:Tt;
      [cbn [valid] in V; apply andb_true_iff in V as [_ VB];
       rewrite (valid_pinst0 sig sig_ok B G T t (teq_true _ _ Tt) VB)|..];
      destruct (valid sig G (pinst t 0 B)), (chk sig nf cert lin_ok G H (PAll T B) e),
        (args_ok G (pinst t 0 B) (t' :: ts)); reflexivity.
Qed.

(* Definitional conversion of an equality (convert_equality in
   generate_evidence.cpp): evidence for a = b offered for the goal c = d, two
   equality eliminations at reflexivity, the right side rewritten first, then
   the left. *)
Definition econvert (T : ty) (a b c d : term) (e : evid cert) : evid cert :=
  EEqE cert T c a (PEq T (Var 0) (shift 1 0 d)) (ERefl cert)
    (EEqE cert T d b (PEq T (shift 1 0 a) (Var 0)) (ERefl cert) e).

(* Where every definition has a supported result type, the conversion is
   accepted exactly when both equalities are well formed, their sides have the
   same normal forms, and the evidence proves the equality it offers. *)
Theorem chk_convert :
  (forall d ps R, sig d = Some (ps, R) -> ty_ok R = true) ->
  forall G H T a b c d e,
  chk sig nf cert lin_ok G H (PEq T c d) (econvert T a b c d e) =
  valid sig G (PEq T c d) && valid sig G (PEq T a b) &&
  term_eqb (nf c) (nf a) && term_eqb (nf d) (nf b) &&
  chk sig nf cert lin_ok G H (PEq T a b) e.
Proof.
  intros sig_ok G H T a b c d e. unfold econvert. cbn [chk valid pinst inst Nat.eqb].
  rewrite !shift_zero, !inst_shift, !prop_eqb_refl.
  pose proof (type_of_shift sig a [] [T] G) as Sa. pose proof (type_of_shift sig d [] [T] G) as Sd.
  cbn [app length] in Sa, Sd. rewrite Sa, Sd. cbn [type_of nth_error].
  destruct (teq (type_of sig G a) T) eqn:A.
  - rewrite (type_of_ok sig sig_ok a G T (teq_true _ _ A)). cbn [teq]. rewrite ty_eqb_refl.
    destruct (teq (type_of sig G c) T), (teq (type_of sig G b) T), (teq (type_of sig G d) T),
      (term_eqb (nf c) (nf a)), (term_eqb (nf d) (nf b)), (chk sig nf cert lin_ok G H (PEq T a b) e);
      reflexivity.
  - destruct (teq (type_of sig G c) T), (teq (type_of sig G b) T), (teq (type_of sig G d) T),
      (term_eqb (nf c) (nf a)), (term_eqb (nf d) (nf b)), (ty_ok T),
      (chk sig nf cert lin_ok G H (PEq T a b) e); reflexivity.
Qed.

(* Symmetry (shaped_evidence in status.cpp, where automation rewrites with an
   available equality in the opposite direction): evidence for a = b rewritten
   into evidence for b = a at reflexivity. It is accepted exactly when the
   evidence is. *)
Definition esym (T : ty) (a b : term) (e : evid cert) : evid cert :=
  EEqE cert T a b (PEq T (shift 1 0 b) (Var 0)) e (ERefl cert).

Theorem chk_symmetry :
  (forall d ps R, sig d = Some (ps, R) -> ty_ok R = true) ->
  forall G H T a b e,
  chk sig nf cert lin_ok G H (PEq T b a) (esym T a b e) =
  valid sig G (PEq T a b) && chk sig nf cert lin_ok G H (PEq T a b) e.
Proof.
  intros sig_ok G H T a b e. unfold esym. cbn [chk valid pinst inst Nat.eqb].
  rewrite !shift_zero, !inst_shift, prop_eqb_refl, term_eqb_refl.
  pose proof (type_of_shift sig b [] [T] G) as Sb. cbn [app length] in Sb. rewrite Sb. cbn [type_of nth_error].
  destruct (teq (type_of sig G b) T) eqn:B.
  - rewrite (type_of_ok sig sig_ok b G T (teq_true _ _ B)). cbn [teq]. rewrite ty_eqb_refl.
    destruct (teq (type_of sig G a) T), (chk sig nf cert lin_ok G H (PEq T a b) e); reflexivity.
  - destruct (teq (type_of sig G a) T), (ty_ok T), (chk sig nf cert lin_ok G H (PEq T a b) e); reflexivity.
Qed.

(* A total contract's theorem (Composition::accept in
   compiler/automation/src/composition.cpp): the postcondition at the call is
   the postcondition at the body's value, rewritten at reflexivity. It is
   accepted exactly when the call and the value have the same normal form, both
   are of the result type, the postcondition is well formed and its evidence
   proves it of the value. *)
Theorem chk_linkage : forall G H T named value Post e,
  chk sig nf cert lin_ok G H (pinst named 0 Post) (EEqE cert T named value Post (ERefl cert) e) =
  valid sig G (PEq T named value) && term_eqb (nf named) (nf value) &&
  valid sig (T :: G) Post && chk sig nf cert lin_ok G H (pinst value 0 Post) e.
Proof. intros. cbn [chk]. rewrite prop_eqb_refl, andb_true_r. reflexivity. Qed.

(* Definitional evidence (definitional_evidence in status.cpp): the goal's
   quantifiers, premises and conjunctions introduced, one side of each
   disjunction chosen, and reflexivity at every equality reached. *)
Fixpoint edef (right : bool) (P : prop) : evid cert :=
  match P with
  | PAll T Q => EAllI cert T (edef right Q)
  | PImp A B => EImpI cert A (edef right B)
  | PAnd A B => EAndI cert (edef right A) (edef right B)
  | POr A B => EOrI cert (edef right (if right then B else A)) right
  | _ => ERefl cert
  end.

(* What it decides: every equality it reaches has sides of one normal form,
   whatever the context. *)
Fixpoint definitional (right : bool) (P : prop) : bool :=
  match P with
  | PEq _ a b => term_eqb (nf a) (nf b)
  | PAll _ Q => definitional right Q
  | PImp _ B => definitional right B
  | PAnd A B => definitional right A && definitional right B
  | POr A B => definitional right (if right then B else A)
  | _ => false
  end.

Theorem chk_definitional : forall right P G H,
  chk sig nf cert lin_ok G H P (edef right P) = definitional right P.
Proof.
  intros right P. induction P; intros G H; cbn [edef definitional chk].
  - reflexivity.
  - rewrite ty_eqb_refl. apply IHP.
  - reflexivity.
  - rewrite prop_eqb_refl. apply IHP2.
  - rewrite IHP1, IHP2. reflexivity.
  - destruct right; [apply IHP2|apply IHP1].
  - reflexivity.
Qed.

(* Automation's case analysis on a boolean condition (cases_on in
   compiler/automation/src/arithmetic.cpp): conditional elimination between
   one and zero under a motive that ignores the value, each case an
   implication from the condition's truth or falsity. *)
Definition ecases_on (c : term) (Q : prop) (e1 e2 : evid cert) : evid cert :=
  ECond cert u1 c (Lit 1 false 1) (Lit 1 false 0) (pshift 1 0 Q)
    (EImpI cert (pred c true) e1) (EImpI cert (pred c false) e2).

Lemma teq_select10 : forall G c,
  teq (type_of sig G (Prim OSelect 1 false [c; Lit 1 false 1; Lit 1 false 0])) (TInt 1 false) =
  teq (type_of sig G c) (TInt 1 false).
Proof.
  intros G c. cbn [type_of]. change u1 with (TInt 1 false). cbn.
  destruct (teq (type_of sig G c) (TInt 1 false)); reflexivity.
Qed.

Theorem chk_cases_on : forall G H c Q e1 e2,
  chk sig nf cert lin_ok G H Q (ecases_on c Q e1 e2) =
  teq (type_of sig G c) u1 && valid sig G Q &&
  chk sig nf cert lin_ok G ((pred c true, length G) :: H) Q e1 &&
  chk sig nf cert lin_ok G ((pred c false, length G) :: H) Q e2.
Proof.
  intros. unfold ecases_on, u1. cbn [chk]. rewrite teq_select10, !pinst_pshift, !prop_eqb_refl.
  pose proof (valid_pshift sig Q [] [TInt 1 false] G) as V. cbn [app length] in V. rewrite V.
  destruct (teq (type_of sig G c) (TInt 1 false)), (valid sig G Q),
    (chk sig nf cert lin_ok G ((pred c true, length G) :: H) Q e1),
    (chk sig nf cert lin_ok G ((pred c false, length G) :: H) Q e2); reflexivity.
Qed.

(* Automation's split on a selection a premise states something about
   (by_premise_selection in compiler/automation/src/arithmetic.cpp): the
   premise is the context S at the selection. Conditional elimination under
   the motive S -> Q, Q shifted past the hole, gives premise -> Q, each case
   supposing the condition's truth or falsity and then S at that case's value;
   implication elimination at the premise's own evidence closes Q. *)
Definition epremise_split (w : nat) (s : bool) (c t f : term) (S Q : prop) (e1 e2 h : evid cert) : evid cert :=
  EImpE cert (PImp (pinst (Prim OSelect w s [c; t; f]) 0 S) Q)
    (ECond cert (TInt w s) c t f (PImp S (pshift 1 0 Q))
       (EImpI cert (pred c true) (EImpI cert (pinst t 0 S) e1))
       (EImpI cert (pred c false) (EImpI cert (pinst f 0 S) e2)))
    h.

Theorem chk_premise_split : forall G H w s c t f S Q e1 e2 h,
  chk sig nf cert lin_ok G H Q (epremise_split w s c t f S Q e1 e2 h) =
  valid sig G (pinst (Prim OSelect w s [c; t; f]) 0 S) && valid sig G Q &&
  teq (type_of sig G (Prim OSelect w s [c; t; f])) (TInt w s) && valid sig (TInt w s :: G) S &&
  chk sig nf cert lin_ok G ((pinst t 0 S, length G) :: (pred c true, length G) :: H) Q e1 &&
  chk sig nf cert lin_ok G ((pinst f 0 S, length G) :: (pred c false, length G) :: H) Q e2 &&
  chk sig nf cert lin_ok G H (pinst (Prim OSelect w s [c; t; f]) 0 S) h.
Proof.
  intros. unfold epremise_split. cbn [chk valid pinst]. rewrite !pinst_pshift, !prop_eqb_refl.
  pose proof (valid_pshift sig Q [] [TInt w s] G) as V. cbn [app length] in V. rewrite V.
  destruct (valid sig G (pinst (Prim OSelect w s [c; t; f]) 0 S)), (valid sig G Q),
    (teq (type_of sig G (Prim OSelect w s [c; t; f])) (TInt w s)), (valid sig (TInt w s :: G) S),
    (chk sig nf cert lin_ok G ((pinst t 0 S, length G) :: (pred c true, length G) :: H) Q e1),
    (chk sig nf cert lin_ok G ((pinst f 0 S, length G) :: (pred c false, length G) :: H) Q e2),
    (chk sig nf cert lin_ok G H (pinst (Prim OSelect w s [c; t; f]) 0 S) h); reflexivity.
Qed.

(* Automation's rewrite with an available equality (shaped_evidence in
   compiler/obligations/src/status.cpp): the goal's context at the side
   rewritten, which rewrite_context_inst shows the goal is the instance of, so
   nothing about the goal is left to check: the rewrite is accepted exactly
   when the equality's evidence, the context and the rest at the other side
   are. *)
Theorem chk_rewrite_context : forall G H T a b P e rest,
  chk sig nf cert lin_ok G H P (EEqE cert T a b (rewrite_context P a) e rest) =
  valid sig G (PEq T a b) && chk sig nf cert lin_ok G H (PEq T a b) e &&
  valid sig (T :: G) (rewrite_context P a) &&
  chk sig nf cert lin_ok G H (pinst b 0 (rewrite_context P a)) rest.
Proof. intros. cbn [chk]. rewrite rewrite_context_inst, prop_eqb_refl, andb_true_r. reflexivity. Qed.

(* The same with the equality's right side found in the goal: rewritten
   through the context at that side, from the equality turned around. *)
Theorem chk_rewrite_context_back :
  (forall d ps R, sig d = Some (ps, R) -> ty_ok R = true) ->
  forall G H T a b P e rest,
  chk sig nf cert lin_ok G H P (EEqE cert T b a (rewrite_context P b) (esym T a b e) rest) =
  valid sig G (PEq T b a) && (valid sig G (PEq T a b) && chk sig nf cert lin_ok G H (PEq T a b) e) &&
  valid sig (T :: G) (rewrite_context P b) &&
  chk sig nf cert lin_ok G H (pinst a 0 (rewrite_context P b)) rest.
Proof.
  intros sig_ok. intros. rewrite chk_rewrite_context, (chk_symmetry sig_ok). reflexivity.
Qed.

(* A proof resting on trusted laws (lower_proofs in generate.cpp; relative_to
   in status.cpp): its evidence closed over the laws' statements,
   outermost first, so the kernel checks its claim relative to exactly those. *)
Fixpoint eimps (As : list prop) (e : evid cert) : evid cert :=
  match As with
  | [] => e
  | A :: As' => EImpI cert A (eimps As' e)
  end.

(* The hypotheses the closure supposes, the last law the newest. *)
Fixpoint suppose (As : list prop) (n : nat) (H : list (prop * nat)) : list (prop * nat) :=
  match As with
  | [] => H
  | A :: As' => suppose As' n ((A, n) :: H)
  end.

Theorem chk_relative : forall As G H B e,
  chk sig nf cert lin_ok G H (pimps As B) (eimps As e) =
  chk sig nf cert lin_ok G (suppose As (length G) H) B e.
Proof.
  induction As as [|A As IH]; intros G H B e; [reflexivity|].
  cbn [pimps eimps suppose chk]. rewrite prop_eqb_refl. cbn [andb]. apply IH.
Qed.

(* A trusted-relative proof used by another (named_evidence in
   generate_proofs.cpp): each law it supposes discharged, outermost first, by
   the using body's own supposition of that law, a hypothesis. *)
Definition edischarge (ps : list (prop * nat)) (B : prop) (e : evid cert) : evid cert :=
  eapply (map (fun p => (fst p, EHyp cert (snd p))) ps) B e.

Lemma map_fst_hyps : forall ps : list (prop * nat),
  map fst (map (fun p => (fst p, EHyp cert (snd p))) ps) = map fst ps.
Proof. induction ps as [|p ps IH]; cbn; [reflexivity|]. rewrite IH. reflexivity. Qed.

Lemma forallb_hyps : forall G H (ps : list (prop * nat)),
  forallb (fun p => chk sig nf cert lin_ok G H (fst p) (snd p)) (map (fun p => (fst p, EHyp cert (snd p))) ps) =
  forallb (fun p => chk sig nf cert lin_ok G H (fst p) (EHyp cert (snd p))) ps.
Proof. intros G H. induction ps as [|p ps IH]; cbn [map forallb fst snd]; [reflexivity|]. rewrite IH. reflexivity. Qed.

Theorem chk_discharge : forall ps A i G H B e,
  chk sig nf cert lin_ok G H B (edischarge ((A, i) :: ps) B e) =
  valid sig G (pimps (A :: map fst ps) B) &&
  chk sig nf cert lin_ok G H (pimps (A :: map fst ps) B) e &&
  forallb (fun p => chk sig nf cert lin_ok G H (fst p) (EHyp cert (snd p))) ((A, i) :: ps).
Proof.
  intros. unfold edischarge. cbn [map fst snd]. rewrite chk_apply. cbn [map fst snd forallb].
  rewrite map_fst_hyps, forallb_hyps. reflexivity.
Qed.

(* What an omitted case's refutation stands beneath (discharge_path_claims in
   generate_cases.cpp): the path's binders and premises, outermost first. *)
Inductive intro : Type :=
| IBinder : ty -> intro
| IPremise : prop -> intro.

Fixpoint pintros (Is : list intro) (Q : prop) : prop :=
  match Is with
  | [] => Q
  | IBinder T :: Is' => PAll T (pintros Is' Q)
  | IPremise A :: Is' => PImp A (pintros Is' Q)
  end.

Fixpoint eintros (Is : list intro) (e : evid cert) : evid cert :=
  match Is with
  | [] => e
  | IBinder T :: Is' => EAllI cert T (eintros Is' e)
  | IPremise A :: Is' => EImpI cert A (eintros Is' e)
  end.

(* The binder types and hypotheses standing beneath the introductions. *)
Fixpoint beneath (Is : list intro) (G : list ty) (H : list (prop * nat)) : list ty * list (prop * nat) :=
  match Is with
  | [] => (G, H)
  | IBinder T :: Is' => beneath Is' (T :: G) H
  | IPremise A :: Is' => beneath Is' G ((A, length G) :: H)
  end.

Lemma chk_intros : forall Is G H Q e,
  chk sig nf cert lin_ok G H (pintros Is Q) (eintros Is e) =
  chk sig nf cert lin_ok (fst (beneath Is G H)) (snd (beneath Is G H)) Q e.
Proof.
  induction Is as [|[T|A] Is IH]; intros G H Q e; cbn [pintros eintros beneath chk].
  - reflexivity.
  - rewrite ty_eqb_refl. cbn [andb]. apply IH.
  - rewrite prop_eqb_refl. cbn [andb]. apply IH.
Qed.

(* An omitted case: the refutation closed over the path's introductions, then
   over the trusted laws the program rests on. It is accepted exactly when the
   refutation is, beneath both, whatever the goal. *)
Theorem chk_omitted_case : forall As Is G H Q fs k,
  chk sig nf cert lin_ok G H (pimps As (pintros Is Q)) (eimps As (eintros Is (econtra fs k))) =
  chk sig nf cert lin_ok (fst (beneath Is G (suppose As (length G) H)))
    (snd (beneath Is G (suppose As (length G) H))) PFalse (ELin cert fs k).
Proof. intros. rewrite chk_relative, chk_intros. reflexivity. Qed.

Corollary omitted_case_goal_free : forall As Is G H Q Q' fs k,
  chk sig nf cert lin_ok G H (pimps As (pintros Is Q)) (eimps As (eintros Is (econtra fs k))) =
  chk sig nf cert lin_ok G H (pimps As (pintros Is Q')) (eimps As (eintros Is (econtra fs k))).
Proof. intros. rewrite !chk_omitted_case. reflexivity. Qed.

End Compositions.

(* The rule is sound in any context: P established and the rest established
   under P, the goal holds wherever the context's hypotheses do. *)
Section Soundness.

Variable sig : nat -> option (list ty * ty).
Hypothesis sig_ok : forall d ps R, sig d = Some (ps, R) -> ty_ok R = true.
Variable nf : term -> term.
Variable cert : Type.
Variable lin_ok : list ty -> list prop -> prop -> cert -> bool.
Variable Abs : Type.
Variable I : interp Abs.

Hypothesis proj_ok : forall id obs i v T,
  ty_ok (TValue id obs) = true -> dom Abs I (TValue id obs) v ->
  nth_error obs i = Some T -> dom Abs I T (i_proj Abs I (TValue id obs) i v).
Hypothesis elem_ok : forall U k v X x,
  ty_ok (TIndexed U k) = true -> dom Abs I (TIndexed U k) v ->
  is_int X = true -> dom Abs I X x -> dom Abs I U (i_elem Abs I (TIndexed U k) v x).
Hypothesis call_ok : forall d ps R args,
  sig d = Some (ps, R) -> Forall2 (dom Abs I) ps args -> dom Abs I R (i_call Abs I d args).
Hypothesis nf_sound : forall G rho t T,
  env_ok Abs I G rho -> type_of sig G t = Some T -> eval Abs I rho (nf t) = eval Abs I rho t.
Hypothesis lin_sound : forall G Fs P k rho,
  lin_ok G Fs P k = true ->
  Forall (fun F => valid sig G F = true) Fs -> valid sig G P = true ->
  env_ok Abs I G rho -> Forall (holds Abs I rho) Fs -> holds Abs I rho P.

Theorem let_sound : forall G H P Q rest ev,
  valid sig G P = true -> valid sig G Q = true ->
  chk sig nf cert lin_ok G H P ev = true ->
  chk sig nf cert lin_ok G ((P, length G) :: H) Q rest = true ->
  forall rho, env_ok Abs I G rho -> hyps_ok Abs I G rho H -> holds Abs I rho Q.
Proof.
  intros G H P Q rest ev VP VQ EP ER rho Henv Hh.
  apply (chk_sound sig sig_ok nf cert lin_ok Abs I proj_ok elem_ok call_ok nf_sound lin_sound
           (elet cert P Q rest ev) G H Q); [|exact VQ|exact Henv|exact Hh].
  rewrite chk_let, VP, VQ, EP, ER. reflexivity.
Qed.

(* A case split proves the goal from its two cases: the discriminator is a
   boolean, so one of them is the case at hand. *)
Theorem split_sound : forall G H c Q e1 e2,
  teq (type_of sig G c) u1 = true -> valid sig G Q = true ->
  chk sig nf cert lin_ok G ((pred c true, length G) :: H) Q e1 = true ->
  chk sig nf cert lin_ok G ((pred c false, length G) :: H) Q e2 = true ->
  forall rho, env_ok Abs I G rho -> hyps_ok Abs I G rho H -> holds Abs I rho Q.
Proof.
  intros G H c Q e1 e2 Tc VQ E1 E2 rho Henv Hh.
  apply (chk_sound sig sig_ok nf cert lin_ok Abs I proj_ok elem_ok call_ok nf_sound lin_sound
           (esplit cert c Q e1 e2) G H Q); [|exact VQ|exact Henv|exact Hh].
  rewrite chk_split, Tc, VQ, E1, E2. reflexivity.
Qed.

(* What a contradiction is accepted for is that the context cannot occur:
   wherever its hypotheses hold, False does. *)
Theorem contradiction_sound : forall G H Q fs k,
  chk sig nf cert lin_ok G H Q (econtra cert fs k) = true ->
  forall rho, env_ok Abs I G rho -> hyps_ok Abs I G rho H -> False.
Proof.
  intros G H Q fs k E rho Henv Hh.
  rewrite (contradiction_goal_free sig nf cert lin_ok G H Q PFalse) in E.
  exact (chk_sound sig sig_ok nf cert lin_ok Abs I proj_ok elem_ok call_ok nf_sound lin_sound
           (econtra cert fs k) G H PFalse E eq_refl rho Henv Hh).
Qed.

(* Induction with written arms proves the goal at every value of the type. *)
Theorem induction_sound : forall G H w Q zero arm,
  valid sig G (PAll (TInt w false) Q) = true ->
  chk sig nf cert lin_ok G H (ind_base w Q) zero = true ->
  chk sig nf cert lin_ok (TInt w false :: G)
    ((Q, S (length G)) :: (range_premise w, S (length G)) :: H) (successor_goal w Q) arm = true ->
  forall rho, env_ok Abs I G rho -> hyps_ok Abs I G rho H -> holds Abs I rho (PAll (TInt w false) Q).
Proof.
  intros G H w Q zero arm V E0 E1 rho Henv Hh.
  apply (chk_sound sig sig_ok nf cert lin_ok Abs I proj_ok elem_ok call_ok nf_sound lin_sound
           (einduction cert w Q zero arm) G H); [|exact V|exact Henv|exact Hh].
  rewrite chk_induction, E0, E1. reflexivity.
Qed.

(* A conversion establishes the goal it is offered for. *)
Theorem convert_sound : forall G H T a b c d e,
  valid sig G (PEq T c d) = true -> valid sig G (PEq T a b) = true ->
  term_eqb (nf c) (nf a) = true -> term_eqb (nf d) (nf b) = true ->
  chk sig nf cert lin_ok G H (PEq T a b) e = true ->
  forall rho, env_ok Abs I G rho -> hyps_ok Abs I G rho H -> holds Abs I rho (PEq T c d).
Proof.
  intros G H T a b c d e Vcd Vab Eca Edb E rho Henv Hh.
  apply (chk_sound sig sig_ok nf cert lin_ok Abs I proj_ok elem_ok call_ok nf_sound lin_sound
           (econvert cert T a b c d e) G H (PEq T c d)); [|exact Vcd|exact Henv|exact Hh].
  rewrite (chk_convert sig nf cert lin_ok sig_ok), Vcd, Vab, Eca, Edb, E. reflexivity.
Qed.

End Soundness.

(* For the kernel's checker, with its normalizer and arithmetic (Linear.v):
   the `let` is accepted exactly when its parts are, and what it is accepted
   for holds in every model of the context. *)
Theorem kernel_let : forall (C : context) P Q rest ev,
  kernel_check C Q (elet certificate P Q rest ev) =
  kernel_check C P ev && kernel_check C (PImp P Q) (EImpI certificate P rest).
Proof. intros. unfold kernel_check. apply check_let. Qed.

Theorem kernel_let_sound : forall (C : context) (M : model C) P Q rest ev,
  kernel_check C P ev = true -> kernel_check C (PImp P Q) (EImpI certificate P rest) = true ->
  kernel_check C Q (elet certificate P Q rest ev) = true /\
  holds (m_carrier C M) (m_interp C M) [] Q.
Proof.
  intros C M P Q rest ev EP ER.
  assert (E : kernel_check C Q (elet certificate P Q rest ev) = true) by (rewrite kernel_let, EP, ER; reflexivity).
  split; [exact E|]. exact (kernel_sound C M Q _ E).
Qed.

(* Termination measures (contracts_termination.cpp). Each loop iteration and
   each recursive call owes that the measure's next value is below its current
   one in the lexicographic order of its unsigned components
   (lexicographically_below, SPEC.md TERMINATION-005). The kernel checks each
   descent on its own; no evidence composes them. What makes them enough is
   that the order they state is well founded on the values of unsigned types,
   so no sequence of states descends forever. *)

Definition below_at (w : nat) (n h : term) : prop := pred (Prim OLt w false [n; h]) true.

(* The first component falls, or it stays and the rest fall. *)
Fixpoint plex (ws : list nat) (ns hs : list term) : prop :=
  match ws, ns, hs with
  | [w], [n], [h] => below_at w n h
  | w :: ws', n :: ns', h :: hs' =>
      POr (below_at w n h) (PAnd (pred (Prim OEq w false [n; h]) true) (plex ws' ns' hs'))
  | _, _, _ => PFalse
  end.

Section Measures.

Variable Abs : Type.
Variable I : interp Abs.

Fixpoint lexv (xs ys : list (val Abs)) : Prop :=
  match xs, ys with
  | [x], [y] => zv Abs x < zv Abs y
  | x :: xs', y :: ys' => zv Abs x < zv Abs y \/ (x = y /\ lexv xs' ys')
  | _, _ => False
  end.

Lemma b2v_lt : forall a b, b2v Abs (a <? b) = VZ 1 <-> a < b.
Proof.
  intros a b. unfold b2v. destruct (a <? b) eqn:E.
  - apply Z.ltb_lt in E. split; [intros _; exact E|reflexivity].
  - apply Z.ltb_ge in E. split; [intros F; inversion F|lia].
Qed.

(* The descent obligation means the lexicographic order of the measure's
   values. *)
Theorem holds_plex : forall ws ns hs rho,
  length ns = length ws -> length hs = length ws ->
  (holds Abs I rho (plex ws ns hs) <-> lexv (map (eval Abs I rho) ns) (map (eval Abs I rho) hs)).
Proof.
  induction ws as [|w ws IH]; intros ns hs rho Ln Lh.
  - destruct ns, hs; try discriminate. cbn. tauto.
  - destruct ns as [|n ns]; [discriminate|]. destruct hs as [|h hs]; [discriminate|].
    cbn in Ln, Lh. injection Ln as Ln. injection Lh as Lh.
    destruct ws as [|w2 ws].
    + destruct ns, hs; try discriminate. unfold plex, below_at, pred.
      cbn [strip_not holds eval map prim_eval lexv]. apply b2v_lt.
    + destruct ns as [|n2 ns]; [discriminate|]. destruct hs as [|h2 hs]; [discriminate|].
      change (plex (w :: w2 :: ws) (n :: n2 :: ns) (h :: h2 :: hs)) with
        (POr (below_at w n h) (PAnd (pred (Prim OEq w false [n; h]) true) (plex (w2 :: ws) (n2 :: ns) (h2 :: hs)))).
      change (map (eval Abs I rho) (n :: n2 :: ns)) with (eval Abs I rho n :: map (eval Abs I rho) (n2 :: ns)).
      change (map (eval Abs I rho) (h :: h2 :: hs)) with (eval Abs I rho h :: map (eval Abs I rho) (h2 :: hs)).
      cbn [holds]. rewrite (IH (n2 :: ns) (h2 :: hs) rho Ln Lh).
      unfold below_at, pred. cbn [strip_not holds eval map prim_eval lexv]. rewrite b2v_lt. tauto.
Qed.

Definition nonneg (v : val Abs) : Prop := exists z, v = VZ z /\ 0 <= z.

(* A value of a supported unsigned type is nonnegative. *)
Lemma unsigned_nonneg : forall w v, (1 <= w)%nat -> dom Abs I (TInt w false) v -> nonneg v.
Proof.
  intros w v Hw [z [-> Hz]]. exists z. split; [reflexivity|].
  destruct w as [|w]; [lia|]. destruct Hz as [Hz _]. exact Hz.
Qed.

(* One step of descent: the next values are of the same number, nonnegative,
   and lexicographically below. *)
Definition descends (xs ys : list (val Abs)) : Prop :=
  length xs = length ys /\ Forall nonneg xs /\ lexv xs ys.

Lemma descends_acc : forall k xs, length xs = k -> Forall nonneg xs -> Acc descends xs.
Proof.
  induction k as [|k IHk]; intros xs Lx Nx.
  - destruct xs; [|discriminate]. constructor. intros ys [L [_ D]].
    destruct ys; [cbn in D; contradiction|discriminate].
  - destruct xs as [|x xs]; [discriminate|]. cbn in Lx. injection Lx as Lx.
    apply Forall_cons_iff in Nx as [[z [-> Hz]] Nxs].
    revert Hz xs Lx Nxs. pattern z. apply (well_founded_ind (Zwf_well_founded 0)).
    clear z. intros z IHz Hz xs Lx Nxs.
    pose proof (IHk xs Lx Nxs) as Axs. revert Lx Nxs.
    induction Axs as [xs _ IHxs]; intros Lx Nxs.
    constructor. intros ys [L [Nys D]].
    destruct ys as [|y ys]; [discriminate|]. cbn in L. injection L as L.
    apply Forall_cons_iff in Nys as [[zy [-> Hzy]] Nys'].
    destruct xs as [|x2 xs2].
    + destruct ys; [|discriminate]. cbn in D.
      apply (IHz zy); [unfold Zwf; lia|exact Hzy|exact Lx|constructor].
    + destruct ys as [|y2 ys2]; [discriminate|]. cbn [lexv] in D.
      destruct D as [Dlt|[Deq Drest]].
      * cbn [zv] in Dlt. apply (IHz zy); [unfold Zwf; lia|exact Hzy| |exact Nys'].
        rewrite L. exact Lx.
      * injection Deq as ->. apply IHxs; [|rewrite L; exact Lx|exact Nys'].
        split; [exact L|split; [exact Nys'|exact Drest]].
Qed.

Theorem descent_wf : well_founded descends.
Proof.
  intros ys. constructor. intros xs [_ [N _]]. exact (descends_acc (length xs) xs eq_refl N).
Qed.

(* So no sequence of measure values descends forever: a loop or a recursion
   whose every step discharges its descent obligation stops. *)
Corollary no_infinite_descent : forall f : nat -> list (val Abs),
  ~ (forall n, descends (f (S n)) (f n)).
Proof.
  intros f Hf.
  assert (A : forall a, Acc descends a -> forall n, f n = a -> False).
  { intros a Aa. induction Aa as [a _ IH]. intros n E.
    apply (IH (f (S n)) ltac:(rewrite <- E; apply Hf) (S n) eq_refl). }
  exact (A (f 0%nat) (descent_wf (f 0%nat)) 0%nat eq_refl).
Qed.

(* A descent obligation the kernel proved, read in a state where each
   component of the next measure is a value of its unsigned type, is a step of
   descends: measure_domain refuses any other type. *)
Lemma unsigned_components : forall ws vs,
  Forall (fun w => 1 <= w)%nat ws -> Forall2 (fun w v => dom Abs I (TInt w false) v) ws vs ->
  Forall nonneg vs.
Proof.
  intros ws vs Hw D. revert Hw. induction D as [|w v ws' vs' Dv _ IH]; intros Hw; [constructor|].
  apply Forall_cons_iff in Hw as [Hw Hws]. constructor; [exact (unsigned_nonneg w v Hw Dv)|exact (IH Hws)].
Qed.

Theorem descent_of_obligation : forall ws ns hs rho,
  length ns = length ws -> length hs = length ws ->
  Forall (fun w => 1 <= w)%nat ws ->
  Forall2 (fun w v => dom Abs I (TInt w false) v) ws (map (eval Abs I rho) ns) ->
  holds Abs I rho (plex ws ns hs) ->
  descends (map (eval Abs I rho) ns) (map (eval Abs I rho) hs).
Proof.
  intros ws ns hs rho Ln Lh Hw D P. split; [rewrite !length_map, Ln, Lh; reflexivity|].
  split; [exact (unsigned_components ws _ Hw D)|]. exact (proj1 (holds_plex ws ns hs rho Ln Lh) P).
Qed.

(* A recursion group (Composition::accept in composition.cpp establishes it
   once every member's conditions and descents are proven). A state is a
   member at its arguments; calls relates it to each invocation within the
   group its body makes; measure is the member's measure there. Where every
   such call descends, a contract C that holds of a state whenever it holds
   of every call the state makes holds of every state: well-founded induction
   in the order descent_wf proves well founded. *)
Section RecursionGroups.

Variable State : Type.
Variable calls : State -> State -> Prop.
Variable measure : State -> list (val Abs).
Hypothesis descent : forall x y, calls x y -> descends (measure y) (measure x).

Lemma calls_acc : forall ms x, Acc descends ms -> measure x = ms -> Acc (fun y x => calls x y) x.
Proof.
  intros ms x A. revert x. induction A as [ms _ IH]. intros x E. constructor. intros y Cxy.
  apply (IH (measure y)); [rewrite <- E; apply descent; exact Cxy|reflexivity].
Qed.

Theorem calls_wf : well_founded (fun y x => calls x y).
Proof. intros x. exact (calls_acc (measure x) x (descent_wf (measure x)) eq_refl). Qed.

Theorem group_induction : forall C : State -> Prop,
  (forall x, (forall y, calls x y -> C y) -> C x) -> forall x, C x.
Proof. intros C step. exact (well_founded_ind calls_wf C step). Qed.

(* And no chain of calls within the group goes on forever. *)
Corollary group_terminates : forall f : nat -> State, ~ (forall n, calls (f n) (f (S n))).
Proof.
  intros f Hf. apply (no_infinite_descent (fun n => measure (f n))). intros n. apply descent, Hf.
Qed.

End RecursionGroups.

End Measures.
