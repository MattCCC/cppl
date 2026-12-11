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

   That the generator builds these compositions, and no others, rests on
   reading it: the definitions below name the C++ function each one mirrors. *)

From Coq Require Import ZArith List Bool Lia.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear.

Lemma op_eqb_refl : forall o, op_eqb o o = true.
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
Qed.

Lemma prop_eqb_refl : forall P, prop_eqb P P = true.
Proof.
  induction P; simpl; rewrite ?ty_eqb_refl, ?term_eqb_refl, ?IHP, ?IHP1, ?IHP2; reflexivity.
Qed.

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
  intros. rewrite chk_quantify, chk_let, app_length, rev_length. reflexivity.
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
