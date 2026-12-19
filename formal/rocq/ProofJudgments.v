(* Checked inhabitants of the existing calculus. No new evidence constructor
   or conversion rule. G lists the value binders, H the local premises with
   their introduction depths. Only the empty contexts give a closed proof.
   SPEC: PROP-001 PROP-002 FORALL-001 EQ-001 EQ-007 REFL-001 DEP-003 DEP-007
   INDUCT-001 INDUCT-002 INDUCT-003 INDUCT-004 INDUCT-005. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Normalize Certificate Linear Derived.
Import ListNotations.

(* Binding a witness inserts a slot just outside that witness. Instantiating
   it with the surrounding parameter restores the old indices, even below
   additional quantifiers. *)
Lemma inst_rebind : forall t k, inst (Var 0) k (shift 1 (S k) t) = t.
Proof.
  induction t using term_ind'; intros k; cbn [shift inst]; try reflexivity.
  - destruct (Nat.ltb i (S k)) eqn:L; cbn [inst].
    + apply Nat.ltb_lt in L. destruct (Nat.eqb i k) eqn:E.
      * apply Nat.eqb_eq in E. subst. reflexivity.
      * destruct (Nat.ltb k i) eqn:K; [apply Nat.ltb_lt in K; lia | reflexivity].
    + apply Nat.ltb_ge in L.
      destruct (Nat.eqb (i + 1) k) eqn:E; [apply Nat.eqb_eq in E; lia |].
      destruct (Nat.ltb k (i + 1)) eqn:K; [f_equal; lia | apply Nat.ltb_ge in K; lia].
  - f_equal. rewrite map_map. induction H as [|x xs X _ IH]; cbn [map]; [reflexivity | now rewrite X, IH].
  - f_equal. rewrite map_map. induction H as [|x xs X _ IH]; cbn [map]; [reflexivity | now rewrite X, IH].
  - now rewrite IHt.
  - now rewrite IHt1, IHt2.
  - f_equal. rewrite map_map. induction H as [|x xs X _ IH]; cbn [map]; [reflexivity | now rewrite X, IH].
Qed.
Lemma pinst_rebind : forall B k, pinst (Var 0) k (pshift 1 (S k) B) = B.
Proof. induction B; intros k; cbn [pshift pinst]; f_equal; auto using inst_rebind. Qed.

Section Judgments.
Variable C : context.
Local Abbreviation signature := (c_sig C).
Local Abbreviation verify := (chk signature (nf signature (c_body C))
  certificate (lin_ok signature (c_body C))).

Record derivation (G : list ty) (H : list (prop * nat)) (P : prop) : Type := {
  term_of : evid certificate;
  formed : valid signature G P = true;
  accepted : verify G H P term_of = true
}.
Arguments term_of {G H P} _.
Arguments formed {G H P} _.
Arguments accepted {G H P} _.
Definition proof_of := derivation [] [].

(* The value returned by this decision procedure retains the exact evidence
   passed to the checker. A caller cannot change its goal or its context. *)
Definition package (P : prop) (e : evid certificate) (E : kernel_check C P e = true) : proof_of P :=
  {| term_of := e; formed := proj1 (proj1 (andb_true_iff _ _) E);
     accepted := proj2 (proj1 (andb_true_iff _ _) E) |}.
Definition check_evidence (P : prop) (e : evid certificate) : option (proof_of P) :=
  match Bool.bool_dec (kernel_check C P e) true with
  | left E => Some (package P e E)
  | right _ => None
  end.

Theorem check_evidence_exact : forall P e,
  option_map term_of (check_evidence P e) = if kernel_check C P e then Some e else None.
Proof.
  intros. unfold check_evidence. destruct (Bool.bool_dec (kernel_check C P e) true) as [E|E].
  - cbn [option_map package term_of]. now rewrite E.
  - destruct (kernel_check C P e); [contradiction | reflexivity].
Qed.

Lemma recheck : forall P (p : proof_of P), kernel_check C P (term_of p) = true.
Proof. intros. apply andb_true_iff. exact (conj (formed p) (accepted p)). Qed.

Theorem proof_meaning : forall (M : model C) P, proof_of P ->
  holds (m_carrier C M) (m_interp C M) [] P.
Proof. intros M P p. eapply kernel_sound. exact (recheck P p). Qed.

Theorem false_empty : model C -> proof_of PFalse -> False.
Proof. intros M. exact (proof_meaning M PFalse). Qed.

Section Open.
Context {G : list ty} {H : list (prop * nat)}.
Local Abbreviation D := (derivation G H).

(* A propositional identity between indices must not block computation of
   the evidence projection when its proof is opaque. *)
Definition restate {P Q} (p : D P) (same : P = Q) : D Q.
Proof.
  refine {| term_of := term_of p |}.
  - rewrite <- same. exact (formed p).
  - rewrite <- same. exact (accepted p).
Defined.

Definition hypothesis (P : prop) (V : valid signature G P = true) :
    derivation G ((P, length G) :: H) P.
Proof.
  refine {| term_of := EHyp certificate 0; formed := V |}.
  cbn [chk nth_error]. rewrite Nat.sub_diag, pshift_zero. apply prop_eqb_refl.
Defined.

Definition abstract_premise {P Q} (V : valid signature G P = true)
    (body : derivation G ((P, length G) :: H) Q) : D (PImp P Q).
Proof.
  refine {| term_of := EImpI certificate P (term_of body) |}.
  - exact (proj2 (andb_true_iff _ _) (conj V (formed body))).
  - cbn [chk]. rewrite prop_eqb_refl. exact (accepted body).
Defined.

Definition apply_premise {P Q} (f : D (PImp P Q)) (arg : D P) : D Q.
Proof.
  refine {| term_of := EImpE certificate (PImp P Q) (term_of f) (term_of arg) |}.
  - exact (proj2 (proj1 (andb_true_iff _ _) (formed f))).
  - cbn [chk]. rewrite (formed f), (accepted f), (accepted arg), prop_eqb_refl. reflexivity.
Defined.

Definition pair {P Q} (p : D P) (q : D Q) : D (PAnd P Q).
Proof.
  refine {| term_of := EAndI certificate (term_of p) (term_of q) |}.
  - cbn [valid]. now rewrite (formed p), (formed q).
  - cbn [chk]. now rewrite (accepted p), (accepted q).
Defined.

Definition project {P Q} (p : D (PAnd P Q)) (side : bool) : D (if side then Q else P).
Proof.
  refine {| term_of := EAndE certificate (PAnd P Q) (term_of p) side |}.
  - destruct (proj1 (andb_true_iff _ _) (formed p)). now destruct side.
  - cbn [chk]. now rewrite (formed p), (accepted p), prop_eqb_refl.
Defined.

Definition inject {P Q} (V : valid signature G (POr P Q) = true) (side : bool)
    (p : D (if side then Q else P)) : D (POr P Q).
Proof.
  refine {| term_of := EOrI certificate (term_of p) side; formed := V |}.
  exact (accepted p).
Defined.

Definition cases {P Q R} (p : D (POr P Q)) (l : D (PImp P R)) (r : D (PImp Q R)) : D R.
Proof.
  refine {| term_of := EOrE certificate (POr P Q) (term_of p) (term_of l) (term_of r) |}.
  - exact (proj2 (proj1 (andb_true_iff _ _) (formed l))).
  - cbn [chk]. now rewrite (formed p), (accepted p), (accepted l), (accepted r).
Defined.

Definition explode {P} (V : valid signature G P = true) (p : D PFalse) : D P.
Proof.
  refine {| term_of := EFalseE certificate (term_of p); formed := V |}.
  exact (accepted p).
Defined.

Definition abstract_index {T B} (V : ty_ok T = true)
    (body : derivation (T :: G) H B) : D (PAll T B).
Proof.
  refine {| term_of := EAllI certificate T (term_of body) |}.
  - cbn [valid]. rewrite V. exact (formed body).
  - cbn [chk]. rewrite ty_eqb_refl. exact (accepted body).
Defined.

Definition apply_index {T B} (f : D (PAll T B)) (a : term)
    (A : type_of signature G a = Some T) : D (pinst a 0 B).
Proof.
  refine {| term_of := EAllE certificate (PAll T B) (term_of f) a |}.
  - eapply (valid_pinst0 signature (c_sig_ok C)); [exact A | exact (proj2 (proj1 (andb_true_iff _ _) (formed f)))].
  - cbn [chk]. rewrite (formed f), (accepted f), A, prop_eqb_refl.
    cbn [teq]. now rewrite ty_eqb_refl.
Defined.

(* The carrier alone never satisfies the refinement. The argument must
   also inhabit the guard at this same index. *)
Definition apply_refined {T guard B} (f : D (PAll T (PImp guard B)))
    (a : term) (A : type_of signature G a = Some T)
    (membership : D (pinst a 0 guard)) : D (pinst a 0 B) :=
  apply_premise (P := pinst a 0 guard) (Q := pinst a 0 B) (apply_index f a A) membership.

Definition witness {T B} (V : valid signature (T :: G) B = true)
    (a : term) (A : type_of signature G a = Some T) (body : D (pinst a 0 B)) : D (PEx T B).
Proof.
  assert (W : valid signature G (PEx T B) = true).
  { cbn [valid]. rewrite V, (type_of_ok signature (c_sig_ok C) a G T A). reflexivity. }
  refine {| term_of := EExI certificate T a B (term_of body); formed := W |}.
  cbn [chk]. rewrite W, prop_eqb_refl, A, (accepted body). cbn [teq]. now rewrite ty_eqb_refl.
Defined.

Definition unpack {T B P} (V : valid signature G P = true) (p : D (PEx T B))
    (body : D (PAll T (PImp B (pshift 1 0 P)))) : D P.
Proof.
  refine {| term_of := EExE certificate (PEx T B) (term_of p) (term_of body); formed := V |}.
  cbn [chk]. now rewrite (formed p), (accepted p), (accepted body).
Defined.

Definition reflexive {T a} (A : type_of signature G a = Some T) : D (PEq T a a).
Proof.
  refine {| term_of := ERefl certificate |}.
  - cbn [valid]. rewrite A. cbn [teq]. now rewrite ty_eqb_refl.
  - apply term_eqb_refl.
Defined.

Definition transport {T a b} (eq : D (PEq T a b)) (B : prop)
    (V : valid signature (T :: G) B = true) (body : D (pinst b 0 B)) : D (pinst a 0 B).
Proof.
  refine {| term_of := EEqE certificate T a b B (term_of eq) (term_of body) |}.
  - eapply (valid_pinst0 signature (c_sig_ok C)); [|exact V]. apply teq_true.
    exact (proj1 (proj1 (andb_true_iff _ _) (formed eq))).
  - cbn [chk]. rewrite (formed eq), (accepted eq), V, (accepted body), prop_eqb_refl. reflexivity.
Defined.

Definition symmetry {T a b} (eq : D (PEq T a b)) : D (PEq T b a).
Proof.
  refine {| term_of := esym certificate T a b (term_of eq) |}.
  - cbn [valid]. rewrite andb_comm. exact (formed eq).
  - rewrite chk_symmetry by exact (c_sig_ok C). now rewrite (formed eq), (accepted eq).
Defined.

(* Congruence for an arbitrary well-typed one-hole term, including repeated
   occurrences and references to other binders in G. *)
Definition congruence {T a b U} (eq : D (PEq T a b)) (f : term)
    (F : type_of signature (T :: G) f = Some U) :
    D (PEq U (inst a 0 f) (inst b 0 f)).
Proof.
  assert (B : type_of signature G b = Some T).
  { apply teq_true. exact (proj2 (proj1 (andb_true_iff _ _) (formed eq))). }
  assert (R : type_of signature G (inst b 0 f) = Some U).
  { pose proof (type_of_inst signature (c_sig_ok C) f [] T G b B) as E.
    cbn [app length] in E. now rewrite E. }
  pose (motive := PEq U f (shift 1 0 (inst b 0 f))).
  assert (V : valid signature (T :: G) motive = true).
  { pose proof (type_of_shift signature (inst b 0 f) [] [T] G) as S.
    cbn [app length] in S. unfold motive. cbn [valid]. rewrite F, S, R.
    cbn [teq]. now rewrite ty_eqb_refl. }
  assert (body : D (pinst b 0 motive)).
  { refine (restate (reflexive R) _). unfold motive. cbn [pinst]. now rewrite inst_shift. }
  pose proof (transport eq motive V body) as result.
  refine (restate result _). unfold motive. cbn [pinst]. now rewrite inst_shift.
Defined.

Definition transitivity {T a b c} (ab : D (PEq T a b)) (bc : D (PEq T b c)) : D (PEq T a c).
Proof.
  pose (motive := PEq T (Var 0) (shift 1 0 c)).
  assert (V : valid signature (T :: G) motive = true).
  { unfold motive. cbn [valid type_of nth_error].
    pose proof (type_of_shift signature c [] [T] G) as S.
    cbn [app length] in S. rewrite S.
    destruct (proj1 (andb_true_iff _ _) (formed bc)) as [B E].
    rewrite (type_of_ok signature (c_sig_ok C) b G T (teq_true _ _ B)), E.
    cbn [teq]. now rewrite ty_eqb_refl. }
  assert (body : D (pinst b 0 motive)).
  { refine (restate bc _). unfold motive. cbn [pinst inst Nat.eqb]. now rewrite shift_zero, inst_shift. }
  pose proof (transport ab motive V body) as result.
  refine (restate result _). unfold motive. cbn [pinst inst Nat.eqb]. now rewrite shift_zero, inst_shift.
Defined.

Definition unsigned_induction {w Q} (V : valid signature G (PAll (TInt w false) Q) = true)
    (base : D (ind_base w Q)) (step : D (ind_step w Q)) : D (PAll (TInt w false) Q).
Proof.
  refine {| term_of := EInd certificate (TInt w false) (term_of base) (term_of step); formed := V |}.
  cbn [chk]. rewrite ty_eqb_refl. destruct w; now rewrite (accepted base), (accepted step).
Defined.

Definition natural_induction {Q B} (V : valid signature G (PAll (TInt 0 true) Q) = true)
    (guard : strip_nat_guard 0 Q = Some B)
    (base : D (nat_ind_base B)) (step : D (nat_ind_step B)) : D (PAll (TInt 0 true) Q).
Proof.
  refine {| term_of := EInd certificate (TInt 0 true) (term_of base) (term_of step); formed := V |}.
  cbn [chk]. rewrite ty_eqb_refl, guard, (accepted base), (accepted step). reflexivity.
Defined.
End Open.

(* A proof of membership at a parameter is usable at precisely that
   parameter under a fresh existential binder, for any predicate family. *)
Definition pack_member (T : ty) (B : prop) (V : valid signature [T] B = true)
    (W : ty_ok T = true) : proof_of (PAll T (PImp B (pshift 1 0 (PEx T B)))).
Proof.
  apply abstract_index; [exact W |]. apply abstract_premise; [exact V |].
  cbn [pshift]. refine (witness _ (Var 0) _ _).
  - pose proof (valid_pshift signature B [T] [T] []) as S.
    cbn [app length] in S. now rewrite S.
  - cbn [type_of nth_error]. now rewrite W.
  - (* Under the existential, the surrounding value moves to depth one.
       Substitution must bring every occurrence back to its original depth. *)
    refine (restate (hypothesis B V) _). now rewrite (pinst_rebind B 0).
Defined.
End Judgments.
