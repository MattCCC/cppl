(* C++L 1.2.0: refinement obligations as an evidence-bearing subtype.

   A refinement changes the static meaning of a value, not its ABI.  A value
   can enter a refinement only after proof of the predicate, and erasure
   projects the original value.  These rules supply the mathematical contract
   of membership checking; the compiler's concrete predicate translation
   and source-to-core refinement are independent proof obligations. *)
From Stdlib Require Import List ZArith Lia.
Import ListNotations.
Open Scope Z_scope.

Section Refinement.
Context {A : Type}.
Variable predicate : A -> Prop.

Definition refined : Type := { x : A | predicate x }.
Definition erase_refinement (r : refined) : A := proj1_sig r.

Definition introduce_refinement (x : A) (proof : predicate x) : refined :=
  exist predicate x proof.

Theorem refinement_introduction_sound : forall x proof,
  predicate (erase_refinement (introduce_refinement x proof)).
Proof. intros. exact proof. Qed.

Theorem refinement_erasure_identity : forall x proof,
  erase_refinement (introduce_refinement x proof) = x.
Proof. reflexivity. Qed.

Theorem refinement_elimination_sound : forall r : refined,
  predicate (erase_refinement r).
Proof. intros [value evidence]. exact evidence. Qed.

End Refinement.

Section ChainedRefinement.
Context {A : Type}.
Variables P Q : A -> Prop.

Definition conjunction_refinement (x : A) (p : P x) (q : Q x) :
    { y : A | P y /\ Q y } := exist _ x (conj p q).

Theorem conjunction_refinement_erasure : forall x p q,
  proj1_sig (conjunction_refinement x p q) = x.
Proof. reflexivity. Qed.

Definition refine_twice (x : {a : A | P a}) (q : Q (proj1_sig x)) :
    {a : A | P a /\ Q a}.
Proof.
  destruct x as [value evidence].
  exact (exist _ value (conj evidence q)).
Defined.

Theorem refine_twice_preserves_value : forall x q,
  proj1_sig (refine_twice x q) = proj1_sig x.
Proof. intros [x p] q. reflexivity. Qed.

End ChainedRefinement.

(* Checked arithmetic is an instance of a refinement: the predicate is the
   target type's representability.  The runtime conversion is the identity
   only after that condition was established, so it cannot silently assume
   truncation of a signed conversion. *)
Definition bounded_signed (low high : Z) :=
  { value : Z | low <= value <= high }.

Definition introduce_bounded (low high value : Z)
    (bounds : low <= value <= high) : bounded_signed low high :=
  exist _ value bounds.

Theorem bounded_signed_erasure : forall low high value proof,
  proj1_sig (introduce_bounded low high value proof) = value.
Proof. reflexivity. Qed.

Definition strengthen_lower {low high : Z} (new_low : Z)
    (r : bounded_signed low high) (proof : new_low <= proj1_sig r) :
    bounded_signed new_low high.
Proof.
  destruct r as [value bounds].
  exact (exist _ value (conj proof (proj2 bounds))).
Defined.

Theorem strengthen_lower_erases : forall low high new_low r proof,
  proj1_sig (@strengthen_lower low high new_low r proof) = proj1_sig r.
Proof. intros. destruct r. reflexivity. Qed.

(* A refinement's postcondition may be transported through an ordinary
   equality without adding a trusted axiom or a second runtime value. *)
Definition transport_predicate {A : Type} (P : A -> Prop)
    (x y : A) (eq : x = y) (proof : P x) : P y :=
  eq_rect x P proof y eq.

Theorem transport_predicate_refl : forall A (P : A -> Prop) x proof,
  transport_predicate P x x eq_refl proof = proof.
Proof. reflexivity. Qed.
