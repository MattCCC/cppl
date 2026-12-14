(* Regression tests for known gaps between the old model's term order and
   kernel/src/arithmetic.cpp::compare / types.cpp::describe. These are
   computable examples, NOT a proof of the C++ implementation. *)
From Stdlib Require Import ZArith List String.
From CppL Require Import Syntax Normalize.
Import ListNotations.
Open Scope Z_scope.

Example signed_before_unsigned :
  tcmp (Lit 8 true 0) (Lit 8 false 0) = Lt.
Proof. reflexivity. Qed.

Example integer_description_lexical :
  type_order_cmp (TInt 16 true) (TInt 8 true) = Lt.
Proof. vm_compute. reflexivity. Qed.

Example nested_type_description :
  type_order_key (TValue "a:b"%string [TIndexed (TFloat Binary64) 12; TInt 0 true]) =
  "value[3:a:b]{indexed[12]{float(binary64)};z;}"%string.
Proof. vm_compute. reflexivity. Qed.

Example projection_compares_domain_first :
  tcmp (Proj (TValue "a"%string [TInt 8 true; TInt 8 true]) 1 (Var 5))
       (Proj (TValue "b"%string [TInt 8 true; TInt 8 true]) 0 (Var 0)) = Lt.
Proof. vm_compute. reflexivity. Qed.

Example element_compares_extent_first :
  tcmp (Elem (TIndexed (TInt 8 true) 10) (Var 5) (Var 5))
       (Elem (TIndexed (TInt 8 true) 2) (Var 0) (Var 0)) = Lt.
Proof. vm_compute. reflexivity. Qed.

Definition cast_roundtrip (F : fmt) : term :=
  FPrim FTrunc (TInt 32 true) [FPrim FOfInt (TFloat F) [Var 0]].

Example float_annotations_distinguish_opaque_atoms :
  tcmp (cast_roundtrip Binary32) (cast_roundtrip Binary64) = Lt.
Proof. vm_compute. reflexivity. Qed.

Example float_annotations_reverse_order :
  tcmp (cast_roundtrip Binary64) (cast_roundtrip Binary32) = Gt.
Proof. vm_compute. reflexivity. Qed.

Definition empty_signature : nat -> option (list ty * ty) := fun _ => None.
Definition empty_body : nat -> option term := fun _ => None.

(* Both opaque atoms have type i32 under a single i32 binder. Normalizing
   the two commuted sums must keep both atoms and produce the same order. *)
Example normalized_opaque_cast_commutation :
  nf empty_signature empty_body
    (Prim AddWrap 32 true [cast_roundtrip Binary32; cast_roundtrip Binary64]) =
  nf empty_signature empty_body
    (Prim AddWrap 32 true [cast_roundtrip Binary64; cast_roundtrip Binary32]).
Proof. vm_compute. reflexivity. Qed.
