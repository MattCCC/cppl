(* The measure the kernel's recursions over trees descend on: the number of
   nodes, smaller in every part of a tree. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeTypeAdmission NativeExecution NativeKernelObjects NativeCxxMachine NativeCxxSemantics NativeCxxDepth NativeCxxProgramDepth NativeKernelProgram NativeKernelDepth NativeKernelLogic.
Import ListNotations.

Definition total {A} (size : A -> nat) (l : list A) : nat := fold_right (fun a n => size a + n) 0 l.
Lemma total_part : forall A (size : A -> nat) l i a, nth_error l i = Some a -> size a <= total size l.
Proof.
  intros A size l. induction l as [|b l IH]; intros [|i] a H; cbn [nth_error total fold_right] in *; try discriminate.
  - injection H as ->. lia.
  - pose proof (IH i a H). unfold total in *. lia.
Qed.

Fixpoint type_size (T : ty) : nat := match T with
  | TInt _ _ | TFloat _ => 1
  | TValue _ ts => S (fold_right (fun a n => type_size a + n) 0 ts)
  | TIndexed U _ => S (type_size U) end.
Fixpoint term_size (t : term) : nat := match t with
  | Var _ | Lit _ _ _ | FLit _ _ => 1
  | Call _ ts | Prim _ _ _ ts | FPrim _ _ ts => S (fold_right (fun a n => term_size a + n) 0 ts)
  | Proj _ _ u => S (term_size u)
  | Elem _ u x => S (term_size u + term_size x) end.
Fixpoint prop_size (P : prop) : nat := match P with
  | PEq _ _ _ | PFalse => 1
  | PAll _ P | PEx _ P => S (prop_size P)
  | PImp P Q | PAnd P Q | POr P Q => S (prop_size P + prop_size Q) end.


(* The same of the trees any object of the classes holds. *)
Fixpoint raw_type_size (T : raw_type) : nat := match T with
  | RawInt _ _ | RawFloat _ | RawInvalid => 1
  | RawValue _ ts | RawIndexed _ ts => S (fold_right (fun a n => raw_type_size a + n) 0 ts) end.
Fixpoint native_term_size (t : native_term) : nat := match t with
  | NVar _ | NLit _ _ _ | NFLit _ _ => 1
  | NCall _ ts | NPrim _ _ _ ts | NProj _ _ ts | NElem _ ts | NFPrim _ _ ts => S (fold_right (fun a n => native_term_size a + n) 0 ts) end.
Fixpoint native_prop_size (P : native_prop) : nat := match P with
  | NEq _ _ _ | NFalse => 1
  | NAll _ P | NEx _ P => S (native_prop_size P)
  | NImp P Q | NAnd P Q | NOr P Q => S (native_prop_size P + native_prop_size Q) end.

Ltac size_tac :=
  unfold total in *;
  cbn [type_size term_size prop_size raw_type_size native_term_size native_prop_size fold_right] in *;
  repeat match goal with
  | H : nth_error ?l _ = Some ?a |- context [?size ?a] =>
      let L := fresh in pose proof (total_part _ size l _ a H) as L; unfold total in L;
      cbn [type_size term_size prop_size raw_type_size native_term_size native_prop_size fold_right] in L; revert L; clear H
  end; intros; lia.
#[export] Hint Extern 2 (type_size _ < _) => solve [size_tac] : kernel_specs.
#[export] Hint Extern 2 (term_size _ < _) => solve [size_tac] : kernel_specs.
#[export] Hint Extern 2 (prop_size _ < _) => solve [size_tac] : kernel_specs.
#[export] Hint Extern 2 (raw_type_size _ < _) => solve [size_tac] : kernel_specs.
#[export] Hint Extern 2 (native_term_size _ < _) => solve [size_tac] : kernel_specs.
#[export] Hint Extern 2 (native_prop_size _ < _) => solve [size_tac] : kernel_specs.
#[export] Hint Extern 2 (total _ _ < _) => solve [size_tac] : kernel_specs.

(* The goal for trees below a bound; an induction on the bound follows. *)
Tactic Notation "bounded" constr(size) "by" ident(k) :=
  let Z := fresh "Z" in pose proof (Nat.lt_succ_diag_r size) as Z; revert Z; generalize (S size) as k; intros k.

(* The body of a lambda that calls itself answers alike at every depth. *)
Ltac uniform_body refuse :=
  let near := fresh "near" in let far := fresh "far" in let L := fresh "L" in
  intros near far L ? ? ? ?;
  let R := fresh "R" in let O := fresh "O" in
  assert (R : forall n k, refuse n k = true \/ (max_elements <= Z.of_nat k)%Z -> (fun _ : exception_kind => True) AllocationFailure) by (intros; exact Logic.I);
  assert (O : forall e, e <> AllocationFailure -> (fun _ : exception_kind => True) e) by (intros; exact Logic.I);
  pose proof (fun i args => kernel_follows refuse (fun _ => True) R O near far i args L); follow_code.
