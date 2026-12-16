(* The classification of primitives in kernel/src/term.cpp, run from its
   source. The operand may hold any number an enumerator's type can hold. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Normalize NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelInterface.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.

Abbreviation here name nth := ltac:(function_number "kernel/src/term.cpp" name nth) (only parsing).

(* Decisions on the number of an operation. *)
Definition between (low high o : nat) : bool := Nat.leb low o && Nat.leb o high.
Definition comparison_number : nat -> bool := between 1 6.
Definition representability_number : nat -> bool := between 11 13.
Definition arithmetic_number (o : nat) : bool := Nat.eqb o 0 || between 9 10 o.
Definition boolean_number (o : nat) : bool := comparison_number o || representability_number o || Nat.eqb o 7.
Definition primitive_arity (o : nat) : nat := match op_of o with Some p => arity p | None => 0 end.
Definition float_arity (o : nat) : nat :=
  if between 0 3 o || between 5 8 o then 2 else if Nat.eqb o 4 || between 9 15 o then 1 else 0.
Definition boolean_float_number (o : nat) : bool := between 5 12 o.

(* The number is one of the first k, or none of them. *)
Ltac numbered o k :=
  let rec go k := lazymatch k with
    | O => idtac
    | S ?k => destruct o as [|o]; [ | go k]
    end in go k.
Ltac enumerated o k :=
  match goal with
  | H : (Z.of_nat o = ?c)%Z |- _ => let H' := fresh in assert (H' : o = Z.to_nat c) by lia; cbn in H'; subst o; reflexivity
  | |- _ => first [ solve [unfold comparison_number, representability_number, arithmetic_number, boolean_float_number, between; truths]
                  | numbered o k; try reflexivity; exfalso; lia ]
  end.
Ltac classified k :=
  let refuse := fresh "refuse" in let fuel := fresh "fuel" in let a := fresh "a" in let o := fresh "o" in
  let M := fresh "M" in let n := fresh "n" in let B := fresh "B" in let A := fresh "A" in let O := fresh "O" in
  intros refuse fuel a o M n B A O; enter; repeat bind; run; leave; unfold yields; do 2 f_equal; enumerated o k.

Lemma is_comparison_spec : forall refuse fuel a o M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat o)) -> fits_byte o ->
  pure (kernel refuse fuel (here "is_comparison" 0) [a]) M n (yields (VBool (comparison_number o))) only_allocation.
Proof. classified 17. Qed.
Lemma is_representability_spec : forall refuse fuel a o M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat o)) -> fits_byte o ->
  pure (kernel refuse fuel (here "is_representability" 0) [a]) M n (yields (VBool (representability_number o))) only_allocation.
Proof. classified 17. Qed.
Lemma is_arithmetic_spec : forall refuse fuel a o M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat o)) -> fits_byte o ->
  pure (kernel refuse fuel (here "is_arithmetic" 0) [a]) M n (yields (VBool (arithmetic_number o))) only_allocation.
Proof. classified 17. Qed.
#[export] Hint Resolve is_comparison_spec is_representability_spec is_arithmetic_spec : kernel_specs.
Lemma yields_boolean_spec : forall refuse fuel a o M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat o)) -> fits_byte o ->
  pure (kernel refuse fuel (here "yields_boolean" 1) [a]) M n (yields (VBool (boolean_number o))) only_allocation.
Proof.
  intros refuse fuel a o M n B A O. enter. repeat bind. run.
  all: leave; unfold yields; do 2 f_equal; unfold boolean_number;
    repeat match goal with H : ?b = _ |- context [?b] => rewrite H end; cbn [orb]; try reflexivity.
  destruct (Z.eqb_spec (Z.of_nat o) 7), (Nat.eqb_spec o 7); try reflexivity; exfalso; lia.
Qed.
Lemma arity_spec : forall refuse fuel a o M n,
  below n M -> gives M a (VEnum E_PrimOp (Z.of_nat o)) -> fits_byte o ->
  pure (kernel refuse fuel (here "arity" 1) [a]) M n (yields (VInt (KU 64) (Z.of_nat (primitive_arity o)))) only_allocation.
Proof. classified 18. Qed.
Lemma float_arity_spec : forall refuse fuel a o M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat o)) -> fits_byte o ->
  pure (kernel refuse fuel (here "arity" 0) [a]) M n (yields (VInt (KU 64) (Z.of_nat (float_arity o)))) only_allocation.
Proof. classified 16. Qed.
Lemma float_yields_boolean_spec : forall refuse fuel a o M n,
  below n M -> gives M a (VEnum E_FloatOp (Z.of_nat o)) -> fits_byte o ->
  pure (kernel refuse fuel (here "yields_boolean" 0) [a]) M n (yields (VBool (boolean_float_number o))) only_allocation.
Proof. classified 16. Qed.
#[export] Hint Resolve yields_boolean_spec arity_spec float_arity_spec float_yields_boolean_spec : kernel_specs.

(* The reference to a parameter by its position: the last one is the innermost
   binder. A position that is out of range gives an index that no context has. *)
Definition parameter_index (count position : nat) : Z :=
  ((if Nat.ltb position count then Z.of_nat count - 1 - Z.of_nat position else Z.of_nat count) mod 2 ^ 32)%Z.
Lemma parameter_reference_spec : forall refuse fuel a b count position M n,
  below n M -> gives M a (VInt (KU 64) (Z.of_nat count)) -> gives M b (VInt (KU 64) (Z.of_nat position)) ->
  fits_word (Z.of_nat count) -> fits_word (Z.of_nat position) ->
  pure (kernel refuse fuel (here "parameter_reference" 0) [a; b]) M n
    (yields (VObj C_VarIndex [(F_value, VInt (KU 32) (parameter_index count position))])) only_allocation.
Proof.
  intros refuse fuel a b count position M n B A1 A2 C P. numerals. enter. repeat bind. unfold parameter_index. run.
  all: leave; unfold yields; do 4 f_equal; destruct (Nat.ltb_spec position count); try (exfalso; lia); power_numeral; f_equal; lia.
Qed.
#[export] Hint Resolve parameter_reference_spec : kernel_specs.
Lemma parameter_index_bound : forall count position, position < count -> fits_index count ->
  parameter_index count position = Z.of_nat (count - 1 - position).
Proof.
  intros count position H C. unfold parameter_index. rewrite (proj2 (Nat.ltb_lt _ _) H). numerals. rewrite Z.mod_small by lia. lia.
Qed.
