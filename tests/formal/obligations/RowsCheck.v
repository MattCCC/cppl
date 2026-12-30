(* Typing and refusal checks for the integer and floating fact tables. *)
From Stdlib Require Import ZArith List Bool.
Import ListNotations.
From CppL Require Import Syntax Semantics Typing FloatFacts IntFacts.

Definition row_valid (r : option prop) : bool :=
  match r with Some P => Typing.valid (fun _ => None) [] P | None => false end.

Definition row_none (r : option prop) : bool := match r with None => true | Some _ => false end.

Example float_rows_valid :
  forallb (fun k => forallb (fun F => row_valid (float_row k [TFloat F])) [Binary32; Binary64])
    (seq 51%nat 8%nat) = true.
Proof. vm_compute. reflexivity. Qed.

Definition widths := seq 1%nat 64%nat.

Example int_unsigned_rows_valid :
  forallb (fun k => forallb (fun w => row_valid (int_row k [TInt w false])) widths) [6; 7; 8; 9; 10; 11]%nat = true.
Proof. vm_compute. reflexivity. Qed.

Example int_signed_rows_valid :
  forallb (fun k => forallb (fun w => row_valid (int_row k [TInt w true])) (0%nat :: widths)) [4; 5; 9; 10]%nat = true.
Proof. vm_compute. reflexivity. Qed.

(* A value over itself is 1 at z and at every signed width but 1, which has
   no 1. *)
Example int_quot_self_rows_valid :
  forallb (fun w => row_valid (int_row 11%nat [TInt w true])) (0%nat :: seq 2%nat 63%nat)
  && row_none (int_row 11%nat [TInt 1%nat true]) = true.
Proof. vm_compute. reflexivity. Qed.

(* No other new type: rows 6 to 8 not at a signed type or z, and rows 0 to 3
   still not at z. *)
Example int_rows_refused :
  forallb (fun k => forallb (fun w => row_none (int_row k [TInt w true])) (0%nat :: widths)) [6; 7; 8]%nat
  && forallb (fun k => row_none (int_row k [TInt 0%nat true])) [0; 1; 2; 3]%nat
  && forallb (fun k => row_none (int_row k [TInt 0%nat false]) && row_none (int_row k [TInt 65%nat false])) (seq 0%nat 12%nat)
  = true.
Proof. vm_compute. reflexivity. Qed.
