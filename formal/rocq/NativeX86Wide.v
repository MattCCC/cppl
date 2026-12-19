(* The straight-line x86-64 subset used by the inlined Wide subtractions.
   State projects a single thread onto registers, aligned 8-byte memory
   accesses, CF and OF. Addresses are byte offsets. The executable block
   ends at its conditional branch. No fault or permission model here. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeWideSubtract.
Import ListNotations.
Local Open Scope Z_scope.

Inductive operation := Load64 | Store64 | Sub64 | Sbb64.
Record instruction := Op { operation_of : operation; reg : Z; base : Z; displacement : Z }.
Record block := Block { body : list instruction; on_overflow : bool; relative : Z }.

Definition opcode (b : Z) :=
  match b with
  | 0x8b => Some Load64 | 0x89 => Some Store64
  | 0x2b => Some Sub64 | 0x1b => Some Sbb64
  | _ => None
  end.

(* Only REX.W with optional B, ModR/M mod=01 and a nonnegative disp8.
   The only supported SIB is scale 1, no index, base rsp or r12. *)
Definition operand (rex m : Z) (tail : list Z) :=
  let rm := m mod 8 in
  if (rex =? 0x48) || (rex =? 0x49) then
    if (m / 64 =? 1) then
      let extra := if rex =? 0x49 then 8 else 0 in
      let rest := if rm =? 4 then
                    match tail with 0x24 :: xs => xs | _ => [] end
                  else tail in
      match rest with
      | d :: xs => if d <? 128 then Some ((m / 8 mod 8, rm + extra, d), xs) else None
      | [] => None
      end
    else None
  else None.

(* rel32 is measured from the first byte after the jump. *)
Definition rel32 a b c d :=
  a + 256 * b + 65536 * c + 16777216 * (if d <? 128 then d else d - 256).

Fixpoint instructions (fuel : nat) (code : list Z) : option block :=
  match fuel with
  | O => None
  | S k =>
    match code with
    | [0x0f; j; a; b; c; d] =>
        if (j =? 0x80) || (j =? 0x81)
        then Some (Block [] (j =? 0x80) (rel32 a b c d)) else None
    | rex :: op :: m :: tail =>
        match opcode op, operand rex m tail with
        | Some t, Some ((r, p, d), xs) =>
            match instructions k xs with
            | Some b => Some (Block (Op t r p d :: body b) (on_overflow b) (relative b))
            | None => None
            end
        | _, _ => None
        end
    | _ => None
    end
  end.

Definition decode code :=
  if forallb (fun b => (0 <=? b) && (b <? 256)) code
  then instructions (length code) code else None.

Definition bank := Z -> Z.
Definition put (f : bank) (at_ v : Z) : bank := fun p => if p =? at_ then v else f p.
Record cpu := Cpu { regs : bank; mem : bank; cf : bool; ofl : bool }.
Definition offset (p d : Z) := (p + d) mod radix.

Definition step (s : cpu) (i : instruction) : cpu :=
  let r := regs s in let m := mem s in let a := offset (r (base i)) (displacement i) in
  let dst := reg i in
  match operation_of i with
  | Load64 => Cpu (put r dst (m a)) m (cf s) (ofl s)
  | Store64 => Cpu r (put m a (r dst)) (cf s) (ofl s)
  | Sub64 | Sbb64 =>
      let borrow := match operation_of i with Sbb64 => cf s | _ => false end in
      let x := r dst in let y := m a in
      Cpu (put r dst (sub64 x y borrow)) m (borrow64 x y borrow) (overflow64 x y borrow)
  end.

Definition execute (code : list Z) (pc : Z) (s : cpu) : option (cpu * Z) :=
  match decode code with
  | None => None
  | Some b =>
      let t := fold_left step (body b) s in
      let d := if Bool.eqb (ofl t) (on_overflow b) then relative b else 0 in
      Some (t, offset pc (Z.of_nat (length code) + d))
  end.
