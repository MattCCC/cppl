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
Inductive condition := OnOverflow (flag : bool) | TestZero (r : Z).
Record block := Block { body : list instruction; branch : condition; relative : Z }.

Definition opcode (b : Z) :=
  match b with
  | 0x8b => Some Load64 | 0x89 => Some Store64
  | 0x2b => Some Sub64 | 0x1b => Some Sbb64
  | _ => None
  end.

(* Only REX.W with optional B, a base alone or a nonnegative disp8.
   The only supported SIB is scale 1, no index, base rsp or r12. *)
Definition operand (rex m : Z) (tail : list Z) :=
  let rm := m mod 8 in
  if (rex =? 0x48) || (rex =? 0x49) then
    let extra := if rex =? 0x49 then 8 else 0 in
    if (m / 64 =? 0) && negb ((rm =? 4) || (rm =? 5)) then
      Some ((m / 8 mod 8, rm + extra, 0), tail)
    else if (m / 64 =? 0) && (rm =? 4) then
      match tail with
      | 0x24 :: xs => Some ((m / 8 mod 8, rm + extra, 0), xs)
      | _ => None
      end
    else if (m / 64 =? 1) then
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

(* Recognize the linker-independent alignment NOP in the loop header. *)
Definition padding : list Z :=
  [0x66; 0x66; 0x66; 0x66; 0x66; 0x66; 0x2e; 0x0f; 0x1f; 0x84; 0; 0; 0; 0; 0].

Fixpoint instructions (fuel : nat) (code : list Z) : option block :=
  match fuel with
  | O => None
  | S k =>
    match code with
    | 0x66 :: _ =>
        if list_eq_dec Z.eq_dec (firstn (length padding) code) padding
        then instructions k (skipn (length padding) code) else None
    (* TEST r64,r64 followed immediately by JE rel32. No intermediate
       instruction observes flags. Only identical registers are supported. *)
    | [0x48; 0x85; m; 0x0f; 0x84; a; b; c; d] =>
        if (m / 64 =? 3) && (m / 8 mod 8 =? m mod 8)
        then Some (Block [] (TestZero (m mod 8)) (rel32 a b c d)) else None
    | [0x0f; j; a; b; c; d] =>
        if (j =? 0x80) || (j =? 0x81)
        then Some (Block [] (OnOverflow (j =? 0x80)) (rel32 a b c d)) else None
    | rex :: op :: m :: tail =>
        match opcode op, operand rex m tail with
        | Some t, Some ((r, p, d), xs) =>
            match instructions k xs with
            | Some b => Some (Block (Op t r p d :: body b) (branch b) (relative b))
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
      let next := fun taken : bool => offset pc (Z.of_nat (length code) + if taken then relative b else 0) in
      match branch b with
      | OnOverflow flag => Some (t, next (Bool.eqb (ofl t) flag))
      | TestZero r => Some (Cpu (regs t) (mem t) false false, next (regs t r =? 0))
      end
  end.
