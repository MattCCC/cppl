(* The prologues of Builder::subtract and OrderedTable::clone. The
   object has a PLT32 relocation on the CALL displacement. Its target
   is a symbol, not the zero placeholder in the unlinked text section.
   The return PC is an offset in Builder::subtract. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeX86Wide NativeX86Linear NativeX86Image NativeX86Epilogue.
Import ListNotations.
Local Open Scope Z_scope.

Inductive setup :=
  | Push (r : Z)
  | Reserve (size : Z)
  | Move (src dst : Z)
  | ReadGuard (disp : Z)
  | SaveGuard (disp : Z)
  | ReadRoot (src dst : Z)
  | Clear32 (r : Z).
Inductive destination := CloneSymbol | JumpZero (reg displacement : Z).
Definition prologue := (list setup * destination)%type.

Definition prefix_one (bs : list Z) : option (setup * list Z) :=
  match bs with
  | 0x41 :: b :: xs =>
      if (0x50 <=? b) && (b <=? 0x57) then Some (Push (b - 0x48), xs) else None
  | 0x48 :: 0x83 :: 0xec :: d :: xs => if d <? 128 then Some (Reserve d, xs) else None
  | rex :: 0x89 :: m :: xs =>
      if (rex =? 0x48) && (m =? 0x44) then
        match xs with
        | 0x24 :: d :: tail => if d <? 128 then Some (SaveGuard d, tail) else None
        | _ => None
        end
      else if ((rex =? 0x48) || (rex =? 0x49)) && (m / 64 =? 3)
           then Some (Move (m / 8 mod 8) (m mod 8 + if rex =? 0x49 then 8 else 0), xs)
           else None
  | 0x64 :: 0x48 :: 0x8b :: 0x04 :: 0x25 :: a :: b :: c :: d :: xs =>
      Some (ReadGuard (rel32 a b c d), xs)
  | 0x4c :: 0x8b :: m :: xs =>
      if (m / 64 =? 0) && negb ((m mod 8 =? 4) || (m mod 8 =? 5))
      then Some (ReadRoot (m mod 8) (m / 8 mod 8 + 8), xs) else None
  | 0x31 :: m :: xs =>
      if (m / 64 =? 3) && (m mod 8 =? m / 8 mod 8)
      then Some (Clear32 (m mod 8), xs) else None
  | b :: xs =>
      if (0x50 <=? b) && (b <=? 0x57) then Some (Push (b - 0x50), xs) else None
  | _ => None
  end.

Fixpoint prefix (fuel : nat) (bs : list Z) : option prologue :=
  match fuel with
  | O => None
  | S k =>
    match bs with
    | [0xe8; 0; 0; 0; 0] => Some ([], CloneSymbol)
    | [0x4d; 0x85; m; 0x0f; 0x84; a; b; c; d] =>
        if (m / 64 =? 3) && (m mod 8 =? m / 8 mod 8)
        then Some ([], JumpZero (m mod 8 + 8) (rel32 a b c d)) else None
    | 0xf3 :: 0x0f :: 0x1e :: 0xfa :: xs => prefix k xs
    | _ =>
      match prefix_one bs with
      | Some (cmd, xs) => option_map (fun p => (cmd :: fst p, snd p)) (prefix k xs)
      | None => None
      end
    end
  end.

Definition decode_prefix bs :=
  if forallb (fun b => (0 <=? b) && (b <? 256)) bs
  then prefix (length bs) bs else None.

(* Flags from the arithmetic prologue instructions are dead on these
   paths. The branch tests its own register immediately before the jump. *)
Record frame := Frame { file : bank; storage : bank }.
Definition push (r m : bank) x :=
  let p := offset (r 4) (-8) in Frame (put r 4 p) (put m p x).

Definition setup_step (tls : bank) (s : frame) (cmd : setup) :=
  let r := file s in let m := storage s in
  match cmd with
  | Push i => push r m (r i)
  | Reserve d => Frame (put r 4 (offset (r 4) (-d))) m
  | Move src dst => Frame (put r dst (r src)) m
  | ReadGuard d => Frame (put r 0 (tls d)) m
  | SaveGuard d => Frame r (put m (offset (r 4) d) (r 0))
  | ReadRoot src dst => Frame (put r dst (m (r src))) m
  | Clear32 dst => Frame (put r dst 0) m
  end.

Definition enter_builder tls s :=
  match fetch_code 0 code_ranges with
  | Some bs =>
      match decode_prefix bs with
      | Some (ops, CloneSymbol) =>
          let t := fold_left (setup_step tls) ops s in
          Some (push (file t) (storage t) (Z.of_nat (length bs)))
      | _ => None
      end
  | None => None
  end.

Definition enter_clone tls s :=
  match fetch_code 0 clone_ranges with
  | Some bs =>
      match decode_prefix bs with
      | Some (ops, JumpZero i d) =>
          let t := fold_left (setup_step tls) ops s in
          Some (t, offset (Z.of_nat (length bs)) (if file t i =? 0 then d else 0))
      | _ => None
      end
  | None => None
  end.

(* The empty owner is stored before checking the canary. *)
Definition clone_return pc tls s :=
  match fetch_code pc clone_ranges with
  | Some (0x48 :: 0xc7 :: 0x03 :: 0 :: 0 :: 0 :: 0 :: rest) =>
      match decode_return rest with
      | Some ops =>
          let m := put (storage s) (file s 3) 0 in
          option_map (fun t => (t, m)) (finish ops (offset pc 7) tls m (file s) None)
      | None => None
      end
  | _ => None
  end.

Lemma builder_prologue : fetch_code 0 code_ranges = Some entry_code /\
  decode_prefix entry_code = Some
    ([Push 15; Push 14; Push 12; Push 3; Reserve 104; Move 2 14; Move 6 15;
      Move 7 3; ReadGuard 40; SaveGuard 96; Move 4 7; Clear32 2], CloneSymbol).
Proof. vm_compute. split; reflexivity. Qed.

Lemma clone_prologue : fetch_code 0 clone_ranges = Some clone_entry /\
  decode_prefix clone_entry = Some
    ([Push 15; Push 14; Push 13; Push 12; Push 3; Reserve 16; Move 7 3;
      ReadGuard 40; SaveGuard 8; ReadRoot 6 12], JumpZero 12 306).
Proof. vm_compute. split; reflexivity. Qed.

Lemma clone_body : fetch_code 352 clone_ranges = Some clone_empty /\
  decode_return (skipn 7 clone_empty) = Some
    [(ReadFS 40, 9); (CompareStack 8, 5); (IfDifferent 62, 2); (MoveReg 3 0, 3);
     (AddToStack 16, 4); (PopReg 3, 1); (PopReg 12, 2); (PopReg 13, 2);
     (PopReg 14, 2); (PopReg 15, 2); (NearReturn, 1)].
Proof. vm_compute. split; reflexivity. Qed.
