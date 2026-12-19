(* The post-store block reads the thread guard, branches on mismatch,
   restores registers from the frame, and pops the return address. The
   model observes the transfer of control, not the caller's next step. *)
From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeWideMemory NativeX86Empty NativeX86Image.
Import ListNotations.
Local Open Scope Z_scope.

Inductive command :=
  | ReadFS (d : Z)
  | CompareStack (d : Z)
  | IfDifferent (d : Z)
  | MoveReg (src dst : Z)
  | AddToStack (d : Z)
  | PopReg (dst : Z)
  | NearReturn.

(* Each command carries the address increment of its encoding. The
   compare and move forms here have REX.W and no extension bits. *)
Definition decode_one (code : list Z) : option (command * Z * list Z) :=
  match code with
  | 0x64 :: 0x48 :: 0x8b :: 0x04 :: 0x25 :: a :: b :: c :: d :: rest =>
      Some (ReadFS (rel32 a b c d), 9, rest)
  | 0x48 :: 0x3b :: 0x44 :: 0x24 :: d :: rest =>
      if d <? 128 then Some (CompareStack d, 5, rest) else None
  | 0x75 :: d :: rest =>
      if d <? 128 then Some (IfDifferent d, 2, rest) else None
  | 0x0f :: 0x85 :: a :: b :: c :: d :: rest => Some (IfDifferent (rel32 a b c d), 6, rest)
  | 0x48 :: 0x89 :: m :: rest =>
      if m / 64 =? 3 then Some (MoveReg (m / 8 mod 8) (m mod 8), 3, rest) else None
  | 0x48 :: 0x83 :: 0xc4 :: d :: rest =>
      if d <? 128 then Some (AddToStack d, 4, rest) else None
  | 0x41 :: b :: rest =>
      if (0x58 <=? b) && (b <=? 0x5f) then Some (PopReg (b - 0x50), 2, rest) else None
  | [0xc3] => Some (NearReturn, 1, [])
  | b :: rest =>
      if (0x58 <=? b) && (b <=? 0x5f) && negb (b =? 0x5c)
      then Some (PopReg (b - 0x58), 1, rest) else None
  | [] => None
  end.

Fixpoint commands (fuel : nat) (code : list Z) : option (list (command * Z)) :=
  match fuel with
  | O => None
  | S k =>
      match decode_one code with
      | Some (cmd, n, []) => Some [(cmd, n)]
      | Some (cmd, n, tail) => option_map (cons (cmd, n)) (commands k tail)
      | None => None
      end
  end.

Definition decode_return code :=
  if forallb (fun b => (0 <=? b) && (b <? 256)) code
  then commands (length code) code else None.

Inductive transfer := GuardFailure (pc : Z) | Back (pc : Z) (r : bank).

(* The optional comparison is consumed by JNE. A jump with no modeled
   comparison or any fall-through past the available bytes is refused. *)
Fixpoint finish (ops : list (command * Z)) (pc : Z) (tls m r : bank) (equal : option bool)
    : option transfer :=
  match ops with
  | [] => None
  | (cmd, n) :: rest =>
    let next := offset pc n in
    match cmd with
    | ReadFS d => finish rest next tls m (put r 0 (tls d)) equal
    | CompareStack d => finish rest next tls m r (Some (r 0 =? m (offset (r 4) d)))
    | IfDifferent d =>
        match equal with
        | Some true => finish rest next tls m r None
        | Some false => Some (GuardFailure (offset next d))
        | None => None
        end
    | MoveReg src dst => finish rest next tls m (put r dst (r src)) equal
    | AddToStack d => finish rest next tls m (put r 4 (offset (r 4) d)) None
    | PopReg dst =>
        let saved := m (r 4) in
        finish rest next tls m (put (put r dst saved) 4 (offset (r 4) 8)) equal
    | NearReturn => Some (Back (m (r 4)) (put r 4 (offset (r 4) 8)))
    end
  end.

Definition run_epilogue pc tls bytes r :=
  match fetch_code pc code_ranges with
  | Some code =>
      match decode_return code with
      | Some ops => finish ops pc tls (pack bytes) r None
      | None => None
      end
  | None => None
  end.

Lemma decode_epilogue : decode_return epilogue_code = Some
  [(ReadFS 40, 9); (CompareStack 96, 5); (IfDifferent 169, 6);
   (MoveReg 3 0, 3); (AddToStack 104, 4); (PopReg 3, 1);
   (PopReg 12, 2); (PopReg 14, 2); (PopReg 15, 2); (NearReturn, 1)].
Proof. vm_compute. reflexivity. Qed.

Definition resumed (m : bank) stack result (r : bank) :=
  r 0 = result /\ r 4 = offset stack 144 /\
  r 3 = m (offset stack 104) /\ r 12 = m (offset stack 112) /\
  r 14 = m (offset stack 120) /\ r 15 = m (offset stack 128).

Theorem checked_return : forall tls bytes r,
  let m := pack bytes in let stack := r 4 in
  if tls 40 =? m (offset stack 96) then
    exists final, run_epilogue 407 tls bytes r = Some (Back (m (offset stack 136)) final) /\
      resumed m stack (r 3) final
  else run_epilogue 407 tls bytes r = Some (GuardFailure 596).
Proof.
  intros tls bytes r m stack. unfold run_epilogue. rewrite epilogue_entry, decode_epilogue.
  cbn [finish put Z.eqb Pos.eqb]. unfold stack, m.
  destruct (tls 40 =? pack bytes (offset (r 4) 96)).
  - repeat rewrite advance. eexists. split; [reflexivity|]. repeat split; reflexivity.
  - reflexivity.
Qed.
