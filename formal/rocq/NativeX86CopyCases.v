(* The empty path needs the live register values from the copy. A direct
   jump to SUB with the wrong values is distinguishable even with a
   correctly populated destination. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeWideSubtract NativeX86Wide NativeX86Linear
  NativeX86Copy NativeWideCases.
Import ListNotations.
Local Open Scope Z_scope.

Definition copy_trial (root l h : Z) :=
  let r := put (put (fun _ => 0) 14 256) 15 512 in
  let m := put (fun _ => 0) 256 root in
  Cpu r (write_wide (write_wide m 256 1 0) 512 l h) true true.

Definition take_direct code s :=
  match execute code 0 s with
  | Some (u, pc) =>
      if pc =? 0xb2 then
        match execute direct_code pc u with
        | Some (t, after) => Some (after, read_wide (mem t) 0)
        | None => None
        end
      else None
  | None => None
  end.

Example direct_borrows :
  take_direct copy_code (copy_trial 0 0 1) = Some (0x158, radix - 1).
Proof. vm_compute. reflexivity. Qed.

Example direct_underflow :
  take_direct copy_code (copy_trial 0 0 (2 ^ 63)) = Some (0xca, 2 ^ 127 - 1).
Proof. vm_compute. reflexivity. Qed.

Example nonempty_enters_loop :
  option_map snd (execute copy_code 0 (copy_trial 1024 0 1)) = Some 0x2d.
Proof. vm_compute. reflexivity. Qed.

Example skipped_loads_need_the_copy :
  take_direct (byte_at 3 0x18 copy_code) (copy_trial 0 0 1) = Some (0x158, radix).
Proof. vm_compute. reflexivity. Qed.

Example wrong_entry_refused :
  take_direct (byte_at 41 0x84 copy_code) (copy_trial 0 0 1) = None.
Proof. vm_compute. reflexivity. Qed.

Example different_test_operands_refused : decode (byte_at 38 0xd1 copy_code) = None.
Proof. vm_compute. reflexivity. Qed.

Example changed_padding_refused : decode (byte_at 22 0x90 copy_code) = None.
Proof. vm_compute. reflexivity. Qed.
