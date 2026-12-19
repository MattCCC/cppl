(* Refused byte sequences and observable failures of well-formed mutations.
   In particular a bad store must be detectable on the refusal edge. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeWideSubtract NativeX86Wide NativeX86Linear.
Import ListNotations.
Local Open Scope Z_scope.

Definition trial xl xh yl yh :=
  Cpu (fun r => if (r =? 14) || (r =? 15) then 256 else 0)
    (write_wide (write_wide (fun _ => 0) 0 xl xh) 256 yl yh) true true.

Definition observe code s :=
  match execute code 0 s with
  | None => None
  | Some (t, pc) => Some (pc, read_wide (mem t) 0, ofl t)
  end.

Definition byte_at i b (code : list Z) := firstn i code ++ b :: skipn (S i) code.

Example borrow_propagates :
  observe coefficient_code (trial 0 0 1 0) = Some (0x1e, -1, false).
Proof. vm_compute. reflexivity. Qed.

Example underflow_stores_maximum :
  observe coefficient_code (trial 0 (2 ^ 63) 1 0) = Some (0x145, 2 ^ 127 - 1, true).
Proof. vm_compute. reflexivity. Qed.

Example overflow_stores_minimum :
  observe constant_code (trial (radix - 1) (2 ^ 63 - 1) (radix - 1) (radix - 1)) =
    Some (0x22, -2 ^ 127, true).
Proof. vm_compute. reflexivity. Qed.

Example equal_operands_take_success_edge :
  observe constant_code (trial 7 11 7 11) = Some (0xb0, 0, false).
Proof. vm_compute. reflexivity. Qed.

Example ignoring_borrow_changes_high_word :
  observe (byte_at 13 0x2b coefficient_code) (trial 0 0 1 0) =
    Some (0x1e, radix - 1, false).
Proof. vm_compute. reflexivity. Qed.

Example missing_low_store_on_overflow :
  observe (firstn 16 coefficient_code ++ skipn 20 coefficient_code) (trial 0 (2 ^ 63) 1 0) =
    Some (0x141, 2 ^ 127 - radix, true).
Proof. vm_compute. reflexivity. Qed.

Example reversing_branch_loses_success :
  observe (byte_at 29 0x80 constant_code) (trial 7 11 7 11) = Some (0x22, 0, false).
Proof. vm_compute. reflexivity. Qed.

Example wrong_source_register_changes_value :
  observe (byte_at 6 0x48 coefficient_code) (trial 3 0 1 0) = Some (0x1e, 0, false).
Proof. vm_compute. reflexivity. Qed.

Example unsupported_index_rejected : decode (byte_at 3 0x20 constant_code) = None.
Proof. vm_compute. reflexivity. Qed.

Example truncated_jump_rejected : decode (firstn 29 coefficient_code) = None.
Proof. vm_compute. reflexivity. Qed.

Example invalid_byte_rejected : decode (byte_at 33 256 constant_code) = None.
Proof. vm_compute. reflexivity. Qed.

Example trailing_bytes_rejected : decode (constant_code ++ [0x90]) = None.
Proof. vm_compute. reflexivity. Qed.
