(* The saved caller registers, canary and return address have different
   bytes so that a wrong load or stack increment is observable. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeX86Wide NativeX86Linear NativeWideMemory NativeWideCases
  NativeX86Epilogue.
Import ListNotations.
Local Open Scope Z_scope.

Definition saved : bank := fun a =>
  match a with
  | 96 => 7 | 104 => 43 | 112 => 31 | 120 => 51 | 128 => 27
  | 136 => 0x34 | 137 => 0x12 | _ => 0
  end.
Definition before : bank := put (fun _ => 0) 3 1024.
Definition thread (v : Z) := put (fun _ => 0) 40 v.

Example bad_guard : run_epilogue 407 (thread 6) saved before = Some (GuardFailure 596).
Proof. vm_compute. reflexivity. Qed.

Definition resumed_values code :=
  match decode_return code with
  | Some ops =>
      match finish ops 407 (thread 7) (pack saved) before None with
      | Some (Back pc r) => Some (pc, r 0, r 4, r 3, r 12, r 14, r 15)
      | _ => None
      end
  | None => None
  end.

Example checked_resume :
  resumed_values epilogue_code = Some (0x1234, 1024, 144, 43, 31, 51, 27).
Proof. vm_compute. reflexivity. Qed.

Example short_frame_pops_wrong_address :
  resumed_values (byte_at 26 96 epilogue_code) = Some (27, 1024, 136, 7, 43, 31, 51).
Proof. vm_compute. reflexivity. Qed.

Example wrong_tls_slot_stops_return :
  resumed_values (byte_at 5 48 epilogue_code) = None.
Proof. vm_compute. reflexivity. Qed.

Example missing_return_stops_execution :
  resumed_values (firstn 34 epilogue_code) = None.
Proof. vm_compute. reflexivity. Qed.

Example unmodeled_pop_rsp_refused : decode_return (byte_at 27 0x5c epilogue_code) = None.
Proof. vm_compute. reflexivity. Qed.

Example missing_comparison_refused :
  resumed_values (firstn 9 epilogue_code ++ skipn 14 epilogue_code) = None.
Proof. vm_compute. reflexivity. Qed.
