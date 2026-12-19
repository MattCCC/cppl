(* Concrete end-to-end traces cross the relocation, empty clone,
   register-only subtraction and stack checks. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeCxxRepresentation NativeX86Wide NativeX86Linear
  NativeWideMemory NativeWideInputs NativeX86Image NativeX86Epilogue
  NativeX86Entry NativeX86Clone NativeWideCases.
Import ListNotations.
Local Open Scope Z_scope.

Definition zero : bank := fun _ => 0.
Definition guard : bank := put zero 40 77.
Definition initial m := Frame (incoming zero) (put m 392 0x1234).
Definition clone_result m tls :=
  match enter_builder guard (initial m) with
  | Some b =>
      match enter_clone guard b with
      | Some (c, pc) => clone_return pc tls c
      | None => None
      end
  | None => None
  end.

Definition dispatch m :=
  match clone_result m guard with
  | Some (Back pc r, bytes) =>
      if pc =? 44 then after_copy (Cpu r (pack (view bytes)) false false) else None
  | _ => None
  end.

Example clone_restores_return_address :
  match clone_result zero guard with
  | Some (Back pc r, m) => (pc, r 4, r 14, r 15, m 256) = (44, 256, 768, 512, 0)
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example corrupted_guard_cannot_resume :
  option_map fst (clone_result zero zero) = Some (GuardFailure 437).
Proof. vm_compute. reflexivity. Qed.

Example clone_nonempty_not_taken : clone_result (put zero 512 4096) guard = None.
Proof. vm_compute. reflexivity. Qed.

Example nonempty_rhs_not_taken : dispatch (put zero 768 4096) = None.
Proof. vm_compute. reflexivity. Qed.

Example stores_exact_signed_difference :
  match dispatch (inputs 3 0 5 0) with
  | Some (ResultStored pc out) =>
      (pc, spelled (octets 8 out 1024), signed_value 128 (spelled (octets 16 out 1040)), out 1072) =
      (407, 0, -2, 1)
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example refusal_never_enters_stores :
  match dispatch (inputs 0 (2 ^ 63) 1 0) with
  | Some (OverflowEdge pc t) => (pc, ofl t, read_wide (mem t) 256) = (246, true, 2 ^ 127 - 1)
  | _ => False
  end.
Proof. vm_compute. reflexivity. Qed.

Example changed_call_addend_rejected : decode_prefix (byte_at 40 1 entry_code) = None.
Proof. vm_compute. reflexivity. Qed.

Example missing_root_test_rejected : decode_prefix (firstn 37 clone_entry ++ skipn 40 clone_entry) = None.
Proof. vm_compute. reflexivity. Qed.
