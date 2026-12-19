(* The root moves as a pointer representation. The tag is a single byte. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeCxxRepresentation NativeWideSubtract NativeX86Wide
  NativeX86Linear NativeWideMemory NativeWideCases NativeX86Result.
Import ListNotations.
Local Open Scope Z_scope.

Definition output_trial :=
  let r := put (put (put (fun _ => 0) 3 256) 0 (radix - 1)) 1 (radix - 1) in
  Cpu r (put (put (put (fun _ => 0) 0 1024) 264 77) 304 0xaaff) false false.

Definition observe_result code :=
  match run_stores code 0 output_trial with
  | Some (out, pc) => Some (pc, spelled (octets 8 out 256), out 264,
                            signed_value 128 (spelled (octets 16 out 272)), out 304, out 305)
  | None => None
  end.

Example publishes_minus_one :
  observe_result result_code = Some (19, 1024, 77, -1, 1, 0xaa).
Proof. vm_compute. reflexivity. Qed.

Example wrong_discriminator :
  observe_result (byte_at 18 0 result_code) = Some (19, 1024, 77, -1, 0, 0xaa).
Proof. vm_compute. reflexivity. Qed.

Example wrong_displacement :
  observe_result (byte_at 10 8 result_code) = Some (19, 1024, 255, -radix, 1, 0xaa).
Proof. vm_compute. reflexivity. Qed.

Example missing_high_store :
  observe_result (firstn 11 result_code ++ skipn 15 result_code) =
    Some (15, 1024, 77, radix - 1, 1, 0xaa).
Proof. vm_compute. reflexivity. Qed.

Example missing_tag_rejected : decode_stores (firstn 15 result_code) = None.
Proof. vm_compute. reflexivity. Qed.

Example reserved_extension_rejected : decode_stores (byte_at 16 0x4b result_code) = None.
Proof. vm_compute. reflexivity. Qed.
