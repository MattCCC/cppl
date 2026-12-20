From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
Import ListNotations.
Local Open Scope Z_scope.

(* Partial decoder for the traversal surrounding the two arithmetic
   blocks. Offsets are relative to the start of Builder::subtract.
   The two rel32 operands are resolved by symbol at their own sites. *)
Inductive walk_instruction :=
| CopyReg (src dst : Z)
| LoadLink (base_reg disp dst : Z)
| ZeroReg (dst : Z)
| TestReg (src : Z)
| MergeWords (src dst : Z)
| CompareLink (base_reg disp src : Z)
| ShortIf (on_zero : bool) (disp : Z)
| ShortJump (disp : Z)
| Padding
| RelocatedCall.

Definition rel8 (d : Z) := if d <? 128 then d else d-256.

Definition decode_walk (code : list Z) : option (walk_instruction * Z) :=
  match code with
  | 0x49::0x89::0xd7::_ => Some (CopyReg 2 15,3)
  | 0x49::0x89::0xe4::_ => Some (CopyReg 4 12,3)
  | 0x4c::0x89::0xe7::_ => Some (CopyReg 12 7,3)
  | 0x4c::0x89::0xfa::_ => Some (CopyReg 15 2,3)
  | 0x4c::0x89::0xfe::_ => Some (CopyReg 15 6,3)
  | 0x4c::0x89::0xf9::_ => Some (CopyReg 15 1,3)
  | 0x49::0x89::0xc7::_ => Some (CopyReg 0 15,3)
  | 0x48::0x8b::0x52::d::_ => Some (LoadLink 2 (rel8 d) 2,4)
  | 0x49::0x8b::0x47::d::_ => Some (LoadLink 15 (rel8 d) 0,4)
  | 0x48::0x8b::0x40::d::_ => Some (LoadLink 0 (rel8 d) 0,4)
  | 0x4c::0x8b::0x79::d::_ => Some (LoadLink 1 (rel8 d) 15,4)
  | 0x49::0x3b::0x4f::d::_ => Some (CompareLink 15 (rel8 d) 1,4)
  | 0x31::0xf6::_ => Some (ZeroReg 6,2)
  | 0x48::0x85::0xd2::_ => Some (TestReg 2,3)
  | 0x48::0x85::0xc0::_ => Some (TestReg 0,3)
  | 0x4d::0x85::0xff::_ => Some (TestReg 15,3)
  | 0x48::0x09::0xd1::_ => Some (MergeWords 2 1,3)
  | 0x75::d::_ => Some (ShortIf false (rel8 d),2)
  | 0x74::d::_ => Some (ShortIf true (rel8 d),2)
  | 0xeb::d::_ => Some (ShortJump (rel8 d),2)
  | 0x90::_ => Some (Padding,1)
  | 0x66::0x90::_ => Some (Padding,2)
  | 0xe8::0::0::0::0::_ => Some (RelocatedCall,5)
  | _ => None
  end.

Definition walk_decode pc :=
  match fetch_code pc traversal_ranges with
  | Some bytes => decode_walk bytes
  | None => None
  end.

Theorem short_displacement : forall b, byte_value b -> -128 <= rel8 b < 128.
Proof. unfold byte_value,rel8. intros. destruct (Z.ltb_spec b 128);lia. Qed.

Theorem short_encoding : forall b, byte_value b -> rel8 b mod 256 = b.
Proof.
  unfold byte_value,rel8. intros. destruct (Z.ltb_spec b 128).
  - apply Z.mod_small. lia.
  - replace (b-256) with (b+(-1)*256) by lia. rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Theorem walk_partition :
  length left_descent_code = 28%nat /\ length advance_code = 65%nat /\
  fetch_code 117 traversal_ranges = None /\ fetch_code 212 traversal_ranges = None.
Proof. vm_compute. repeat split. Qed.

Theorem walk_octets : Forall byte_value (left_descent_code++advance_code).
Proof. unfold left_descent_code,advance_code. repeat (apply Forall_cons;[unfold byte_value;lia|]). constructor. Qed.
