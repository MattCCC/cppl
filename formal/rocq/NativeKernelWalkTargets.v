From Stdlib Require Import List ZArith Bool Lia.
From CppL Require Import NativeCxxValue NativeCxxInteger NativeCxxRepresentation
  NativeWideSubtract NativeX86Wide NativeX86Linear NativeWideMemory NativeWideInputs
  NativeX86Copy NativeX86Empty NativeX86Result NativeX86Image NativeX86Traversal.
From CppL Require Import NativeKernelWalkDecode.
Import ListNotations.
Local Open Scope Z_scope.

(* Instruction boundaries in the two disjoint ranges. Offset 190 is
   alignment padding skipped by the unconditional branch at 188. *)
Theorem decode_first_path :
  walk_decode 89 = Some (CopyReg 2 15,3) /\
  walk_decode 92 = Some (LoadLink 2 32 2,4) /\
  walk_decode 96 = Some (TestReg 2,3) /\
  walk_decode 99 = Some (ShortIf false (-21),2).
Proof. vm_compute. repeat split. Qed.

Theorem decode_seed_path :
  walk_decode 101 = Some (CopyReg 4 12,3).
Proof. vm_compute. repeat split. Qed.

Theorem decode_insert_path :
  walk_decode 104 = Some (CopyReg 12 7,3) /\
  walk_decode 107 = Some (ZeroReg 6,2) /\
  walk_decode 109 = Some (CopyReg 15 2,3) /\
  walk_decode 112 = Some (RelocatedCall,5).
Proof. vm_compute. repeat split. Qed.

Theorem decode_erase_test_path :
  walk_decode 147 = Some (MergeWords 2 1,3) /\
  walk_decode 150 = Some (ShortIf false 11,2).
Proof. vm_compute. repeat split. Qed.

Theorem decode_remove_path :
  walk_decode 152 = Some (CopyReg 12 7,3) /\
  walk_decode 155 = Some (CopyReg 15 6,3) /\
  walk_decode 158 = Some (RelocatedCall,5).
Proof. vm_compute. repeat split. Qed.

Theorem decode_sibling_path :
  walk_decode 163 = Some (LoadLink 15 40 0,4) /\
  walk_decode 167 = Some (CopyReg 15 1,3) /\
  walk_decode 170 = Some (TestReg 0,3) /\
  walk_decode 173 = Some (ShortIf true 17,2) /\
  walk_decode 175 = Some (Padding,1).
Proof. vm_compute. repeat split. Qed.

Theorem decode_descent_path :
  walk_decode 176 = Some (CopyReg 0 15,3) /\
  walk_decode 179 = Some (LoadLink 0 32 0,4) /\
  walk_decode 183 = Some (TestReg 0,3) /\
  walk_decode 186 = Some (ShortIf false (-12),2) /\
  walk_decode 188 = Some (ShortJump (-86),2) /\
  walk_decode 190 = Some (Padding,2).
Proof. vm_compute. repeat split. Qed.

Theorem decode_parent_path :
  walk_decode 192 = Some (LoadLink 1 48 15,4) /\
  walk_decode 196 = Some (TestReg 15,3) /\
  walk_decode 199 = Some (ShortIf true 11,2).
Proof. vm_compute. repeat split. Qed.

Theorem decode_climb_path :
  walk_decode 201 = Some (CompareLink 15 40 1,4) /\
  walk_decode 205 = Some (CopyReg 15 1,3) /\
  walk_decode 208 = Some (ShortIf true (-18),2) /\
  walk_decode 210 = Some (ShortJump (-108),2).
Proof. vm_compute. repeat split. Qed.

Theorem decode_reentry : forall r m c o,
  branch_at 80 (Cpu r m c o) = Some (Cpu r m false false,if r 2 =? 0 then 222 else 89).
Proof.
  intros. assert (Fetch : fetch_code 80 code_ranges = Some (skipn 36 copy_code)) by
    (vm_compute;reflexivity).
  assert (Dec : decode (skipn 36 copy_code) = Some (Block [] (TestZero 2) 133)) by
    (vm_compute;reflexivity).
  unfold branch_at. rewrite Fetch. unfold execute. rewrite Dec.
  cbn [body branch relative regs mem fold_left]. destruct (r 2 =? 0);reflexivity.
Qed.
