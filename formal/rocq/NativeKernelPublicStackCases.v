(* A linear input can have a valid memory image and still provide no
   proof of its goal. Both borrows project from a single live cell,
   including a move expression read through a const reference. *)
From Stdlib Require Import List ZArith.
From CppL Require Import Syntax Certificate NativeCxxValue NativeCxxMachine
  NativeCxxRepresentation NativeKernelPlatforms NativeKernelObjects NativeKernelEncoding
  NativeObligations NativeKernelImageStorage NativeKernelPublicStack.
Import ListNotations.
Local Open Scope nat_scope.

Definition empty_linear := NELin [] (FarkasSum []).
Definition settings := Limits 256 32 12 4 16 24.
Definition paired_data :=
  VPair (VVec (RClass C_ProofTerm) [enc_evid NERefl;enc_evid empty_linear])
        (VVec (RClass C_Proposition) [enc_prop NFalse]).

Definition entry_state :=
  State [(9,Cell 4 paired_data); (3,Cell 1 (VInt (KU 16) 513))] 10.
Definition entry_call E low C generation index :=
  Call E low 64 entry_state [] None C NFalse empty_linear settings
    (RVal (enc_context [] None))
    (RMove (Place 9 (Some 4) [PField s_second;PIdx 0]))
    (RLoc (Place 9 (Some generation) [PField s_first;PIdx index]))
    (RVal (enc_limits settings)).

Definition little_fields : list (list Z) :=
  [[1;2];[0;1;0;0;0;0;0;0];[32;0;0;0];[12;0;0;0];[4;0;0;0];[16;0;0;0];[24;0;0;0]]%Z.
Definition entry_blocks :=
  [Block 512 1120; Block 0 0; Block 0 0; Block 128 384; Block 0 0].
Definition entry_image := Image little_fields entry_blocks.

Example paired_arguments : forall C,
  check_caller (entry_call gnu_example true C 4 1) entry_image entry_state = true.
Proof. intros. vm_compute. reflexivity. Qed.

Example big_endian_arguments : forall C,
  check_caller (entry_call llvm_example false C 4 1)
    (Image (map (@rev Z) little_fields) entry_blocks) entry_state = true.
Proof. intros. vm_compute. reflexivity. Qed.

Example other_byte_order : forall C,
  check_caller (entry_call llvm_example false C 4 1) entry_image entry_state = false.
Proof. intros. vm_compute. reflexivity. Qed.

Example expired_proof : forall C,
  check_caller (entry_call gnu_example true C 3 1) entry_image entry_state = false.
Proof. intros. vm_compute. reflexivity. Qed.

Example wrong_proof : forall C,
  check_caller (entry_call gnu_example true C 4 0) entry_image entry_state = false.
Proof. intros. vm_compute. reflexivity. Qed.

Example past_end_proof : forall C,
  check_caller (entry_call gnu_example true C 4 2) entry_image entry_state = false.
Proof. intros. vm_compute. reflexivity. Qed.

Example missing_neighbor_field : forall C,
  check_caller (entry_call gnu_example true C 4 1)
    (Image (tl little_fields) entry_blocks) entry_state = false.
Proof. intros. vm_compute. reflexivity. Qed.

Example overlapping_arguments : forall C,
  check_caller (entry_call gnu_example true C 4 1)
    (Image little_fields (Block 128 1120 :: tl entry_blocks)) entry_state = false.
Proof. intros. vm_compute. reflexivity. Qed.

Example short_proof_storage : forall C,
  check_caller (entry_call gnu_example true C 4 1)
    (Image little_fields (Block 512 1119 :: tl entry_blocks)) entry_state = false.
Proof. intros. vm_compute. reflexivity. Qed.

Example short_goal_storage : forall C,
  check_caller (entry_call llvm_example true C 4 1)
    (Image little_fields (firstn 3 entry_blocks ++ [Block 128 383;Block 0 0])) entry_state = false.
Proof. intros. vm_compute. reflexivity. Qed.

Example misaligned_proof_storage : forall C,
  check_caller (entry_call llvm_example true C 4 1)
    (Image little_fields (Block 513 1120 :: tl entry_blocks)) entry_state = false.
Proof. intros. vm_compute. reflexivity. Qed.

Example clock_hits_root : forall C,
  check_caller (entry_call gnu_example true C 4 1) entry_image
    (State (memory entry_state) 9) = false.
Proof. intros. vm_compute. reflexivity. Qed.

Example repeated_address : forall C,
  check_caller (entry_call gnu_example true C 4 1) entry_image
    (State [(9,Cell 4 paired_data); (9,Cell 1 (VInt (KU 16) 513))] 10) = false.
Proof. intros. vm_compute. reflexivity. Qed.
