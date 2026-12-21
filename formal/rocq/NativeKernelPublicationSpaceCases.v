(* The last caller word need not be fully owned. A disjoint block can
   also leave too little space for this particular layout. *)
From Stdlib Require Import List ZArith Bool.
From CppL Require Import NativeCxxPlatform NativeCxxRepresentation NativeKernelPlatforms
  NativeKernelImageStorage NativeKernelPublicStackCases NativeKernelPublicFrames
  NativeKernelBufferStacks NativeKernelContainerProbe NativeKernelPublicationSpace
  NativeKernelPublicationCases.
Import ListNotations.
Local Open Scope Z_scope.

Definition unaligned_end := Block 1632 3 :: entry_blocks.

Example next_headers :
  scan_blocks unaligned_end = true /\
  first_header unaligned_end = 1640 /\ second_header unaligned_end = 1672 /\
  room_for_stacks gnu_example unaligned_end 1 0 = true /\
  room_for_stacks llvm_example unaligned_end 1 1 = true.
Proof. vm_compute. repeat split. Qed.

Example last_word :
  match project_stacks gnu_example (spare_heap 1 reflexive) [] [] 1 0
    (first_header unaligned_end) (second_header unaligned_end) unaligned_end (fun _ => 257) with
  | Some im => stack_words im 1632 = 257 /\ stack_words im 1656 = 0 /\
      stack_words im 1664 = 1 /\ stack_words im 1696 = 0 /\
      local_data im = Some 1%nat /\ premise_data im = None
  | None => False
  end.
Proof. vm_compute. repeat split. Qed.

Example overlapping_site : stack_site 1632 1664 unaligned_end = false.
Proof. vm_compute. reflexivity. Qed.

Example address_limit :
  let bs := [Block (size_max-31) 32] in
  scan_blocks bs = true /\ room_for_stacks gnu_example bs 1 0 = false /\
  stack_site (first_header bs) (second_header bs) bs = false.
Proof. vm_compute. repeat split. Qed.
