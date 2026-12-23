(* The candidate of RFC 0069 as a kernel: the registered statements about
   `check` hold of it, and what it publishes is sound whatever objects its
   callers hand over. Two of the theorems rest on the proof of the whole
   checker. *)
From CppL Require NativeKernelOpenSound.
Print Assumptions NativeKernelOpenSound.candidate_run_is.
Print Assumptions NativeKernelOpenSound.candidate_keeps_registered.
Print Assumptions NativeKernelOpenSound.guarded_builds_admitted.
Print Assumptions NativeKernelOpenSound.candidate_sound.
Print Assumptions NativeKernelOpenSound.candidate_publishes_somewhere.
