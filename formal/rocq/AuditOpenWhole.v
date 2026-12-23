(* The guarded text of RFC 0069 on whole arguments, and the soundness of the
   candidate that follows. They rest on the proof of the whole checker, which
   takes a while to walk. *)
From CppL Require NativeKernelOpenWhole.
Print Assumptions NativeKernelOpenWhole.kernel_keeps_whole.
Print Assumptions NativeKernelOpenWhole.guarded_check_terminates.
From CppL Require NativeKernelOpenSound.
Print Assumptions NativeKernelOpenSound.candidate_run_is.
Print Assumptions NativeKernelOpenSound.guarded_builds_admitted.
Print Assumptions NativeKernelOpenSound.candidate_sound.
Print Assumptions NativeKernelOpenSound.candidate_publishes_somewhere.
