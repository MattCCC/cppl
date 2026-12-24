(* What the kernel publishes is sound whatever objects its callers hand over.
   Two of the theorems rest on the proof of the whole checker. *)
From CppL Require NativeKernelOpenSound.
Print Assumptions NativeKernelOpenSound.open_builds_admitted.
Print Assumptions NativeKernelOpenSound.kernel_publishes_whole.
Print Assumptions NativeKernelOpenSound.kernel_sound_on_any_objects.
Print Assumptions NativeKernelOpenSound.kernel_publishes_somewhere.
