(* `check` on whole arguments and on every object a caller can build. Each
   theorem rests on the proof of the whole checker, which takes a while to walk. *)
From CppL Require NativeKernelOpenWhole.
Print Assumptions NativeKernelOpenWhole.kernel_keeps_whole.
Print Assumptions NativeKernelOpenWhole.every_check_terminates.
