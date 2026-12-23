(* The guarded text of RFC 0069 on whole arguments. Each theorem rests on the
   proof of the whole checker, which takes a while to walk. *)
From CppL Require NativeKernelOpenWhole.
Print Assumptions NativeKernelOpenWhole.kernel_keeps_whole.
Print Assumptions NativeKernelOpenWhole.guarded_check_terminates.
