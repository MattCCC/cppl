From CppL Require NativeKernelFrameBufferCheck.
Print Assumptions NativeKernelFrameBufferCheck.pop_reaches.
Print Assumptions NativeKernelFrameBufferCheck.no_pop_failure.
(* Release the imports' temporary data before walking the full checker proof. *)
Optimize Heap.
Print Assumptions NativeKernelFrameBufferCheck.pop_then_check.
