(* What std::make_unique<T>(x) asks the platform for, where T is written and in
   Box, whose T has no name in the machine. *)
From CppL Require NativeKernelBoxRequests.

Print Assumptions NativeKernelBoxRequests.make_unique_written.
Print Assumptions NativeKernelBoxRequests.make_unique_written_in_turns.
Print Assumptions NativeKernelBoxRequests.make_unique_named.
Print Assumptions NativeKernelBoxRequests.make_unique_refused.
Print Assumptions NativeKernelBoxRequests.make_unique_undefined.
Print Assumptions NativeKernelBoxRequests.box_made.
Print Assumptions NativeKernelBoxRequests.box_needs.
Print Assumptions NativeKernelBoxRequests.box_copied.
Print Assumptions NativeKernelBoxRequests.box_asks_for_its_object.
