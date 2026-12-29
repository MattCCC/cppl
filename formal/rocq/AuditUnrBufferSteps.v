(* The conditional reduction to member contracts and the kernel client.
   These statements retain their explicit hypotheses. *)
From CppL Require NativeUnrBufferSteps NativeUnrBufferReturn NativeUnrBufferSize.

Print Assumptions NativeUnrBufferSteps.all_steps.
Print Assumptions NativeUnrBufferSteps.from_members.
Print Assumptions NativeUnrBufferReturn.normal_return.
Print Assumptions NativeUnrBufferSize.size_certified.
Print Assumptions NativeUnrBufferSize.with_size.
Print Assumptions NativeUnrBufferSize.after_size.
Print Assumptions NativeUnrBufferReturn.retains_same
  NativeUnrBufferReturn.frame_update
  NativeUnrBufferReturn.frame_return
  NativeUnrBufferReturn.frame_certificate
  NativeUnrBufferReturn.normal_frame
  NativeUnrBufferSize.lost_frame
  NativeUnrBufferSize.size_frame
  NativeUnrBufferSize.size_join.
