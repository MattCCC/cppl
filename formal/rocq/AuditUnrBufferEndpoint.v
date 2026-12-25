(* The assumptions of the host of FrameBuffer from its machine to the theorem:
   what it asks of a platform, its join, its strays, and what the machine of
   source_host does in a member call. Every answer must be "Closed under the
   global context". *)
From CppL Require NativeUnrBufferStarts NativeUnrKernelMembers NativeUnrBufferJoin NativeUnrBufferCalls.
From CppL Require NativeUnrBufferEndpoint.

Print Assumptions NativeUnrBufferStarts.names_may_repeat.
Print Assumptions NativeUnrKernelMembers.table_of_layout.
Print Assumptions NativeUnrKernelMembers.fact_has_proposition.
Print Assumptions NativeUnrKernelMembers.allocator_space.
Print Assumptions NativeUnrKernelMembers.plain_fit.
Print Assumptions NativeUnrKernelMembers.roomy_by.
Print Assumptions NativeUnrKernelMembers.roomy_within.
Print Assumptions NativeUnrBufferJoin.join.
Print Assumptions NativeUnrBufferJoin.member.
Print Assumptions NativeUnrBufferJoin.strays.
Print Assumptions NativeUnrBufferCalls.marked_in.
Print Assumptions NativeUnrBufferCalls.meets_method.
Print Assumptions NativeUnrBufferCalls.meets_back.
Print Assumptions NativeUnrBufferCalls.entered_member.
Print Assumptions NativeUnrBufferCalls.deed_meets.
Print Assumptions NativeUnrBufferCalls.deed_back.
Print Assumptions NativeUnrBufferCalls.constructor_back.
Print Assumptions NativeUnrBufferCalls.entered_led.
Print Assumptions NativeUnrBufferCalls.lacking_amiss.
Print Assumptions NativeUnrBufferEndpoint.from_steps.
Print Assumptions NativeUnrBufferEndpoint.starts_from_steps.
Print Assumptions NativeUnrBufferEndpoint.calls_from_steps.
