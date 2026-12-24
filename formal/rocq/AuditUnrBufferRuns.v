(* The assumptions of the member functions of FrameBuffer as runs of the
   machine of source_host, of what the host of FrameBuffer says to that
   machine for a member call, and of the host as a machine beside it. Kept
   apart from AuditUnrBuffer, whose modules do not depend on that machine.
   Every answer must be "Closed under the global context". *)
From CppL Require Import NativeUnrBufferRuns NativeUnrBufferReply NativeUnrBufferHost.

Print Assumptions NativeUnrBufferRuns.method_runs.
Print Assumptions NativeUnrBufferRuns.subscript_runs.
Print Assumptions NativeUnrBufferRuns.span_runs.
Print Assumptions NativeUnrBufferRuns.size_runs.
Print Assumptions NativeUnrBufferRuns.index_runs.
Print Assumptions NativeUnrBufferRuns.span_converts.
Print Assumptions NativeUnrBufferRuns.pop_back_runs.
Print Assumptions NativeUnrBufferRuns.clear_runs.
Print Assumptions NativeUnrBufferRuns.reserve_runs.
Print Assumptions NativeUnrBufferRuns.reserve_count_runs.
Print Assumptions NativeUnrBufferRuns.push_back_copy_runs.
Print Assumptions NativeUnrBufferRuns.push_back_copy_faults.
Print Assumptions NativeUnrBufferRuns.push_back_copy_any.
Print Assumptions NativeUnrBufferRuns.push_back_move_runs.

(* The reply read off the header: a platform that says it at the count of a
   member call meets the premises of the theorems above, and answers the
   host's own requests as the platform of the text does. *)
Print Assumptions NativeUnrBufferReply.reply_serves.
Print Assumptions NativeUnrBufferReply.reply_turn.
Print Assumptions NativeUnrBufferReply.header_reply_answers.
Print Assumptions NativeUnrBufferReply.member_pol_answers.
Print Assumptions NativeUnrBufferReply.member_pol_serves.
Print Assumptions NativeUnrBufferReply.member_pol_slots.

(* The host as a machine: it stops only with an outcome, a step of client
   code is the step of source_host where that does not stray, a step of the
   text inside a member call is one source_host does not take, and both in
   the form of NativeUnrAdaptive. *)
Print Assumptions NativeUnrBufferHost.pstep_stops.
Print Assumptions NativeUnrBufferHost.pfault_stops.
Print Assumptions NativeUnrBufferHost.tidy_ticked.
Print Assumptions NativeUnrBufferHost.tidy_declared.
Print Assumptions NativeUnrBufferHost.tidy_retired.
Print Assumptions NativeUnrBufferHost.tidy_assigned.
Print Assumptions NativeUnrBufferHost.client_unwind.
Print Assumptions NativeUnrBufferHost.client_perform.
Print Assumptions NativeUnrBufferHost.client_follows.
Print Assumptions NativeUnrBufferHost.inner_step.
Print Assumptions NativeUnrBufferHost.under_ends.
Print Assumptions NativeUnrBufferHost.timed.
Print Assumptions NativeUnrBufferHost.stopped_seen.
Print Assumptions NativeUnrBufferHost.bare_sees.
Print Assumptions NativeUnrBufferHost.pace_here.
Print Assumptions NativeUnrBufferHost.client_shown.
Print Assumptions NativeUnrBufferHost.inside_silent.
Print Assumptions NativeUnrBufferHost.host_simulated.
