(* The assumptions of the member functions of FrameBuffer as runs of the
   machine of source_host, and of what the host of FrameBuffer says to that
   machine for a member call. Kept apart from AuditUnrBuffer, whose modules
   do not depend on that machine. Every answer must be "Closed under the
   global context". *)
From CppL Require Import NativeUnrBufferRuns NativeUnrBufferReply.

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
