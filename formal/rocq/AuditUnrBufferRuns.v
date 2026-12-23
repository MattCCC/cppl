(* The assumptions of the member functions of FrameBuffer as runs of the
   machine of source_host. Kept apart from AuditUnrBuffer, whose modules do
   not depend on that machine. Every answer must be "Closed under the global
   context". *)
From CppL Require Import NativeUnrBufferRuns.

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
