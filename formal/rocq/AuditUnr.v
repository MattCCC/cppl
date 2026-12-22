From CppL Require Import NativeUnrTarget NativeUnrProgress NativeUnrGates.
From CppL Require Import NativeUnrOutcomes.
From CppL Require Import NativeUnrLimits.

Print Assumptions NativeUnrProgress.run_to_boundary.
Print Assumptions NativeUnrProgress.continuation_exists.
Print Assumptions NativeUnrProgress.any_fault_blocks.
Print Assumptions NativeUnrGates.validation_cut.
Print Assumptions NativeUnrGates.second_cut.
Print Assumptions NativeUnrGates.calls_replay.
Print Assumptions NativeUnrOutcomes.interpreted.
Print Assumptions NativeUnrOutcomes.replay_result.
Print Assumptions NativeUnrOutcomes.restore_caller.
Print Assumptions NativeUnrOutcomes.returned_check.
Print Assumptions NativeUnrOutcomes.raised_check.
Print Assumptions NativeUnrOutcomes.no_missing_request.
Print Assumptions NativeUnrLimits.member_bounds.
Print Assumptions NativeUnrLimits.decoded_limits.
Print Assumptions NativeUnrLimits.depth_branch.
