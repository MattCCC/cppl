From CppL Require Import NativeUnrTarget NativeUnrProgress NativeUnrGates.
From CppL Require Import NativeUnrOutcomes.
From CppL Require Import NativeUnrLimits.
From CppL Require Import NativeUnrEntry NativeUnrCheck NativeUnrCompose.
From CppL Require Import NativeUnrArmGuard NativeUnrProbe NativeUnrWitness.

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
Print Assumptions NativeUnrEntry.prepared.
Print Assumptions NativeUnrCheck.layout_guard.
Print Assumptions NativeUnrCheck.check_cut_sound.
Print Assumptions NativeUnrCompose.represented_from_inputs.
Print Assumptions NativeUnrCompose.boundary_sound.
Print Assumptions NativeUnrCompose.compose.
Print Assumptions NativeUnrEntry.prepared_retired.
Print Assumptions NativeUnrArmGuard.instruction_guard.
Print Assumptions NativeUnrArmGuard.fallthrough.
Print Assumptions NativeUnrProbe.probe_sound.
Print Assumptions NativeUnrWitness.probe_cut.
Print Assumptions NativeUnrWitness.possible_cut.
Print Assumptions NativeUnrWitness.false_reflexivity.
Print Assumptions NativeUnrWitness.out_of_fuel.
