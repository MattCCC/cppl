From CppL Require Import NativeUnrTarget NativeUnrProgress NativeUnrGates.
From CppL Require Import NativeUnrOutcomes.
From CppL Require Import NativeUnrLimits.
From CppL Require Import NativeUnrEntry NativeUnrCheck NativeUnrGap NativeUnrCompose.
From CppL Require Import NativeUnrArmGuard NativeUnrProbe NativeUnrWitness.
From CppL Require Import NativeUnrCleanup.
From CppL Require Import NativeUnrKernel.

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
Print Assumptions NativeUnrGap.gap_facts_sound.
Print Assumptions NativeUnrCompose.image_of_whole.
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
Print Assumptions NativeUnrCleanup.cleanup_restores.
Print Assumptions NativeUnrCleanup.no_caller_write.
Print Assumptions NativeUnrCleanup.no_second_failure.
Print Assumptions NativeUnrCleanup.nested_failure.
Print Assumptions NativeUnrKernel.refinement_from_steps.
Print Assumptions NativeUnrKernel.cut_reaches_boundary.
Print Assumptions NativeUnrKernel.checked_boundary.
Print Assumptions NativeUnrKernel.component_publication.
