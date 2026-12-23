(* Objects an exception or a move left incomplete, and the guard that would
   refuse them (RFC 0069). They are about the candidate text of
   NativeKernelGuardText, not about the pinned kernel, and no registered
   obligation rests on them. What rests on the proof of the whole checker is
   in parts of its own, and so is what is about Context::define. *)
From CppL Require AuditOpenWhole AuditOpenDefinition AuditOpenSound.
From CppL Require NativeKernelOpenObjects.
Print Assumptions NativeKernelOpenObjects.walked_type.
Print Assumptions NativeKernelOpenObjects.walked_term.
Print Assumptions NativeKernelOpenObjects.walked_prop.
Print Assumptions NativeKernelOpenObjects.walked_certificate.
Print Assumptions NativeKernelOpenObjects.walked_evid.
Print Assumptions NativeKernelOpenObjects.walk_type_whole.
Print Assumptions NativeKernelOpenObjects.walk_term_whole.
Print Assumptions NativeKernelOpenObjects.walk_prop_whole.
Print Assumptions NativeKernelOpenObjects.walk_certificate_whole.
Print Assumptions NativeKernelOpenObjects.walk_evid_whole.
From CppL Require NativeKernelGuardText.
Print Assumptions NativeKernelGuardText.guarded_program_is_source.
From CppL Require NativeKernelOpenCoverage.
Print Assumptions NativeKernelOpenCoverage.fits_walk_type.
Print Assumptions NativeKernelOpenCoverage.fits_walk_term.
Print Assumptions NativeKernelOpenCoverage.fits_walk_prop.
Print Assumptions NativeKernelOpenCoverage.fits_walk_certificate.
Print Assumptions NativeKernelOpenCoverage.fits_walk_evid.
Print Assumptions NativeKernelOpenCoverage.prop_is_open.
Print Assumptions NativeKernelOpenCoverage.evid_is_open.
Print Assumptions NativeKernelOpenCoverage.whole_call_callable.
Print Assumptions NativeKernelOpenCoverage.registered_call_is_open.
Print Assumptions NativeKernelOpenCoverage.guarded_ends_exactly.
From CppL Require NativeKernelGuardCalls.
Print Assumptions NativeKernelGuardCalls.kept_syntax.
Print Assumptions NativeKernelGuardCalls.kept_run_function.
From CppL Require NativeKernelGuardRun.
Print Assumptions NativeKernelGuardRun.shared_names.
Print Assumptions NativeKernelGuardRun.shared_tables.
Print Assumptions NativeKernelGuardRun.shared_layouts.
Print Assumptions NativeKernelGuardRun.shared_constants.
Print Assumptions NativeKernelGuardRun.shared_functions.
Print Assumptions NativeKernelGuardRun.check_point.
Print Assumptions NativeKernelGuardRun.guarded_check_is.
Print Assumptions NativeKernelGuardRun.tables_kept.
Print Assumptions NativeKernelGuardRun.kernel_kept.
Print Assumptions NativeKernelGuardRun.check_kept.
Print Assumptions NativeKernelGuardRun.kernel_to_guarded.
Print Assumptions NativeKernelGuardRun.guarded_deeper.
Print Assumptions NativeKernelGuardRun.guarded_refused.
Print Assumptions NativeKernelGuardRun.guarded_ends.
Print Assumptions NativeKernelGuardRun.guarded_check_ends.
From CppL Require NativeKernelGuardWalks.
Print Assumptions NativeKernelGuardWalks.type_walk.
Print Assumptions NativeKernelGuardWalks.term_walk.
Print Assumptions NativeKernelGuardWalks.proposition_walk.
Print Assumptions NativeKernelGuardWalks.certificate_walk.
Print Assumptions NativeKernelGuardWalks.proof_walk.
Print Assumptions NativeKernelGuardWalks.declared_walks.
From CppL Require NativeKernelGuardEntry.
Print Assumptions NativeKernelGuardEntry.gap_refused.
From CppL Require NativeKernelGuardPasses.
Print Assumptions NativeKernelGuardPasses.pinned_check_is.
Print Assumptions NativeKernelGuardPasses.guard_is_inserted.
Print Assumptions NativeKernelGuardPasses.guard_moves_the_counter.
From CppL Require NativeKernelOpenRefusal.
Print Assumptions NativeKernelOpenRefusal.kernel_refuses_gaps.
Print Assumptions NativeKernelOpenRefusal.gap_refusal_is.
Print Assumptions NativeKernelOpenRefusal.kernel_terminates_on_gaps.
Print Assumptions NativeKernelOpenRefusal.each_gap_refused_somewhere.
Print Assumptions NativeKernelOpenRefusal.gap_refused_somewhere.
