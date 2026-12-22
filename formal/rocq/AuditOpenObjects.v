(* Objects an exception or a move left incomplete, and the guard that would
   refuse them (RFC 0069). They are about the candidate text of
   NativeKernelGuardText, not about the pinned kernel, and no registered
   obligation rests on them. *)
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
