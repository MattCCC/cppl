(* The reference resource checker (RFC 0031 MSP-035, MSP-049; TRUST.md
   TCB-RES-005): the oracle from the logical evidence and the decision of a
   captured resource check. This audits what a proven closure gives (typed
   valuations only, with the closure that shows the limit) and what the
   procedure's acceptance of a record is, NOT that the native checker decides
   as the procedure does on a certificate no record was checked for. *)
From CppL Require ResourceEvidenceOracle.
Print Assumptions ResourceEvidenceOracle.closure_holds_iff.
Print Assumptions ResourceEvidenceOracle.typed_closure_not_total.
Print Assumptions ResourceEvidenceOracle.evidence_oracle_typed.
Print Assumptions ResourceEvidenceOracle.owners_exact_use.
Print Assumptions ResourceEvidenceOracle.evidence_uses_typed.

From CppL Require ResourceReference.
Print Assumptions ResourceReference.reference_accepts_checked.
Print Assumptions ResourceReference.reference_check_accepted.
Print Assumptions ResourceReference.reference_agreement.

(* The conclusions of the checking procedure from what a proven closure gives,
   over the executions whose variables have values of their types (SPEC.md
   MEM-020, MEM-023; TRUST.md TCB-RES-005, TCB-RES-010), and with them what the
   acceptance of a record proves of its program. This audits that these
   executions keep the types, NOT that every C++ execution is one: a Read whose
   value's type ResourceTyped does not prove is asked to give a value of the
   type (ResourceTyped.read_typed). *)
From CppL Require ResourceTyped ResourceTypedProgram ResourceCheckTyped ResourceReferenceSound.
Print Assumptions ResourceTyped.read_typed_range.
Print Assumptions ResourceTyped.read_step_typed.
Print Assumptions ResourceTyped.exec_tied.
Print Assumptions ResourceTyped.exec_t_zeros.
Print Assumptions ResourceTyped.model_respects.
Print Assumptions ResourceTypedProgram.step_typed.
Print Assumptions ResourceTypedProgram.function_meets_t.
Print Assumptions ResourceTypedProgram.prefix_sound_t.
Print Assumptions ResourceTypedProgram.imports_meet_s_typed.
Print Assumptions ResourceTypedProgram.program_callees_meet_t.
Print Assumptions ResourceTypedProgram.program_prefix_sound_t.
Print Assumptions ResourceTypedProgram.program_read_fact_t.
Print Assumptions ResourceTypedProgram.program_step_has_edge_t.
Print Assumptions ResourceTypedProgram.entry_prefix_defined_t.
Print Assumptions ResourceTypedProgram.entry_prefix_sound_t.
Print Assumptions ResourceCheckTyped.oracle_sound_is_typed.
Print Assumptions ResourceCheckTyped.evidence_oracle_sound_typed.
Print Assumptions ResourceCheckTyped.check_program_wf_t.
Print Assumptions ResourceCheckTyped.checked_prefix_sound_typed.
Print Assumptions ResourceCheckTyped.checked_entry_defined_typed.
Print Assumptions ResourceCheckTyped.checked_entry_sound_typed.
Print Assumptions ResourceCheckTyped.checked_read_fact_typed.
Print Assumptions ResourceCheckTyped.checked_step_has_edge_typed.
Print Assumptions ResourceReferenceSound.reference_accepts_defined.
Print Assumptions ResourceReferenceSound.reference_accepts_prefix_sound.

(* What the types are asked for, by examples: a Read that leaves them, and an
   accepted program of which the conclusions over every valuation are false. *)
From CppL Require ResourceTypedTest.
Print Assumptions ResourceTypedTest.reads_tied_decided.
Print Assumptions ResourceTypedTest.untyped_read_leaves_types.
Print Assumptions ResourceTypedTest.converting_checked.
Print Assumptions ResourceTypedTest.closed_answer_not_sound.
Print Assumptions ResourceTypedTest.converting_defined.
Print Assumptions ResourceTypedTest.converting_runs.
Print Assumptions ResourceTypedTest.converting_undefined_outside.
