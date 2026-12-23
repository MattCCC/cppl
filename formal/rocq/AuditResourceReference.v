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
