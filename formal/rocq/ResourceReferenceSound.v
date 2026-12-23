(* What the acceptance of a record proves of the program it states
   (docs/SPEC.md MEM-021, MEM-023; RFC 0031 MSP-049; docs/TRUST.md
   TCB-RES-005).

   ResourceReference.reference_accepts_checked says that the procedure accepted
   the certificate of the record, each discharge by evidence it took proven by
   the kernel as the closure over the using function's logical types.
   ResourceCheckTyped says what that gives of the executions over values of
   these types. Together they leave no hypothesis on the evidence:

     reference_accepts_defined        every operation that a function of the
                                      program reaches from its arguments is
                                      memory-defined, its callees run as their
                                      bodies do;
     reference_accepts_prefix_sound   every finite prefix of an execution from a
                                      state in the certificate's invariant
                                      keeps it and reaches no undefined
                                      operation.

   What they rest on is in the statements: a model of the kernel's context that
   the record's definitions make; the imported and asserted summaries
   (ResourceTypedProgram.imports_meet_t); and of the execution the two
   correspondences ResourceTyped.exec_t asks (docs/TRUST.md TCB-RES-008,
   TCB-RES-010). What they do not speak of: whether the record is the
   certificate the native checker checked, and whether the program it states is
   the C++ function's. *)

From Stdlib Require Import List String.
Import ListNotations.
From CppL Require Import Syntax Semantics Linear ReplayExecution Resource ResourceModel ResourceValid ResourceStep
  ResourceUpdate ResourceCall ResourceProgram ResourceStored ResourceStoredProgram ResourceCheckProgram
  ResourceEvidenceOracle ResourceReference ResourceTyped ResourceTypedProgram ResourceCheckTyped.

Local Open Scope nat_scope.

(* The oracle of an accepted record is sound at values of the types. *)
Lemma reference_accepts_parts : forall s, reference_accepts s = true ->
  exists C, replay_execution_prepare (sn_kernel s) (sn_core s) (sn_definitions s) = Some C /\
    check_program (c_sig C) (reference_oracle C s) (certificate_program (sn_certificate s)) = true /\
    forall M : model C, oracle_sound_typed (m_interp C M) (certificate_program (sn_certificate s)) (reference_oracle C s).
Proof.
  intros s H. destruct (reference_accepts_checked s H) as (_ & C & Hp & Hc & Use).
  exists C. split; [exact Hp|]. split; [exact Hc|]. intros M fc n G Q Hfc Hn Hd rho. exact (Use M fc n G Q Hfc Hn Hd rho).
Qed.

Theorem reference_accepts_defined : forall s, reference_accepts s = true ->
  exists C, replay_execution_prepare (sn_kernel s) (sn_core s) (sn_definitions s) = Some C /\
    forall (M : model C) imp_defined imp_step, let I := m_interp C M in let P := certificate_program (sn_certificate s) in
      imports_meet_t I P imp_defined imp_step ->
      forall fc vals gh ls ps mem next iota F, In fc (ct_functions (sn_certificate s)) ->
      of_types I (sm_logical (contract_of fc)) vals -> of_types I (sm_ghosts (contract_of fc)) gh ->
      of_types I (other_types (fc_program fc)) ls -> machine_ok (cmach ps mem next) ->
      valid_s I iota (vals ++ gh) (cmach ps mem next) (sm_pre (contract_of fc)) F ->
      sat I (vals ++ gh) (sm_preconditions (contract_of fc)) ->
      forall m rho S nd,
      exec_t I (pstep_t I P imp_step (fc_program fc)) (fc_program fc) 0 (vals ++ ls) (cmach ps mem next) m rho S ->
      nth_error (fn_nodes (fc_program fc)) m = Some nd ->
      defined I (pdef_t I P imp_defined imp_step (fc_program fc)) rho S (n_op nd).
Proof.
  intros s H. destruct (reference_accepts_parts s H) as (C & Hp & Hc & Ok). exists C. split; [exact Hp|].
  intros M imp_defined imp_step I P Imp.
  exact (checked_entry_defined_typed I P imp_defined imp_step (c_sig C) (reference_oracle C s) (model_respects C M)
           (Ok M) Hc Imp).
Qed.

Theorem reference_accepts_prefix_sound : forall s, reference_accepts s = true ->
  exists C, replay_execution_prepare (sn_kernel s) (sn_core s) (sn_definitions s) = Some C /\
    forall (M : model C) imp_defined imp_step, let I := m_interp C M in let P := certificate_program (sn_certificate s) in
      imports_meet_t I P imp_defined imp_step ->
      forall fc F n0 rho0 S0 n rho S, In fc (ct_functions (sn_certificate s)) ->
      vars_typed I fc rho0 -> invariant_s I fc F n0 rho0 S0 ->
      exec_t I (pstep_t I P imp_step (fc_program fc)) (fc_program fc) n0 rho0 S0 n rho S ->
      vars_typed I fc rho /\ invariant_s I fc F n rho S /\ frame_keeps F (mc_mem S0) (mc_mem S) /\
      forall nd, nth_error (fn_nodes (fc_program fc)) n = Some nd ->
        defined I (pdef_t I P imp_defined imp_step (fc_program fc)) rho S (n_op nd).
Proof.
  intros s H. destruct (reference_accepts_parts s H) as (C & Hp & Hc & Ok). exists C. split; [exact Hp|].
  intros M imp_defined imp_step I P Imp.
  exact (checked_prefix_sound_typed I P imp_defined imp_step (c_sig C) (reference_oracle C s) (model_respects C M)
           (Ok M) Hc Imp).
Qed.
