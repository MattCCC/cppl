(* What each theorem rests on. tools/formal/check.sh requires every line below
   to report "Closed under the global context": no axiom, no admitted lemma,
   nothing but Coq's own kernel (TRUST.md TCB-META-003). The hypotheses of
   check_sound are its explicit premises, not axioms. *)

From CppL Require Import Syntax Semantics Typing Checker Normalize Consistency Certificate Linear Bits Domains Derived.

(* IEEE 754 binary arithmetic (RFC 0030), required without import: its names
   (eval, holds, valid) stay those of the kernel's model above. *)
From CppL Require FloatRound FloatOps FloatEncode FloatCell FloatKernel FloatExamples FloatFacts FloatOrder.

(* The integer lemma table (RFC 0033), required without import as the float
   modules are. *)
From CppL Require IntFacts.

Print Assumptions check_sound.
Print Assumptions check_consistent.
Print Assumptions syntactic_consistency.
Print Assumptions syntactic_soundness.
Print Assumptions check_certificate_sound.
Print Assumptions nf_sound.
Print Assumptions check_sound_normalized.
Print Assumptions lin_sound_model.
Print Assumptions check_sound_closed.
Print Assumptions check_consistent_closed.
Print Assumptions kernel_sound.
Print Assumptions kernel_consistent.

(* z, the mathematical integers: exact where a machine type wraps, and
   representability ill typed there. *)
Print Assumptions z_exact.
Print Assumptions z_typing.

(* Domains.v: @N as z at its nonnegative values, and the conversions between
   the machine integers and z, as the obligations generator states them. *)
Print Assumptions nat_member_sound.
Print Assumptions nat_quantifiers.
Print Assumptions nat_closed.
Print Assumptions nat_sub_defined.
Print Assumptions nat_of_defined.
Print Assumptions z_embedding.
Print Assumptions z_narrow.
Print Assumptions z_no_induction.
Print Assumptions strip_nat_guard_valid.
Print Assumptions strip_nat_guard_restore.
Print Assumptions strip_nat_guard_negative.

(* Derived.v: the compositions of kernel rules proof statements and automation
   build, each accepted exactly when its parts are, and the order termination
   measures descend in, well founded. *)
Print Assumptions chk_quantify.
Print Assumptions chk_let.
Print Assumptions chk_let_quantified.
Print Assumptions check_let.
Print Assumptions let_sound.
Print Assumptions kernel_let.
Print Assumptions kernel_let_sound.
Print Assumptions chk_assume.
Print Assumptions chk_rewrite.
Print Assumptions chk_split.
Print Assumptions split_sound.
Print Assumptions chk_contradiction.
Print Assumptions contradiction_goal_free.
Print Assumptions contradiction_sound.
Print Assumptions chk_induction.
Print Assumptions induction_sound.
Print Assumptions chk_apply.
Print Assumptions chk_instantiate.
Print Assumptions chk_convert.
Print Assumptions convert_sound.
Print Assumptions chk_symmetry.
Print Assumptions chk_linkage.
Print Assumptions chk_definitional.
Print Assumptions chk_cases_on.
Print Assumptions rewrite_context_inst.
Print Assumptions chk_premise_split.
Print Assumptions chk_rewrite_context.
Print Assumptions chk_rewrite_context_back.
Print Assumptions chk_relative.
Print Assumptions chk_discharge.
Print Assumptions chk_intros.
Print Assumptions chk_omitted_case.
Print Assumptions omitted_case_goal_free.
Print Assumptions holds_plex.
Print Assumptions unsigned_nonneg.
Print Assumptions descent_wf.
Print Assumptions no_infinite_descent.
Print Assumptions descent_of_obligation.
Print Assumptions calls_wf.
Print Assumptions group_induction.
Print Assumptions group_terminates.

(* Bits.v: the identities the obligation generator lowers shifts and bitwise
   operators by. Correspondence lemmas about those formulas, not about the
   kernel, which never relies on them. *)
Print Assumptions prims_agree.
Print Assumptions shl_lowered.
Print Assumptions shl_exact.
Print Assumptions shr_lowered.
Print Assumptions masked_lowered.
Print Assumptions masked_empty.
Print Assumptions conjoined_lowered.
Print Assumptions or_lowered.
Print Assumptions xor_lowered.
Print Assumptions xor_ones_lowered.
Print Assumptions signed_and.
Print Assumptions signed_or.
Print Assumptions signed_xor.
Print Assumptions signed_conjoined.
Print Assumptions select_prims_agree.
Print Assumptions select_count_clamp.
Print Assumptions by_count_sound.
Print Assumptions shl_by_count.
Print Assumptions shl_by_count_exact.
Print Assumptions shr_by_count.
Print Assumptions rotation_selector.
Print Assumptions rotation_arm.
Print Assumptions ceiling_power_least.
Print Assumptions byte_terms_exact.
Print Assumptions xor_cancelled.
Print Assumptions reduced_endpoint.
Print Assumptions separate_runs.
Print Assumptions FloatRound.round_pos_correct.
Print Assumptions FloatRound.round_pos_unique.
Print Assumptions FloatRound.round_pos_none.
Print Assumptions FloatRound.round_pos_monotone.
Print Assumptions FloatRound.round_pos_exact.
Print Assumptions FloatOps.round_rounds.
Print Assumptions FloatOps.rounds_round.
Print Assumptions FloatOps.eval_holds.
Print Assumptions FloatOps.fadd_correct.
Print Assumptions FloatOps.fmul_correct.
Print Assumptions FloatOps.fdiv_correct.
Print Assumptions FloatOps.of_int_correct.
Print Assumptions FloatOps.fconvert_correct.
Print Assumptions FloatOps.fadd_comm.
Print Assumptions FloatOps.fmul_comm.
Print Assumptions FloatOps.round_exact.
Print Assumptions FloatOps.fmul_one_r.
Print Assumptions FloatOps.fadd_zero_r.
Print Assumptions FloatOps.of_int_exact.
Print Assumptions FloatOps.trunc_spec.
Print Assumptions FloatOps.round_monotone.
Print Assumptions FloatOps.fadd_monotone.
Print Assumptions FloatOps.fmul_monotone.
Print Assumptions FloatOps.of_int_monotone.
Print Assumptions FloatOps.fmul_sign.
Print Assumptions FloatOps.fdiv_sign.
Print Assumptions FloatOps.fadd_cancel.
Print Assumptions FloatOps.flt_trans.
Print Assumptions FloatOps.fle_total.
Print Assumptions FloatExamples.fmul_one_r_binary64.
Print Assumptions FloatExamples.of_int_exact_binary64.
Print Assumptions FloatEncode.decode_valid.
Print Assumptions FloatEncode.encode_decode.
Print Assumptions FloatEncode.decode_encode.
Print Assumptions FloatEncode.encode_canonical.
Print Assumptions FloatCell.round_unbounded_j.
Print Assumptions FloatCell.round_pos_stable.
Print Assumptions FloatCell.round_cell_correct.
Print Assumptions FloatKernel.kadd_fin_correct.
Print Assumptions FloatKernel.kmul_fin_correct.
Print Assumptions FloatKernel.kdiv_fin_correct.
Print Assumptions FloatKernel.kconvert_fin_correct.
Print Assumptions FloatKernel.kadd_correct.
Print Assumptions FloatKernel.ksub_correct.
Print Assumptions FloatKernel.kmul_correct.
Print Assumptions FloatKernel.kdiv_correct.
Print Assumptions FloatKernel.kof_int_correct.
Print Assumptions FloatKernel.kconvert_correct.
Print Assumptions FloatKernel.kneg_correct.
Print Assumptions FloatKernel.kcompare_correct.
Print Assumptions FloatKernel.classify_correct.
Print Assumptions FloatKernel.ktrunc_correct.
Print Assumptions FloatKernel.kadd_width.
Print Assumptions FloatKernel.kmul_width.
Print Assumptions FloatKernel.kdiv_width.
Print Assumptions FloatKernel.norm_width.
Print Assumptions FloatKernel.shift_wrap.

(* The float sort in the core (RFC 0030, Implementation 3): every row of the
   float_fact table holds in every interpretation, and a float primitive's
   fold and operand order keep its type and value. check_sound, nf_sound and
   the closed theorems above cover the extended core. *)
Print Assumptions FloatFacts.float_row_sound.
Print Assumptions nfprim_sound.

(* The theorems rows 23 to 50 of the float lemma table transcribe (RFC 0030):
   classification, negation, order and monotonicity of the IEEE 754 model,
   and that no row lies beyond float_rows, the count the kernel's is compared
   with. *)
Print Assumptions FloatOrder.finite_not_nan.
Print Assumptions FloatOrder.finite_not_inf.
Print Assumptions FloatOrder.not_nan_inf_finite.
Print Assumptions FloatOrder.finite_between.
Print Assumptions FloatOrder.fneg_is_nan.
Print Assumptions FloatOrder.fneg_is_inf.
Print Assumptions FloatOrder.fneg_is_finite.
Print Assumptions FloatOrder.fneg_antitone.
Print Assumptions FloatOrder.flt_feq.
Print Assumptions FloatOrder.flt_feq_sym.
Print Assumptions FloatOrder.fle_trans.
Print Assumptions FloatOrder.fle_flt_trans.
Print Assumptions FloatOrder.flt_fle_trans.
Print Assumptions FloatOrder.flt_fle.
Print Assumptions FloatOrder.fadd_monotone_r.
Print Assumptions FloatOrder.fsub_monotone_l.
Print Assumptions FloatOrder.fsub_antitone_r.
Print Assumptions FloatOrder.fmul_monotone_r.
Print Assumptions FloatOrder.fmul_antitone_l.
Print Assumptions FloatOrder.fmul_antitone_r.
Print Assumptions FloatOrder.fdiv_monotone_l.
Print Assumptions FloatOrder.fdiv_antitone_l.
Print Assumptions FloatOrder.fdiv_antitone_r.
Print Assumptions FloatOrder.fdiv_monotone_r.
Print Assumptions FloatOrder.fdiv_antitone_r_neg.
Print Assumptions FloatOrder.fdiv_monotone_r_neg.
Print Assumptions FloatOrder.fsub_fadd.
Print Assumptions FloatOrder.of_int_finite.
Print Assumptions FloatFacts.float_row_beyond.
Print Assumptions FloatFacts.feq_refl.
Print Assumptions FloatFacts.feq_sym.
Print Assumptions FloatFacts.feq_fle.
Print Assumptions FloatFacts.fle_antisym.
Print Assumptions FloatFacts.not_flt_fle.
Print Assumptions FloatFacts.not_fle_flt.
Print Assumptions FloatFacts.fle_not_nan_l.
Print Assumptions FloatFacts.fle_not_nan_r.

(* The integer lemma table (RFC 0033): every row of the int_fact table holds
   in every interpretation, and no row lies beyond int_rows, the count the
   kernel's is compared with. The lemmas the rows transcribe: a truncated
   quotient stays in range unless it is the least value over -1, its product
   with the divisor lies between zero and the dividend, and it shrinks toward
   zero as the divisor grows. *)
Print Assumptions IntFacts.int_row_sound.
Print Assumptions IntFacts.int_row_beyond.
Print Assumptions IntFacts.quot_in_range.
Print Assumptions IntFacts.mul_quot_in_range.
Print Assumptions IntFacts.quot_antitone_nonneg.
Print Assumptions IntFacts.quot_antitone_nonpos.
Print Assumptions IntFacts.urange.
Print Assumptions IntFacts.quot_pos_between.
Print Assumptions IntFacts.quot_pos_value.
Print Assumptions IntFacts.wrap_mod.
Print Assumptions IntFacts.wrap_congr.
Print Assumptions IntFacts.quot_rem_wrap.
Print Assumptions IntFacts.rem_self_value.
Print Assumptions IntFacts.one_in_range.
Print Assumptions IntFacts.quot_self_value.

(* Each part prints its own assumptions. check.sh verifies the count
   and the answers separately for every part of this audit. *)
From CppL Require AuditArithmeticSystem.
From CppL Require AuditBuilders.
From CppL Require AuditAcceptance.
From CppL Require AuditUnderSpec.
From CppL Require AuditCheck.
From CppL Require AuditCheckCases.
From CppL Require AuditCheckHolds.
From CppL Require AuditCheckRefinement.
From CppL Require AuditCheckUnder.
From CppL Require AuditCompilation.
From CppL Require AuditBuffers.
From CppL Require AuditArgumentOrders.
From CppL Require AuditQuietOrder.
From CppL Require AuditStrictOrders.
From CppL Require AuditTableSearch.
From CppL Require AuditSortedFactors.
From CppL Require AuditSearchedSubscript.
From CppL Require AuditMapSearch.
From CppL Require AuditSearch.
From CppL Require AuditContextAdmission.
From CppL Require AuditContextDefine.
From CppL Require AuditKernelVerdict.
From CppL Require AuditAdmittedContexts.
From CppL Require AuditDefinitionRefinement.
From CppL Require AuditCapabilityMembers.
From CppL Require AuditReachableOrder.
From CppL Require AuditTokens.
From CppL Require AuditReachedTokens.
From CppL Require AuditCallPoints.
From CppL Require AuditOpenObjects.
From CppL Require AuditBufferHistories.
From CppL Require AuditBufferCheck.
From CppL Require AuditBufferPop.
From CppL Require AuditBufferScope.
From CppL Require AuditBufferBinder.
From CppL Require AuditBufferLayers.
From CppL Require AuditBufferNested.
From CppL Require AuditBufferValidation.
From CppL Require AuditFrames.
From CppL Require AuditBufferPublication.
From CppL Require AuditBufferPasses.
From CppL Require AuditContainers.
From CppL Require AuditContexts.
From CppL Require AuditExecution.
From CppL Require AuditFacts.
From CppL Require AuditFloatConversions.
From CppL Require AuditFloatNormalization.
From CppL Require AuditFloatOperations.
From CppL Require AuditFloatRows.
From CppL Require AuditFloatTerms.
From CppL Require AuditFloating.
From CppL Require AuditInterface.
From CppL Require AuditKernel.
From CppL Require AuditLinear.
From CppL Require AuditLinearInduction.
From CppL Require AuditLinearInductionSteps.
From CppL Require AuditLinearSystem.
From CppL Require AuditLinearTruth.
From CppL Require AuditLinearValues.
From CppL Require AuditNativeModels.
From CppL Require AuditNormalization.
From CppL Require AuditNormalizer.
From CppL Require AuditPolynomial.
From CppL Require AuditPrimitiveOperations.
From CppL Require AuditPrimitives.
From CppL Require AuditPublication.
From CppL Require AuditPublicationEntry.
From CppL Require AuditPublicationBuffers.
From CppL Require AuditPublicationStorage.
From CppL Require AuditPublicationLifetime.
From CppL Require AuditPublicationWindow.
From CppL Require AuditSoundness.
From CppL Require AuditSourceConsistency.
From CppL Require AuditSourceRefinement.
From CppL Require AuditSourceSoundness.
From CppL Require AuditSourceStorage.
From CppL Require AuditSourceTermination.
From CppL Require AuditStorage.
From CppL Require AuditTableChanges.
From CppL Require AuditTableRemoval.
From CppL Require AuditTerms.
From CppL Require AuditTranslation.
From CppL Require AuditValuesAtAllLevels.
From CppL Require AuditOrderedModel.
From CppL Require AuditFoundations.
From CppL Require AuditTypedLawReplay.
From CppL Require AuditRunRequests.
