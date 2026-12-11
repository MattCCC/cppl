(* What each theorem rests on. tools/formal/check.sh requires every line below
   to report "Closed under the global context": no axiom, no admitted lemma,
   nothing but Coq's own kernel (TRUST.md TCB-META-003). The hypotheses of
   check_sound are its explicit premises, not axioms. *)

From CppL Require Import Syntax Semantics Typing Checker Normalize Consistency Certificate Linear Bits.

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
