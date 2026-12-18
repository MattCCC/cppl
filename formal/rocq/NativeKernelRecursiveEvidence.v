(* A single order selector applies recursively to every evidence
   form. The height is internal to the proof of termination. No
   computed truth value is available at height zero. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic NativeKernelObjects
  NativeKernelInterface NativeKernelChecker NativeKernelEvidence NativeKernelUnder
  NativeCxxOperandSelection NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelRecursiveReflexivity NativeKernelRecursiveGeneralization NativeKernelRecursiveUniversal
  NativeKernelRecursiveHypothesis NativeKernelRecursiveDischarge NativeKernelRecursiveImplication
  NativeKernelRecursiveTransport NativeKernelRecursiveCond NativeKernelRecursiveLin
  NativeKernelRecursiveIntroductions NativeKernelRecursiveEliminations NativeKernelRecursiveDisjunction
  NativeKernelRecursiveOrE NativeKernelRecursiveFalsity NativeKernelRecursiveInduction
  NativeKernelRecursiveWitness NativeKernelRecursiveExistential NativeKernelRecursiveFloat
  NativeKernelRecursiveInteger.
Import ListNotations.
Local Open Scope nat_scope.

Section Evidence.
Hypothesis type_of_ok : type_of_refines.
Hypothesis normalize_ok : normalize_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis describe_in_context_ok : describe_in_context_refines.
Hypothesis float_row_ok : float_row_refines.
Hypothesis float_undecoded_ok : float_undecoded_refines.
Hypothesis int_row_ok : int_row_refines.
Hypothesis int_undecoded_ok : int_undecoded_refines.
Hypothesis arithmetic_system_ok : arithmetic_system_refines.
Hypothesis refutes_ok : refutes_refines.

(* One case, from the cases of smaller evidence. *)
Lemma frame_next : forall pick refuse child j, child_cases child j -> forall e, native_evid_size e <= j -> frame_case (check_frame refuse pick child) e.
Proof.
  intros pick refuse child j IH e Z. destruct e.
  - apply frame_refl; assumption.
  - eapply frame_all_intro; eassumption.
  - eapply frame_all_elim; eassumption.
  - apply frame_hyp; assumption.
  - eapply frame_imp_intro; eassumption.
  - eapply frame_imp_elim; eassumption.
  - eapply frame_equality_elim; eassumption.
  - eapply frame_cond; eassumption.
  - eapply frame_lin; eassumption.
  - eapply frame_and_intro; eassumption.
  - eapply frame_and_elim; eassumption.
  - eapply frame_or_intro; eassumption.
  - eapply frame_or_elim; eassumption.
  - eapply frame_false_elim; eassumption.
  - eapply frame_induction; eassumption.
  - eapply frame_exists_intro; eassumption.
  - eapply frame_exists_elim; eassumption.
  - apply frame_float; assumption.
  - apply frame_int; assumption.
Qed.

Theorem every_frame : forall E pick height, child_cases (check_frames E pick height) height.
Proof.
  intros E pick height. induction height as [|height IH]; intros e Size; [lia|].
  exact (frame_next pick E _ height IH e ltac:(lia)).
Qed.
End Evidence.
