(* check_under, from check.cpp: what it accepts, the model's checker accepts on
   the same evidence. The cases of the evidence are proven one by one in the
   NativeKernelCheck modules; here they are put together by induction on the
   size of the evidence, the measure of the recursion. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic NativeKernelObjects
  NativeKernelInterface NativeKernelChecker NativeKernelEvidence NativeKernelUnder
  NativeKernelCheckReflexivity NativeKernelCheckGeneralization NativeKernelCheckUniversal NativeKernelCheckHypothesis
  NativeKernelCheckDischarge NativeKernelCheckImplication NativeKernelCheckTransport NativeKernelCheckCond
  NativeKernelCheckLin NativeKernelCheckIntroductions NativeKernelCheckEliminations NativeKernelCheckDisjunction
  NativeKernelCheckOrE NativeKernelCheckFalsity NativeKernelCheckInduction NativeKernelCheckWitness
  NativeKernelCheckExistential NativeKernelCheckFloat NativeKernelCheckInteger.
From CppL Require Import NativeKernelCheckTargets NativeKernelChildCases NativeKernelProgram NativeCxxPlatform.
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
Lemma checked_next : forall refuse child external j, child_cases child j ->
  calls_system external -> calls_checker external ->
  forall e, native_evid_size e <= j -> frame_case (checking_body refuse child external) e.
Proof.
  intros refuse child external j IH System Checker e Z. destruct e.
  - apply checked_refl; assumption.
  - eapply checked_all_intro; eassumption.
  - eapply checked_all_elim; eassumption.
  - apply checked_hyp; assumption.
  - eapply checked_imp_intro; eassumption.
  - eapply checked_imp_elim; eassumption.
  - eapply checked_equality_elim; eassumption.
  - eapply checked_cond; eassumption.
  - eapply checked_lin; eassumption.
  - eapply checked_and_intro; eassumption.
  - eapply checked_and_elim; eassumption.
  - eapply checked_or_intro; eassumption.
  - eapply checked_or_elim; eassumption.
  - eapply checked_false_elim; eassumption.
  - eapply checked_induction; eassumption.
  - eapply checked_exists_intro; eassumption.
  - eapply checked_exists_elim; eassumption.
  - apply checked_float; assumption.
  - apply checked_int; assumption.
Qed.

Fixpoint checking_frames E external height : list rv -> exec rv :=
  match height with
  | O => fun _ => diverge
  | S remaining => checking_body E (checking_frames E external remaining) external
  end.

Theorem checking_children : forall E external,
  calls_system external -> calls_checker external ->
  forall height, child_cases (checking_frames E external height) height.
Proof.
  intros E external System Checker height. induction height as [|h IH]; intros e Size; [lia|].
  exact (checked_next E _ _ h IH System Checker e ltac:(lia)).
Qed.

Lemma under_next : forall refuse j, under_below refuse j -> forall e, native_evid_size e <= j -> under_case refuse e.
Proof.
  intros refuse j IH e Size.
  exact (direct_case refuse e (checked_next refuse _ _ j (direct_children _ _ IH)
    arithmetic_system_ok refutes_ok e Size)).
Qed.

Lemma under_every : forall refuse j, under_below refuse j.
Proof.
  intros refuse j. induction j as [|j IH]; intros ds L G H pc pl pa b c pd depth P e N n Z; [lia|].
  exact (under_next refuse j IH e ltac:(lia) ds L G H pc pl pa b c pd depth P N n).
Qed.

Theorem check_under_spec : forall refuse, check_under_at refuse.
Proof.
  intros refuse ds L G H pc pl pa b c pd depth P e N n.
  apply (under_every refuse (S (native_evid_size e))). lia.
Qed.
End Evidence.
