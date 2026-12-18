(* Select orders at each recursive call and in all table computations
   reached from that frame. No frame is executable at height zero. *)
From Stdlib Require Import List ZArith Bool Arith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxPlatform NativeCxxValue NativeCxxMachine NativeCxxLogic NativeKernelObjects
  NativeKernelInterface NativeKernelChecker NativeKernelEvidence NativeKernelUnder
  NativeCxxOperandSelection NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelRecursiveReflexivity NativeKernelRecursiveGeneralization NativeKernelRecursiveUniversal
  NativeKernelRecursiveHypothesis NativeKernelRecursiveDischarge NativeKernelRecursiveImplication
  NativeKernelRecursiveTransport NativeKernelRecursiveCond NativeKernelRecursiveLin
  NativeKernelRecursiveIntroductions NativeKernelRecursiveEliminations NativeKernelRecursiveDisjunction
  NativeKernelRecursiveOrE NativeKernelRecursiveFalsity NativeKernelRecursiveInduction
  NativeKernelRecursiveWitness NativeKernelRecursiveExistential
  NativeKernelFrameCalls NativeKernelNestedResults NativeKernelNestedFrame.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint nested_frames (E : platform) (pick tables : selection) (height : nat)
    : list rv -> exec rv :=
  match height with
  | 0 => fun _ => diverge
  | S remaining =>
      open_frame E pick (nested_frames E pick tables remaining)
        (nested_float_call E tables) (nested_int_call E tables)
  end.

Example no_nested_frame : forall E pick tables args s Q X,
  ~ wp (nested_frames E pick tables 0 args) Q X s.
Proof. intros. exact (no_frame E pick args s Q X). Qed.

Section Evidence.
Hypothesis type_of_ok : type_of_refines.
Hypothesis normalize_ok : normalize_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis describe_in_context_ok : describe_in_context_refines.
Hypothesis arithmetic_system_ok : arithmetic_system_refines.
Hypothesis refutes_ok : refutes_refines.

(* One case, from the cases of smaller evidence. *)
Lemma nested_next : forall pick tables E child j, child_cases child j ->
  forall e, native_evid_size e <= j ->
    frame_case (open_frame E pick child (nested_float_call E tables) (nested_int_call E tables)) e.
Proof.
  intros pick tables E child j IH e Z. destruct e.
  - apply open_frame_refl; assumption.
  - eapply open_frame_all_intro; eassumption.
  - eapply open_frame_all_elim; eassumption.
  - apply open_frame_hyp; assumption.
  - eapply open_frame_imp_intro; eassumption.
  - eapply open_frame_imp_elim; eassumption.
  - eapply open_frame_equality_elim; eassumption.
  - eapply open_frame_cond; eassumption.
  - eapply open_frame_lin; eassumption.
  - eapply open_frame_and_intro; eassumption.
  - eapply open_frame_and_elim; eassumption.
  - eapply open_frame_or_intro; eassumption.
  - eapply open_frame_or_elim; eassumption.
  - eapply open_frame_false_elim; eassumption.
  - eapply open_frame_induction; eassumption.
  - eapply open_frame_exists_intro; eassumption.
  - eapply open_frame_exists_elim; eassumption.
  - apply nested_case_float; assumption.
  - apply nested_case_int; assumption.
Qed.

Theorem every_nested_frame : forall E pick tables height,
  child_cases (nested_frames E pick tables height) height.
Proof.
  intros E pick tables height. induction height as [|height IH]; intros e Size; [lia|].
  exact (nested_next pick tables E _ height IH e ltac:(lia)).
Qed.
End Evidence.
