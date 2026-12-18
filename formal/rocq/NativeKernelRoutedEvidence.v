(* The third selector follows the checker's direct calls to the two
   proposition traversals into their term and proposition children. *)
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
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelNestedResults NativeKernelNestedFrame.
Import ListNotations.
Local Open Scope nat_scope.

Fixpoint routed_frames (E : platform) (pick tables traversal : selection) (height : nat)
    : list rv -> exec rv :=
  match height with
  | 0 => fun _ => diverge
  | S remaining =>
      routed_frame E pick (routed_frames E pick tables traversal remaining)
        (nested_float_call E tables) (nested_int_call E tables) (Some traversal)
  end.

Example no_routed_frame : forall E pick tables traversal args s Q X,
  ~ wp (routed_frames E pick tables traversal 0 args) Q X s.
Proof. intros. exact (no_frame E pick args s Q X). Qed.

Section Evidence.
Hypothesis type_of_ok : type_of_refines.
Hypothesis normalize_ok : normalize_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis describe_in_context_ok : describe_in_context_refines.
Hypothesis arithmetic_system_ok : arithmetic_system_refines.
Hypothesis refutes_ok : refutes_refines.

(* One case, from the cases of smaller evidence. *)
Lemma routed_next : forall pick tables traversal E child j, child_cases child j ->
  forall e, native_evid_size e <= j ->
    frame_case (routed_frame E pick child (nested_float_call E tables) (nested_int_call E tables) (Some traversal)) e.
Proof.
  intros pick tables traversal E child j IH e Z. destruct e.
  - apply routed_frame_refl; assumption.
  - eapply routed_frame_all_intro; eassumption.
  - eapply routed_frame_all_elim; eassumption.
  - apply routed_frame_hyp; assumption.
  - eapply routed_frame_imp_intro; eassumption.
  - eapply routed_frame_imp_elim; eassumption.
  - eapply routed_frame_equality_elim; eassumption.
  - eapply routed_frame_cond; eassumption.
  - eapply routed_frame_lin; eassumption.
  - eapply routed_frame_and_intro; eassumption.
  - eapply routed_frame_and_elim; eassumption.
  - eapply routed_frame_or_intro; eassumption.
  - eapply routed_frame_or_elim; eassumption.
  - eapply routed_frame_false_elim; eassumption.
  - eapply routed_frame_induction; eassumption.
  - eapply routed_frame_exists_intro; eassumption.
  - eapply routed_frame_exists_elim; eassumption.
  - apply routed_case_float; assumption.
  - apply routed_case_int; assumption.
Qed.

Theorem every_routed_frame : forall E pick tables traversal height,
  child_cases (routed_frames E pick tables traversal height) height.
Proof.
  intros E pick tables traversal height. induction height as [|height IH]; intros e Size; [lia|].
  exact (routed_next pick tables traversal E _ height IH e ltac:(lia)).
Qed.
End Evidence.
