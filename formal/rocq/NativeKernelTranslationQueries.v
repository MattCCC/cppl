(* Connect the admission and conversion type queries to the same loop.
   Each choice can depend on the machine state at the actual call site. *)
From Stdlib Require Import String.
From CppL Require Import NativeCxxPlatform NativeCxxOperandSelection
  NativeKernelProgram NativeKernelInterface NativeKernelBuilderTargets
  NativeKernelBuilderQueries NativeKernelFactTargets NativeKernelLinearSystem
  NativeKernelLinearSystemRefuted NativeKernelLinearSystemMain
  NativeKernelCheckRefinement NativeKernelAdmissionQueries.
Local Open Scope string_scope.

Definition translated_fact E bounds conversions types :=
  proposition_call (fact_code E (evaluate_term (builder_for E bounds conversions types))
    (kernel E (linear_function "Builder::truth" 0))).

Definition translated_refutation E bounds conversions types :=
  proposition_call (refuted_code E (evaluate_term (builder_for E bounds conversions types))
    (kernel E (linear_function "Builder::truth" 0))).

Definition selected_translation E admission bounds conversions types :=
  translation_dispatch E (admission_call E admission)
    (translated_fact E bounds conversions types)
    (translated_refutation E bounds conversions types).

Theorem queried_translation : forall admission bounds conversions types,
  translation_with (fun E => admission_call E admission)
    (fun E => translated_fact E bounds conversions types)
    (fun E => translated_refutation E bounds conversions types).
Proof.
  intros admission bounds conversions types. apply translation_from_calls.
  - apply selected_admission.
  - intros ds L G E. exact (fact_from_calls ds L G E normalizer _ _
      (recursive_values ds L G E bounds conversions types) (truth_holds ds L G E)).
  - intros ds L G E. exact (refuted_from_calls ds L G E normalizer _ _
      (recursive_values ds L G E bounds conversions types) (truth_holds ds L G E)).
Qed.
