(* Parameterize the three calls made by normalize_impl. The
   interpreter continues to handle all other calls and all lifetime
   operations. The two contracts share the original depth bounds. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Normalize NativeTypeAdmission NativeExecution NativeCxxSyntax NativeCxxParser
  NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxFrames NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes
  NativeKernelInterface NativeKernelTerms NativeKernelDescriptions NativeKernelSubstitution NativeKernelContext
  NativeKernelPrimitiveTypes NativeKernelSizes NativeKernelNormalizationSubstitute
  NativeCxxPlatform NativeKernelNormalizationLeaves NativeKernelComparisonMoves
  NativeKernelExchangeOrder NativeKernelFloatSchedule.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Abbreviation normalize_id := ltac:(function_number "kernel/src/context.cpp"
  "normalize_impl" 0) (only parsing).
Abbreviation int_normal_id := ltac:(function_number "kernel/src/arithmetic.cpp"
  "normalize_primitive" 0) (only parsing).

Definition normalizer := list rv -> exec rv.
Definition dispatch := platform -> positive -> normalizer.

Definition normalizer_at (E : platform) : normalizer -> nat -> term -> Prop :=
  ltac:(let goal := eval unfold norm_below in (norm_below E) in
        let lifted := eval pattern (kernel E normalize_id) in goal in
        lazymatch lifted with ?family _ => exact family end).

Definition normalizer_code (E : platform) :
    normalizer -> normalizer -> normalizer -> rv -> rv -> rv -> rv -> rv -> exec rv :=
  ltac:(let src := constr:(fun a b c d e =>
          kernel_body E (kernel E) normalize_id [a;b;c;d;e]) in
        let body := eval residual in src in
        let lifted := eval pattern (kernel E normalize_id),
          (kernel E int_normal_id), (kernel E primitive_float) in body in
        lazymatch lifted with ?f _ _ _ => exact f end).

Definition normalizer_step E child (ints floats : dispatch) : normalizer :=
  fun args => match args with
  | [a;b;c;d;e] => normalizer_code E child (ints E int_normal_id) (floats E primitive_float) a b c d e
  | _ => undefined
  end.

Theorem normalize_body_source : forall E a b c d e,
  normalizer_step E (kernel E normalize_id) kernel kernel [a;b;c;d;e] =
  kernel_body E (kernel E) normalize_id [a;b;c;d;e].
Proof. reflexivity. Qed.

Theorem original_depth : forall E j t,
  normalizer_at E (kernel E normalize_id) j t = norm_below E j t.
Proof. reflexivity. Qed.

Lemma normalize_wrong_arity : forall E child ints floats args,
  List.length args <> 5 -> normalizer_step E child ints floats args = undefined.
Proof.
  intros * Count. destruct args as [|a [|b [|c [|d [|e [|u args]]]]]]; try reflexivity. contradiction.
Qed.

Definition normalizes_below E child j := forall t, normalizer_at E child j t.

Lemma empty_budget : forall E child, normalizes_below E child 0.
Proof.
  intros E child t pa pb pc q l z ds r L st M n B Fa Hds Fb Ht Fc HL HD Hdk Lq Hst Ra Rb Rc Hj.
  lia.
Qed.
