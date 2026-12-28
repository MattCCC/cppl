From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelChildDrive NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelTableFrame NativeKernelNestedResults.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Ltac nested_target :=
  lazymatch goal with
  | |- wp (nested_float_call _ _ _) _ _ _ => table_values;
      eapply wp_pure;
      [solve [eauto using nested_float_result, nested_float_missing with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  | |- wp (nested_int_call _ _ _) _ _ _ => table_values;
      eapply wp_pure;
      [solve [eauto using nested_int_result, nested_int_missing with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  end.

Ltac nested_go :=
  repeat (repeat (first [nested_target | table_call_step | routed_step | fstep]);
          try (split_if; try (exfalso; congruence))).

#[local] Ltac enter_seven ::= enter_routed_frame.
#[local] Ltac fgo ::= nested_go.
#[local] Ltac under_ih IH ds L pl pa ::= child_ih IH ds L pl pa.
#[local] Ltac advance_under IH VIH ds L H pl pa next_case ::=
  advance_frame IH VIH ds L H pl pa next_case.
#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.

Section Cases.
Hypothesis type_of_ok : type_of_refines.
Hypothesis describe_kind_ok : describe_kind_refines.
Hypothesis describe_in_context_ok : describe_in_context_refines.
Let type_of_rule := rule type_of_ok.
Let describe_kind_rule := rule describe_kind_ok.
Let describe_in_context_rule := rule describe_in_context_ok.
Let validate_ok := validate_spec type_of_ok describe_kind_ok.
#[local] Hint Resolve type_of_rule describe_kind_rule describe_in_context_rule is_supported_type_spec : kernel_specs.
#[local] Hint Resolve box_get_rooted box_star_rooted | 0 : kernel_specs.
#[local] Hint Extern 1 (locals_at _ _ _) => eapply locals_here; [lookup_tac | assumption | assumption] : kernel_specs.
#[local] Hint Extern 1 (context_at _ _ _) => split; [eassumption | eexists; gives_tac] : kernel_specs.
#[local] Hint Extern 1 (limits_at _ _ _) => split; [eassumption | gives_tac] : kernel_specs.

Lemma routed_case_float : forall pick refuse tables child traversal k ts,
  frame_case (routed_frame refuse pick child (nested_float_call refuse tables) (nested_int_call refuse tables) traversal) (NEFloat k ts).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse tables child traversal k ts.
  destruct (collect (map type_of_native ts)) as [us|] eqn:Ets; [rewrite <- (decoded_types _ _ Ets) in *|].
  all: under_prefix.
  all: udrive (I) validate_ok ds L H pl pa.
Qed.

Lemma nested_case_float : forall pick refuse tables child k ts,
  frame_case (open_frame refuse pick child (nested_float_call refuse tables) (nested_int_call refuse tables)) (NEFloat k ts).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse tables child. rewrite <- recover_open_frame. apply routed_case_float.
Qed.

Lemma routed_case_int : forall pick refuse tables child traversal k ts,
  frame_case (routed_frame refuse pick child (nested_float_call refuse tables) (nested_int_call refuse tables) traversal) (NEInt k ts).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse tables child traversal k ts.
  destruct (collect (map type_of_native ts)) as [us|] eqn:Ets; [rewrite <- (decoded_types _ _ Ets) in *|].
  all: under_prefix.
  all: udrive (I) validate_ok ds L H pl pa.
Qed.

Lemma nested_case_int : forall pick refuse tables child k ts,
  frame_case (open_frame refuse pick child (nested_float_call refuse tables) (nested_int_call refuse tables)) (NEInt k ts).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse tables child. rewrite <- recover_open_frame. apply routed_case_int.
Qed.
End Cases.
