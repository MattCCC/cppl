(* Recursive argument orders for conjunction introduction. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelChildDrive.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

#[local] Ltac enter_seven ::= enter_routed_frame.
#[local] Ltac fgo ::= routed_go.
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

Lemma routed_frame_and_intro : forall pick refuse child float_target int_target traversal j, child_cases child j ->
  forall e1 e2, native_evid_size (NEAndI e1 e2) <= j -> frame_case (routed_frame refuse pick child float_target int_target traversal) (NEAndI e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal j IH e1 e2 Z. under_prefix.
  destruct P as [T x y | T Q | T Q | Q1 Q2 | Q1 Q2 | Q1 Q2 |]; known_members.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
Qed.

Lemma open_frame_and_intro : forall pick refuse child float_target int_target j, child_cases child j ->
  forall e1 e2, native_evid_size (NEAndI e1 e2) <= j -> frame_case (open_frame refuse pick child float_target int_target) (NEAndI e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target. rewrite <- recover_open_frame. apply routed_frame_and_intro.
Qed.

Lemma frame_and_intro : forall pick refuse child j, child_cases child j ->
  forall e1 e2, native_evid_size (NEAndI e1 e2) <= j -> frame_case (check_frame refuse pick child) (NEAndI e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child. rewrite <- recover_frame. apply open_frame_and_intro.
Qed.
End Cases.
