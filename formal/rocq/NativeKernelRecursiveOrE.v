(* Recursive argument orders for disjunction elimination. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelChildDrive NativeKernelBranchOrder NativeKernelEvidenceQueries NativeKernelQueryFrame.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

#[local] Opaque validation_target.
#[local] Ltac enter_seven ::= enter_query_frame.
#[local] Ltac validate_ih IH ds L H pl pa ::= query_ih IH ds L H pl pa.
#[local] Ltac fgo ::= branch_go.
#[local] Ltac under_ih IH ds L pl pa ::= child_ih IH ds L pl pa.
#[local] Ltac advance_under IH VIH ds L H pl pa next_case ::=
  advance_queries IH VIH ds L H pl pa next_case.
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

Lemma query_case_or_elim : forall pick refuse child float_target int_target traversal orders queries j, child_cases child j ->
  forall D e e1 e2, native_evid_size (NEOrE D e e1 e2) <= j -> frame_case (query_frame refuse pick child float_target int_target traversal orders queries) (NEOrE D e e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal orders queries j IH D e e1 e2 Z. under_prefix.
  (* Release each completed branch before entering the next recursive check. *)
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  Optimize Heap.
  all: fgo; try solve [close_disturbed | close_rejected | use_decisions; close_passed]. Optimize Proof.
  (* The right case is a tail call. Its result leaves the checker without
     another operand read, so only rewrite the two restored frames. *)
  all: under_ih IH ds L pl pa;
    [ fstep; rewrite ?update_cons by lia;
      rewrite ?update_frames, ?update_frames_premises, ?update_frames_locals, ?update_update by congruence
    | exc_tac ].
  all: lazymatch goal with V : checked_under _ _ _ _ _ _ ?r |- _ =>
    destruct V as [[[? ?] (? & ? & ?)] | (? & ? & ?)]; subst r end.
  Optimize Proof.
  Optimize Heap.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
Qed.

Lemma routed_frame_or_elim : forall pick refuse child float_target int_target traversal j, child_cases child j ->
  forall D e e1 e2, native_evid_size (NEOrE D e e1 e2) <= j -> frame_case (routed_frame refuse pick child float_target int_target traversal) (NEOrE D e e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal.
  rewrite <- original_branch.
  rewrite <- original_query_frame. apply query_case_or_elim.
Qed.

Lemma open_frame_or_elim : forall pick refuse child float_target int_target j, child_cases child j ->
  forall D e e1 e2, native_evid_size (NEOrE D e e1 e2) <= j -> frame_case (open_frame refuse pick child float_target int_target) (NEOrE D e e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target. rewrite <- recover_open_frame. apply routed_frame_or_elim.
Qed.

Lemma frame_or_elim : forall pick refuse child j, child_cases child j ->
  forall D e e1 e2, native_evid_size (NEOrE D e e1 e2) <= j -> frame_case (check_frame refuse pick child) (NEOrE D e e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child. rewrite <- recover_frame. apply open_frame_or_elim.
Qed.
End Cases.
