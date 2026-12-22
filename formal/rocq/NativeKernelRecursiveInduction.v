(* Recursive argument orders for induction. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelChildDrive NativeKernelMotiveInput NativeKernelBranchOrder NativeKernelCheckInduction.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

#[local] Opaque premise_target motive_target.
#[local] Ltac enter_seven ::= enter_branch.
#[local] Ltac fgo ::=
  repeat (repeat (first [branch_step | fstep | lazymatch goal with |- wp (_ (spent _)) _ _ _ => progress cbn [spent] end]);
    try (split_if; try (exfalso; congruence))).
#[local] Ltac under_ih IH ds L pl pa ::= child_ih IH ds L pl pa.
#[local] Ltac advance_under IH VIH ds L H pl pa next_case ::=
  advance_frame IH VIH ds L H pl pa next_case.
(* lia without what it would only walk through: the continuations of the code,
   and the disequalities, on each of which it splits. Only a disequality can
   follow from another one. *)
#[local] Ltac lia ::=
  first [frame_order |
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker].
#[local] Unset Lia Cache.

#[local] Set Default Proof Using "All".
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

#[local] Hint Resolve integer_type_rooted | 0 : kernel_specs.

#[local] Hint Extern 1 (int_ok _ = true /\ _ \/ _) => eapply induction_kinds; eassumption : kernel_specs.
Ltac close_induction :=
  use_decisions; close_framed; left; split; [eexists; reflexivity|]; eexists; split;
  [ cbn [evid_of_native]; rewrite ?type_of_encoded;
    repeat match goal with E : evid_of_native ?X = Some _ |- context [evid_of_native ?X] => rewrite E end; reflexivity
  | open_checks; let s := bound_of_checks in exists s; let l' := fresh "l" in let Hl := fresh "Hl" in intros l' Hl;
    match goal with R : induction_body _ _ _ = Some _ |- _ => eapply (induction_checks type_of_ok describe_kind_ok describe_in_context_ok _ _ _ _ _ _ _ _ _ _ _ R) end;
    match goal with K : forall l, _ -> chk _ _ _ _ _ _ _ ?e = true |- chk _ _ _ _ _ _ _ ?e = true => apply K; lia end ].
Lemma branch_case_induction : forall pick refuse child float_target int_target traversal orders j, child_cases child j ->
  forall T0 e1 e2, native_evid_size (NEInd T0 e1 e2) <= j -> frame_case (branch_frame refuse pick child float_target int_target traversal orders) (NEInd T0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal orders j IH T0 e1 e2 Z. under_prefix.
  destruct P as [T x y | T Q | T Q | Q1 Q2 | Q1 Q2 | Q1 Q2 |]; known_members.
  2: destruct T.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  all: under_step IH validate_ok ds L H pl pa. Optimize Proof.
  Optimize Heap.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  all: close_induction.
Qed.

Lemma routed_frame_induction : forall pick refuse child float_target int_target traversal j, child_cases child j ->
  forall T0 e1 e2, native_evid_size (NEInd T0 e1 e2) <= j -> frame_case (routed_frame refuse pick child float_target int_target traversal) (NEInd T0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal.
  rewrite <- original_branch. apply branch_case_induction.
Qed.

Lemma open_frame_induction : forall pick refuse child float_target int_target j, child_cases child j ->
  forall T0 e1 e2, native_evid_size (NEInd T0 e1 e2) <= j -> frame_case (open_frame refuse pick child float_target int_target) (NEInd T0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target. rewrite <- recover_open_frame. apply routed_frame_induction.
Qed.

Lemma frame_induction : forall pick refuse child j, child_cases child j ->
  forall T0 e1 e2, native_evid_size (NEInd T0 e1 e2) <= j -> frame_case (check_frame refuse pick child) (NEInd T0 e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child. rewrite <- recover_frame. apply open_frame_induction.
Qed.
End Cases.
