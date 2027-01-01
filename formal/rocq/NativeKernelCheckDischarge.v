(* check_under on implication introduction, from check.cpp. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.
(* lia without what it would only walk through: the continuations of the code,
   and the disequalities, on each of which it splits. Only a disequality can
   follow from another one. *)
#[local] Ltac lia ::=
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker.
#[local] Unset Lia Cache.

From CppL Require Import NativeKernelCheckTargets NativeKernelChildCases NativeKernelChildDrive.

#[local] Ltac enter_seven ::= enter_checked.
#[local] Ltac under_ih IH ds L pl pa ::= child_ih IH ds L pl pa.
#[local] Ltac advance_under IH VIH ds L H pl pa next_case ::=
  advance_frame IH VIH ds L H pl pa next_case.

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

Lemma checked_imp_intro : forall refuse child external j, child_cases child j ->
  forall A e1, native_evid_size (NEImpI A e1) <= j -> frame_case (checking_body refuse child external) (NEImpI A e1).
Proof.
  intros refuse child external j IH A e1 Z. under_prefix.
  destruct P as [T0 x y | T0 Q | T0 Q | Q1 Q2 | Q1 Q2 | Q1 Q2 |]; known_members.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  1: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
Qed.

Lemma under_imp_intro : forall refuse j, under_below refuse j ->
  forall A e1, native_evid_size (NEImpI A e1) <= j -> under_case refuse (NEImpI A e1).
Proof.
  intros refuse j IH A e1 Z.
  exact (direct_case refuse _ (checked_imp_intro refuse _ _ j (direct_children _ _ IH) A e1 Z)).
Qed.
End Cases.
