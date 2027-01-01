(* check_under on disjunction elimination, from check.cpp. *)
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

Lemma checked_or_elim : forall refuse child external j, child_cases child j ->
  forall D e e1 e2, native_evid_size (NEOrE D e e1 e2) <= j -> frame_case (checking_body refuse child external) (NEOrE D e e1 e2).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros refuse child external j IH D e e1 e2 Z. under_prefix.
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

Lemma under_or_elim : forall refuse j, under_below refuse j ->
  forall D e e1 e2, native_evid_size (NEOrE D e e1 e2) <= j -> under_case refuse (NEOrE D e e1 e2).
Proof.
  intros refuse j IH D e e1 e2 Z.
  exact (direct_case refuse _ (checked_or_elim refuse _ _ j (direct_children _ _ IH) D e e1 e2 Z)).
Qed.
End Cases.
