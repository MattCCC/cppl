(* Recursive argument orders for reflexivity. *)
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
Hypothesis normalize_ok : normalize_refines.
Let type_of_rule := rule type_of_ok.
Let describe_kind_rule := rule describe_kind_ok.
Let describe_in_context_rule := rule describe_in_context_ok.
Let normalize_rule := rule normalize_ok.
Let validate_ok := validate_spec type_of_ok describe_kind_ok.
#[local] Hint Resolve type_of_rule describe_kind_rule describe_in_context_rule normalize_rule is_supported_type_spec : kernel_specs.
#[local] Hint Resolve box_get_rooted box_star_rooted | 0 : kernel_specs.
#[local] Hint Extern 1 (locals_at _ _ _) => eapply locals_here; [lookup_tac | assumption | assumption] : kernel_specs.
#[local] Hint Extern 1 (context_at _ _ _) => split; [eassumption | eexists; gives_tac] : kernel_specs.
#[local] Hint Extern 1 (limits_at _ _ _) => split; [eassumption | gives_tac] : kernel_specs.

#[local] Hint Extern 3 (fits_term (native_of_term _)) => apply term_fits_iff;
  first [ assumption | match goal with R : term_fits _ /\ _ |- _ => exact (proj1 R) end
        | match goal with F : prop_fits _ |- _ => let F' := fresh "F" in pose proof F as F'; cbn [prop_fits] in F'; tauto end ] : kernel_specs.
(* A part of an object of the current frame. *)
Ltac part_here :=
  lazymatch goal with |- wp (part (at_cell ?a) ?st) _ _ (State ?Mem _) =>
    let q := fresh "q" in let F := fresh "F" in let R := fresh "R" in
    eapply (wp_part Mem (at_cell a) st); [fetch_tac | apply extends_refl | reflexivity | intros q F R; cbv beta iota] end.
Lemma routed_frame_refl : forall pick refuse child float_target int_target traversal, frame_case (routed_frame refuse pick child float_target int_target traversal) NERefl.
Proof using type_of_ok describe_kind_ok describe_in_context_ok normalize_ok.
  intros pick refuse child float_target int_target traversal. under_prefix. all: udrive (I) validate_ok ds L H pl pa.
  all: repeat (part_here; udrive (I) validate_ok ds L H pl pa).
  use_decisions. destruct Ra as [_ Ea]. destruct Ra0 as [_ Ea0].
  close_framed; left; split; [eexists; reflexivity|]; eexists; split; [reflexivity|].
  exists 0; intros l' _; cbn [chk]. unfold normal_of. rewrite <- Ea, <- Ea0. apply term_eqb_refl.
Qed.

Lemma open_frame_refl : forall pick refuse child float_target int_target, frame_case (open_frame refuse pick child float_target int_target) NERefl.
Proof using type_of_ok describe_kind_ok describe_in_context_ok normalize_ok.
  intros pick refuse child float_target int_target. rewrite <- recover_open_frame. apply routed_frame_refl.
Qed.

Lemma frame_refl : forall pick refuse child, frame_case (check_frame refuse pick child) NERefl.
Proof using type_of_ok describe_kind_ok describe_in_context_ok normalize_ok.
  intros pick refuse child. rewrite <- recover_frame. apply open_frame_refl.
Qed.
End Cases.
