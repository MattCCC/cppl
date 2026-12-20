(* Route both sides of reflexivity through a chosen normalizer.
   The recursive child, table and traversal calls are left intact. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Typing Checker Certificate Linear Normalize CheckedSubstitution
  NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger NativeCxxMachine NativeCxxSemantics
  NativeCxxLogic NativeCxxFrames NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelValues
  NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelBoxes NativeKernelInterface NativeKernelSubstitution
  NativeKernelTerms NativeKernelDescriptions NativeKernelPropositions
  NativeKernelEvidence NativeTypeAdmission NativeKernelChecker NativeKernelSizes Derived FloatFacts IntFacts NativeKernelUnder
  NativeCxxPlatform NativeCxxOperands NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandProducts
  NativeCxxOperandSelection NativeKernelGuardSelection NativeKernelGuardProducts NativeKernelRecursiveFrame NativeKernelChildCases
  NativeKernelFrameCalls NativeKernelFrameWalks NativeKernelChildDrive
  NativeKernelNormalizerTargets NativeKernelNormalizerWrapper.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope nat_scope.
Local Open Scope exec_scope.
Local Open Scope list_scope.

Definition equality_frame (E : platform) (pick : selection)
    (child fp ip : normalizer) (order : option selection) : normalizer -> normalizer :=
  ltac:(let src := eval lazy beta iota zeta delta [routed_frame routed_calls] in
          (routed_frame E pick child fp ip order) in
        let target := constr:(kernel E normalize_public) in
        let lifted := eval pattern target in src in
        lazymatch lifted with ?f _ => exact f end).

Lemma original_equality_frame : forall E pick child fp ip order,
  equality_frame E pick child fp ip order (kernel E normalize_public) =
  routed_frame E pick child fp ip order.
Proof. reflexivity. Qed.

Ltac enter_equality_frame :=
  lazymatch goal with
  | |- wp (equality_frame ?E ?pick ?child ?fp ?ip ?order ?normalize ?args) ?Q ?X ?s =>
      let body := eval lazy beta iota zeta delta [equality_frame] in
        (equality_frame E pick child fp ip order normalize args) in
      lazymatch body with context [normalize _] => change (wp body Q X s) end
  end.

Ltac normalization_action :=
  lazymatch goal with
  | H : normalization_api ?run |- wp (?run ?E ?args) _ _ _ =>
      eapply wp_pure;
      [eapply H; solve [eauto with kernel_specs]
      |result_tac; shapes |cbv beta; intros]
  end.

Ltac equality_go :=
  repeat (repeat (first [normalization_action | routed_step | fstep]);
    try (split_if; try (exfalso; congruence))).

#[local] Ltac enter_seven ::= enter_equality_frame.
#[local] Ltac fgo ::= equality_go.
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
Variable normalize : platform -> normalizer.
Hypothesis normalize_ok : normalization_api normalize.
Let type_of_rule := rule type_of_ok.
Let describe_kind_rule := rule describe_kind_ok.
Let describe_in_context_rule := rule describe_in_context_ok.
Let validate_ok := validate_spec type_of_ok describe_kind_ok.
#[local] Hint Resolve type_of_rule describe_kind_rule describe_in_context_rule is_supported_type_spec : kernel_specs.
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
Theorem equality_frame_refl : forall pick refuse child float_target int_target traversal,
  frame_case (equality_frame refuse pick child float_target int_target traversal (normalize refuse)) NERefl.
Proof using type_of_ok describe_kind_ok describe_in_context_ok normalize_ok.
  intros pick refuse child float_target int_target traversal. under_prefix. all: udrive (I) validate_ok ds L H pl pa.
  all: repeat (part_here; udrive (I) validate_ok ds L H pl pa).
  use_decisions. destruct Ra as [_ Ea]. destruct Ra0 as [_ Ea0].
  close_framed; left; split; [eexists; reflexivity|]; eexists; split; [reflexivity|].
  exists 0; intros l' _; cbn [chk]. unfold normal_of. rewrite <- Ea, <- Ea0. apply term_eqb_refl.
Qed.

End Cases.
