(* Recursive argument orders for an existential witness. *)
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

#[local] Opaque walk_target type_target.
#[local] Opaque validation_target.
#[local] Ltac enter_seven ::= enter_query_frame.
#[local] Ltac validate_ih IH ds L H pl pa ::= query_ih IH ds L H pl pa.
#[local] Ltac fgo ::=
  repeat (repeat (first [branch_step | fstep | lazymatch goal with |- wp (_ (spent _)) _ _ _ => progress cbn [spent] end]);
    try (split_if; try (exfalso; congruence))).
#[local] Ltac under_ih IH ds L pl pa ::= child_ih IH ds L pl pa.
#[local] Ltac advance_under IH VIH ds L H pl pa next_case ::=
  advance_queries IH VIH ds L H pl pa next_case.
#[local] Ltac lia ::=
  first [frame_order |
  lazymatch goal with
  | |- ~ _ => first [assumption | apply not_eq_sym; assumption | idtac]
  | |- _ => idtac
  end;
  repeat match goal with X : forall _ _, _ -> ?K _ _ |- _ => clear X | X : ~ _ |- _ => clear X end; Zify.zify; xlia zchecker].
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

(* The proposition the rule builds from the evidence, read back as an encoding. *)
Ltac fold_built T A :=
  repeat match goal with |- context [VObj ?c [(?f, enc_prop_node A)]] => change (VObj c [(f, enc_prop_node A)]) with (enc_prop A) end;
  repeat match goal with |- context [VObj ?c [(?f, enc_type_node T)]] => change (VObj c [(f, enc_type_node T)]) with (enc_type T) end;
  match goal with |- context [VObj ?c [(?f, VAlt ?i (VObj ?d [(?g, enc_type T); (?h, ?bx)]))]] =>
    change (VObj c [(f, VAlt i (VObj d [(g, enc_type T); (h, bx)]))]) with (enc_prop (NEx T A)) end.
(* The restated existential equals the goal, which decodes its parts. *)
Ltac restated_exists :=
  use_decisions;
  match goal with E : NEx _ _ = native_of_prop ?P |- _ =>
    destruct P; cbn [native_of_prop] in E; try discriminate E; injection E; intros; subst
  end; use_decodes.
#[local] Hint Extern 2 (fits_prop (NEx _ _)) => cbn [fits_prop]; split; first [assumption | fits_tac] : comparisons kernel_specs.
#[local] Hint Resolve ty_compares_any : comparisons.
Lemma query_case_exists_intro : forall pick refuse child float_target int_target traversal orders queries j, child_cases child j ->
  forall T t A e1, native_evid_size (NEExI T t A e1) <= j -> frame_case (query_frame refuse pick child float_target int_target traversal orders queries) (NEExI T t A e1).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal orders queries j IH T t A e1 Z. under_prefix.
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  all: fold_built T A; udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  all: restated_exists; udrive IH validate_ok ds L H pl pa. Optimize Proof. Optimize Heap.
  all: eapply wp_part_at; [cbn [memory root at_cell]; lookup_tac | reflexivity |].
  all: udrive IH validate_ok ds L H pl pa. Optimize Proof.
  use_decisions; repeat match goal with E : encode_native_type _ = encode_native_type _ |- _ => apply native_ty_injective in E; subst end.
  repeat match goal with E : prop_of_native (NEx (encode_native_type ?T) (native_of_prop ?B)) = Some _ |- _ =>
    change (NEx (encode_native_type T) (native_of_prop B)) with (native_of_prop (PEx T B)) in E;
    rewrite prop_of_encoded in E; injection E; intros; subst end.
  close_passed.
Qed.

Lemma branch_case_exists_intro : forall pick refuse child float_target int_target traversal orders j, child_cases child j ->
  forall T t A e1, native_evid_size (NEExI T t A e1) <= j -> frame_case (branch_frame refuse pick child float_target int_target traversal orders) (NEExI T t A e1).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal orders.
  rewrite <- original_query_frame. apply query_case_exists_intro.
Qed.

Lemma routed_frame_exists_intro : forall pick refuse child float_target int_target traversal j, child_cases child j ->
  forall T t A e1, native_evid_size (NEExI T t A e1) <= j -> frame_case (routed_frame refuse pick child float_target int_target traversal) (NEExI T t A e1).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target traversal.
  rewrite <- original_branch. apply branch_case_exists_intro.
Qed.

Lemma open_frame_exists_intro : forall pick refuse child float_target int_target j, child_cases child j ->
  forall T t A e1, native_evid_size (NEExI T t A e1) <= j -> frame_case (open_frame refuse pick child float_target int_target) (NEExI T t A e1).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child float_target int_target. rewrite <- recover_open_frame. apply routed_frame_exists_intro.
Qed.

Lemma frame_exists_intro : forall pick refuse child j, child_cases child j ->
  forall T t A e1, native_evid_size (NEExI T t A e1) <= j -> frame_case (check_frame refuse pick child) (NEExI T t A e1).
Proof using type_of_ok describe_kind_ok describe_in_context_ok.
  intros pick refuse child. rewrite <- recover_frame. apply open_frame_exists_intro.
Qed.
End Cases.
