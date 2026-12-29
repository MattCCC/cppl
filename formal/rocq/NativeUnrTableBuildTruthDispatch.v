From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildFactReturn
  NativeUnrTableBuildEntry NativeUnrTableBuildRemainder NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.
From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTablePathGuard NativeUnrTablePathReturn.
From CppL Require NativeUnrBufferStack.
Local Abbreviation actual_plan i := (turn (actual i)).
From CppL Require Import NativeUnrTableBuildTruthTests NativeUnrTableBuildNormalCompare NativeUnrTableBuildFactCompare
  NativeUnrTableBuildNormalized NativeUnrTableBuildDiffer NativeUnrTableBuildQuotient
  NativeUnrTableTree NativeUnrTablePathEqualityCall.
From CppL Require NativeKernelLiteral.
From CppL Require Import NativeUnrTableBuildTruthCall NativeUnrTableRegistrationConstrain.
From CppL Require NativeKernelCheckRefinement NativeKernelSizes.
Local Opaque NativeCxxInteger.convert.
From CppL Require Import NativeUnrTableBuildTruthEntry NativeUnrTableIndexGuard NativeUnrTableBuildBoundsReturn.

From CppL Require Import NativeUnrTableBuildTruthNegation.
From CppL Require NativeKernelTerms NativeKernelLogic.
Definition comparison_id : positive := ltac:(NativeKernelLogic.function_number "kernel/src/term.cpp" "is_comparison" 0).
Definition fits_id : positive := ltac:(NativeKernelLogic.function_number "kernel/src/term.cpp" "is_representability" 0).
Definition encoded_op o := VEnum E_PrimOp (Z.of_nat (op_number o)).
Lemma comparison_result : forall E p o M n k K,
  fetch M p = Some (encoded_op o) ->
  passage E [] (Running (Invoke comparison_id [RLoc p] k) K (State M n))
    (Running (k (RVal (VBool (Linear.is_comparison o)))) K (State M (S n))).
Proof.
  intros * Get. unfold comparison_id. nested_call. expose_source.
  eapply pass_load;[exact Get|reflexivity|reflexivity|expose_source]. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  destruct o;expose_source.
  all: apply pass_leave;step_control;apply resting.
Qed.

Lemma fits_result : forall E p o M n k K,
  fetch M p = Some (encoded_op o) ->
  passage E [] (Running (Invoke fits_id [RLoc p] k) K (State M n))
    (Running (k (RVal (VBool (Linear.is_fits o)))) K (State M (S n))).
Proof.
  intros * Get. unfold fits_id. nested_call. expose_source.
  eapply pass_load;[exact Get|reflexivity|reflexivity|expose_source]. apply pass_begin. expose_source.
  eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  destruct o;expose_source.
  all: repeat lazymatch goal with |- passage _ _ (Running (Load _ _) _ _) _ =>
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source] end.
  all: apply pass_leave;step_control;apply resting.
Qed.

Definition comparison_code := Eval vm_compute in match prim_tail with SSeq _ rest => rest | _ => SSkip end.
Definition representable_code := Eval vm_compute in match comparison_code with SSeq _ rest => rest | _ => SSkip end.
Definition binary_code (representable : bool) := if representable then representable_code else comparison_code.
Definition is_selected (representable : bool) := if representable then Linear.is_fits else Linear.is_comparison.
Lemma test_binary : forall E a p cl M n h o w s ts K d representable,
  let b := primitive_pointer p cl in let N := primitive_heap M n h p cl in
  let code := binary_code representable in
  primitive_data a p cl M n h o w s ts -> fits_size (List.length ts) ->
  passage E [] (Running (rest_truth a p n code) K (State N d))
    (Running (branch_truth a p n code
      (is_selected representable o && Nat.eqb (List.length ts) 2)) K (State N (S d))).
Proof.
  intros E a p cl M n h o w s ts K d representable b N code Data Size. unfold primitive_data in Data. destruct Data as (At & Live & Prim & Flag & fields & Builder).
  assert (Op : fetch N (NativeCxxValue.member b F_op) = Some (encoded_op o)).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  assert (Args : fetch N (NativeCxxValue.member b F_arguments) = Some (VVec (RClass C_Term) (map enc_of_term ts))).
  { eapply NativeCxxLogic.fetch_member;[exact Prim|reflexivity]. }
  destruct (primitive_marks b) as (Plain & Vector & Field).
  assert (Eq : Z.eqb (Z.of_nat (List.length ts)) 2 = Nat.eqb (List.length ts) 2).
  { destruct (List.length ts) as [|[|[|m]]];try reflexivity. apply Z.eqb_neq. lia. }
  destruct representable;expose_source.
  all: eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: rewrite Plain;expose_source;
    do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
  1: eapply (passage_join E [] _ _ [] _ (fits_result E _ _ _ d _ K Op)).
  2: eapply (passage_join E [] _ _ [] _ (comparison_result E _ _ _ d _ K Op)).
  all: cbn [is_selected];expose_source.
  1: destruct (Linear.is_fits o);expose_source;[|apply resting].
  2: destruct (Linear.is_comparison o);expose_source;[|apply resting].
  all: rewrite Plain;expose_source;
    do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
  all: rewrite Vector;expose_source;
    eapply pass_inside_load;[exact Args|reflexivity|exact Field|expose_source].
  all: change (if (32 <=? 64)%Z then KU 64 else KI 32) with (KU 64);
    rewrite map_length,(size_converted _ Size),(NativeCxxInteger.convert_in_kind (KU 64) 2 eq_refl).
  all: rewrite Eq;destruct (Nat.eqb (List.length ts) 2);apply resting.
Qed.

Definition compares o (ts : list Syntax.term) := Linear.is_comparison o && Nat.eqb (List.length ts) 2.
Definition represents o (ts : list Syntax.term) := Linear.is_fits o && Nat.eqb (List.length ts) 2.
Definition selected_command a p n o ts :=
  if compares o ts then branch_truth a p n comparison_code true
  else branch_truth a p n representable_code (represents o ts).
Definition selected_clock n o ts :=
  let d := S (S (S (S (S n)))) in if compares o ts then d else S d.

Theorem select_truth : forall E a p cl M n h o w s ts k K,
  let N := primitive_heap M n h p cl in let J := prim_frames n k K in
  root p < n -> lookup (root p) M = Some cl -> current p cl = true ->
  fetch M p = Some (enc_of_term (Syntax.Prim o w s ts)) ->
  primitive_data a p cl M n h o w s ts -> fits_size (List.length ts) ->
  (Z.eqb (Z.of_nat (op_number o)) 7 && Nat.eqb (List.length ts) 1) = false ->
  passage E [] (Running (ask_truth a p h k) K (State M n))
    (Running (selected_command a p n o ts) J (State N (selected_clock n o ts))).
Proof.
  intros * Back Found Live Input Data Size Not.
  pose proof (prim_enter E a p k K M n _ h cl 3 (NativeKernelLinear.enc_prim o w s ts)
    Back Found Live Input (NativeKernelTrees.enc_term_prim _ _ _ _) eq_refl) as Start.
  pose proof (test_negation E a p cl M n h o w s ts k K Data Size) as First.
  rewrite Not in First.
  eapply (passage_join E [] _ _ [] _ Start).
  eapply (passage_join E [] _ _ [] _ First).
  pose proof (test_binary E a p cl M n h o w s ts J (S (S (S (S n)))) false Data Size) as Second.
  change (is_selected false) with Linear.is_comparison in Second. fold (compares o ts) in Second.
  unfold selected_command,selected_clock. destruct (compares o ts).
  - exact Second.
  - eapply (passage_join E [] _ _ [] _ Second).
    exact (test_binary E a p cl M n h o w s ts J (S (S (S (S (S n))))) true Data Size).
Qed.
