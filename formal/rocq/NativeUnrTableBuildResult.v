From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleTurn.
From CppL Require Import NativeUnrTableScaleText NativeUnrTableSubtractCopy NativeUnrTableSubtractInvocation.
From CppL Require NativeUnrTableRegistrationRange.
From CppL Require Import NativeUnrTableFinishText.
From CppL Require Import NativeUnrTableBuildText NativeUnrTableBuildOwner NativeUnrTableBuildInvocation
  NativeUnrTableBuildNegated NativeUnrTableQueries NativeUnrTableScaleInvocation NativeUnrTableFinishInvocation
  NativeUnrTableRegistrationOwnership NativeUnrTableSubtractRelease.
From CppL Require NativeKernelOrderedTableRemovePure NativeUnrTableRegistrationReads.
From CppL Require Import NativeUnrTableBuildEmpty.
From CppL Require Import NativeUnrTableBuildOperands.
From CppL Require NativeUnrTableEnds NativeUnrSpecialValues NativeKernelOrderedTableCopy.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Inductive operation_slot : Type :=
| OppositeSlot
| DifferenceSlot
| SumSlot (opposite : nat) (rs : list (nat * Z)) (z : Z)
| ProductSlot (vary : nat) (p : place).

Definition local_slots slot (M : list (nat * cell)) :=
  match slot with
  | OppositeSlot | DifferenceSlot => M
  | SumSlot n rs z => held_sub n rs z M
  | ProductSlot n p => varying_store n (Some p) M
  end.
Definition local_stack slot F :=
  match slot with
  | OppositeSlot | DifferenceSlot => F
  | SumSlot n _ _ | ProductSlot n _ => Automatic n :: F
  end.
Definition local_after slot env :=
  match slot with
  | OppositeSlot => opposite_cont env
  | DifferenceSlot => difference_cont env
  | SumSlot n _ _ => sum_cont env n
  | ProductSlot n _ => product_cont env n
  end.
Definition some_expression rs z := ub_success (VOpt (RClass C_Expression) (Some (enc_expression rs z))).
Definition ub_error E c msg :=
  match serve E c 0 [Text (String.length msg)] with
  | Some err => Thrown err
  | None =>
      Normal (RVal (VExp (ROpt (RClass C_Expression)) (RClass C_CoreError) false
        (NativeKernelSubtractDiagnostic.malformed msg)))
  end.

Lemma local_throw : forall E M l r lhs rhs x y slot c e ret K,
  let N := ub_store l r lhs rhs x y M in
  passage E [] (Unwound e (local_stack slot (ub_stack l r ret K)) (State (local_slots slot N) c))
    (ends ret K (State M c) (Thrown e)).
Proof.
  intros. destruct slot; cbn [local_slots local_stack]; repeat apply pass_drop.
  all:
    refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity].
Qed.

Lemma local_success : forall E M this prim l r lhs rhs x y slot c rs z ret K,
  let N := ub_store l r lhs rhs x y M in let env := rhs_env this prim l r in
  slot <> OppositeSlot ->
  passage E [] (Running (local_after slot env (successful rs z)) (local_stack slot (ub_stack l r ret K))
      (State (local_slots slot N) c))
    (ends ret K (State M (S c)) (some_expression rs z)).
Proof.
  intros * Last.
  destruct slot as [| |n rows v|n p]; [contradiction| | |].
  all: expose_source; apply pass_begin; expose_source.
  all: repeat first [
    eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]
  | eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source]].
  all: eapply pass_load with (v:=enc_expression rs z);
    [unfold fetch; cbn [born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|expose_source].
  all: eapply pass_write;
    [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|
     unfold assign; cbn [born memory next root extend at_cell];
     rewrite NativeCxxHeapLogic.lookup_cons_eq; cbn [update]; rewrite Nat.eqb_refl; reflexivity|expose_source].
  all: repeat (apply pass_leave; expose_source).
  all: step_control; apply resting.
Qed.

Local Ltac error_access name :=
  let Plain := fresh "Plain" in let No := fresh "No" in
  assert (Plain : NativeUnrMarks.declared_class kernel_marks division_scope name = None)
    by (vm_compute; reflexivity);
  assert (No : NativeUnrMarks.table_here kernel_marks division_scope (EId name []) = false)
    by (vm_compute; reflexivity);
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    lazymatch cmd with context [NativeUnrSource.object_class _ _ ?env ?e] =>
      change (NativeUnrSource.object_class kernel_marks division_scope env e)
        with (NativeUnrMarks.declared_class kernel_marks division_scope name)
    end end;
  rewrite Plain; expose_source; rewrite No; expose_source.

Lemma local_error : forall E M this prim l r lhs rhs x y slot c msg ret K,
  let N := ub_store l r lhs rhs x y M in let env := rhs_env this prim l r in
  msg <> "" ->
  passage E (diagnostic_cost (S c) msg)
     (Running (local_after slot env (diagnostic_value msg)) (local_stack slot (ub_stack l r ret K))
       (State (local_slots slot N) c))
     (ends ret K (State M (S (S c))) (ub_error E (S c) msg)).
Proof.
  intros * Nonempty. destruct msg as [|ch rest]; [contradiction|].
  destruct slot.
  all: expose_source; apply pass_begin; expose_source.
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: first [error_access "opposite"|error_access "difference"|error_access "sum"|error_access "product"].
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  all: eapply pass_load with (v:=NativeKernelSubtractDiagnostic.malformed (String ch rest));
    [unfold fetch; cbn [tick born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|expose_source].
  all: apply pass_acquire; cbn [born memory next]; unfold ub_error;
    change (copy_needs (NativeKernelSubtractDiagnostic.malformed (String ch rest)))
      with [Text (String.length (String ch rest))].
  all: destruct (serve E (S c) 0 [Text (String.length (String ch rest))]);
    [repeat apply pass_drop | expose_source; repeat (apply pass_leave; expose_source)].
  all: first [refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity]
             |step_control; apply resting].
Qed.

(* The left value returned in an expected is the donor of the physical
   copy. Its tag and slot resolve the subobject read at *lhs. *)
Definition loan D t x n :=
  HStore (State (memory (client D)) n)
    (born (delivered_at x (owner_of t)) (autos D)) (blocks D) (operation D) (asked D).
Definition loan_spot D := Auto (difference_at (next (autos D))).
Lemma loan_shown : forall D t x n, spot_fetch (loan D t x n) (loan_spot D) = Some (expression_at t x).
Proof.
  intros. unfold loan,loan_spot,difference_at. cbn [spot_fetch autos].
  unfold fetch. cbn [memory born root extend at_cell].
  rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity.
Qed.

(* Record both ways to obtain the inner expected, including refusal
   of its initial copy, and the final allocation or deletion. *)
Inductive calculated (E : platform) : Z -> ending rv -> Prop :=
| Scaled z D h t keys rs result :
    natural_table T_terms h (product_slot D) 0 t keys ->
    holds_terms (memory (blocks h)) t rs ->
    scaled_outcome rs z result -> physical_leave E h (product_slot D) t rs result ->
    calculated E z result
| Subtracted D t lhs n x y ready result :
    copied_to E (loan D t x n) (loan_spot D) t lhs x ready ->
    after_copy E n lhs x y ready result ->
    calculated E (x-y) result.

Definition produced E rs z :=
  exists h q t keys, natural_table T_terms h q 0 t keys /\
    holds_terms (memory (blocks h)) t rs /\ transferred E h q t rs z.
Lemma calculation_shape : forall E z r, calculated E z (Normal r) ->
  (exists rs, r = successful rs z /\ fits_wide z /\ produced E rs z) \/
  (exists msg, r = diagnostic_value msg /\ msg <> "").
Proof.
  intros E z r Done. inversion Done; subst.
  2: match goal with
    | H : after_copy E ?n ?lhs ?x ?y ?ready (Normal ?rr) |- _ =>
        unfold after_copy in H; destruct (copy_refusal E n lhs x); [discriminate|];
        destruct H as (start & q & h & t' & keys & rs & _ & Table & Held & Answer & End)
    end.
  all: match goal with
    | H : scaled_outcome _ _ (Normal ?rr) |- _ => destruct H as [[Fit ->]|[->|[_ ->]]]
    | H : outcome_for _ _ _ (Normal ?rr) |- _ => destruct H as [[Fit ->]|[->|[_ ->]]]
    end.
  all: try solve [right; eexists; split; [reflexivity|discriminate]].
  all: left; exists rs; split; [reflexivity|]; split; [exact Fit|].
  all: match goal with
    | End : physical_leave _ _ _ _ _ (Normal (successful _ _)) |- _ =>
      destruct End as (k & Same & Moved); inversion Same; subst
    end.
  all: do 4 eexists; split; [eassumption|split; eassumption].
Qed.

Definition optional_expression v :=
  VExp (ROpt (RClass C_Expression)) (RClass C_CoreError) true
    (VOpt (RClass C_Expression) (Some v)).

(* Moving into the optional transfers the same tree. Its destructor
   frees that tree even if a later caller is unwinding. *)
Definition optional_owner E rs z :=
  exists D t,
    holds_terms (memory (blocks D)) t rs /\
    NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) /\
    NativeUnrSpecialValues.lies eq (memory (blocks D)) (optional_expression (enc_expression rs z))
       (optional_expression (expression_at t z)) (NativeKernelOrderedTableCopy.preorder t) /\
    forall result, exists es, truns E kernel_special (cleaning (optional_expression (expression_at t z)) D result)
      es [] (lands TReturn [] (NativeUnrTableEnds.with_storage (NativeKernelOrderedTable.dropped t (memory (blocks D))) D) result).

Lemma optional_transfer : forall E rs z, produced E rs z -> optional_owner E rs z.
Proof.
  intros * (h & q & t & keys & Table & Held & Move).
  pose proof (install_difference E h q t keys rs z Table Move) as (_ & Rows & Low).
  exists (shed_header q h),t. split; [exact Rows|]. split; [exact Low|].
  destruct Move as (_ & _ & Shown & _ & Free).
  split.
  - apply NativeUnrSpecialValues.LExpected. apply NativeUnrSpecialValues.LSome.
    inversion Shown; subst; first [assumption|match goal with H : NativeUnrSpecialValues.plainly _ |- _ => destruct H end].
  - intro result. destruct (Free result) as (es & Steps).
    destruct result; cbn [cleaning] in *; inversion Steps; subst;
      lazymatch goal with H : tstep _ _ _ = Some _ |- _ => inversion H; subst end.
    all: match goal with H : _ ++ ?ns = [] |- _ => change (ns = []) in H; subst ns end.
    all: eexists; refine (TNext _ _ _ _ _ _ [] _ _ _); [reflexivity|].
    all: refine (TNext _ _ _ _ _ _ [] _ _ _); [reflexivity|eassumption].
Qed.
