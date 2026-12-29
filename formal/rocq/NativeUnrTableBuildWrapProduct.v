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
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeKernelLinearStatic LinearCanonical Semantics NativeKernelLinearWrap NativeKernelLinearState Linear Normalize NativeUnrTablePathGuard NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableBuildWrapTools NativeUnrTableSubtractLoop.
From CppL Require Import NativeUnrTableBuildWrapRow.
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

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).
Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.

Definition wrap_eval env :=
  NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables kernel_marks division_scope env.
Definition chosen_bound (high : bool) w sign x :=
  let lo := Semantics.min_int w sign in let hi := Semantics.max_int w sign in
  if Z.leb 0 x then if high then hi else lo else if high then lo else hi.
Definition bound_choice (high : bool) :=
  let bound j := ECall (EFunction j) [EId "factor_type" []] in
  ECond (EBin BGe (EId "coefficient" []) (EInt 0 SufNone))
    (if high then bound 431%positive else bound 430%positive) (if high then bound 430%positive else bound 431%positive).
Definition bound_product high := ECall (EFunction 425)
  [EId "coefficient" []; bound_choice high; EId (if high then "high" else "low") []].
Definition bound_slot (high : bool) c := at_cell (if high then S c else c).

Lemma bound_operand : forall high E s a q ty n donor p c w sign x k K,
  fetch (memory s) (coefficient_field donor) = Some (V_wide x) ->
  fetch (memory s) p = Some (type_value w sign) -> fits_wide x -> Syntax.int_ty_ok w sign = true ->
  passage E [] (Running (wrap_eval (bounds_env a q ty n donor p c) (bound_choice high)
    (fun r => NativeUnrLibrary.into kernel_layout (RInt (KI 128)) r (fun v => k (RVal v)))) K s)
    (Running (k (RVal (V_wide (chosen_bound high w sign x)))) K s).
Proof.
  intros * Get Read Fit OK.
  destruct (factor_bounds E s p w sign Read OK) as [Min Max].
  destruct (NativeKernelLinearWrap.admitted_bounds w sign OK) as [Lo Hi].
  assert (LF : fits (Semantics.min_int w sign) = true)
    by (apply NativeKernelLinear.wide_in_kind; unfold fits_wide; lia).
  assert (HF : fits (Semantics.max_int w sign) = true)
    by (apply NativeKernelLinear.wide_in_kind; unfold fits_wide; lia).
  expose_source. eapply pass_load; [exact Get|reflexivity|reflexivity|]. expose_source.
  change (Z.max 128 32) with 128%Z.
  rewrite (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl),
    (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind x) Fit)).
  unfold chosen_bound. destruct (Z.leb 0 x), high; expose_source.
  all: lazymatch goal with |- passage _ _ (Running (Invoke ?id _ _) _ _) _ =>
    first [change id with 430%positive; eapply (passage_join E [] _ _ [] _ (Min _ _)) |
           change id with 431%positive; eapply (passage_join E [] _ _ [] _ (Max _ _))]
    end; cbn [ends]; expose_source;
    rewrite ?(NativeCxxInteger.convert_in_kind _ _ LF), ?(NativeCxxInteger.convert_in_kind _ _ HF);
    apply resting.
Qed.

Definition product_end f := S (S (S (S f))).
Definition factor_product high w sign x := (x * chosen_bound high w sign x)%Z.
Lemma measured_product : forall high E M f a q ty n donor p c w sign x N k K,
  let out := bound_slot high c in let z := factor_product high w sign x in
  NativeCxxLogic.below f M -> fetch M out = Some (V_wide 0) ->
  fetch M (coefficient_field donor) = Some (V_wide x) ->
  fetch M p = Some (type_value w sign) -> fits_wide x -> Syntax.int_ty_ok w sign = true ->
  assign false M out (V_wide (converted z)) = Some N ->
  passage E [] (Running (wrap_eval (bounds_env a q ty n donor p c) (bound_product high) k) K (State M f))
    (Running (k (RVal (VBool (fits z)))) K (State N (product_end f))).
Proof.
  intros * Below Old Get Read Fit OK Put.
  assert (Range : fits_wide (chosen_bound high w sign x)).
  { destruct (NativeKernelLinearWrap.admitted_bounds w sign OK) as [Lo Hi].
    unfold chosen_bound, fits_wide. destruct (Z.leb 0 x), high; lia. }
  pose proof (@multiply_reference ClientOnly E M (S f) out (V_wide 0) 0 x (chosen_bound high w sign x) N
    (NativeCxxLogic.below_later _ _ _ Below (Nat.le_succ_diag_r _)) Old eq_refl Old Fit Range Put) as Mul.
  destruct high; expose_source.
  - eapply bound_order with (v:=RVal (V_wide x))
      (w:=RVal (V_wide (chosen_bound true w sign x))) (p:=out).
    + eapply (wide_input _ _ _ (coefficient_field donor)); [intro; reflexivity | exact Get | exact Fit].
    + intros h J. exact (bound_operand true E (tick (State M f)) a q ty n donor p c w sign x h J Get Read Fit OK).
    + intro. reflexivity.
    + exact (Mul k K).
  - eapply bound_order with (v:=RVal (V_wide x))
      (w:=RVal (V_wide (chosen_bound false w sign x))) (p:=out).
    + eapply (wide_input _ _ _ (coefficient_field donor)); [intro; reflexivity | exact Get | exact Fit].
    + intros h J. exact (bound_operand false E (tick (State M f)) a q ty n donor p c w sign x h J Get Read Fit OK).
    + intro. reflexivity.
    + exact (Mul k K).
Qed.

Definition add_end f := S (S (S f)).
Lemma prepared_add : forall E M f dst x y N k K,
  NativeCxxLogic.below f M -> fetch M (at_cell dst) = Some (V_wide x) -> fits_wide y ->
  assign false M (at_cell dst) (V_wide (converted (x+y))) = Some N ->
  passage E [] (Running (Invoke 424 [RLoc (at_cell dst); RVal (V_wide y)] k) K (tick (State M f)))
    (Running (k (RVal (VBool (fits (x+y))))) K (State N (add_end f))).
Proof.
  intros * Below Read Fit Put.
  exact (arithmetic_reference false E M (S f) (at_cell dst) (V_wide x) x (RVal (V_wide y)) y N
    (NativeCxxLogic.below_later _ _ _ Below (Nat.le_succ_diag_r _)) Read eq_refl Read eq_refl Fit Put k K).
Qed.
Definition bound_add (high : bool) :=
  ECall (EFunction 424) [EId (if high then "greatest" else "least") [];
                       EId (if high then "high" else "low") []].
Lemma measured_add : forall high E M f a q ty n donor p c x y N k K,
  let out := bound_slot high n in
  NativeCxxLogic.below f M -> fetch M out = Some (V_wide x) ->
  fetch M (bound_slot high c) = Some (V_wide y) -> fits_wide y ->
  assign false M out (V_wide (converted (x+y))) = Some N ->
  passage E [] (Running (wrap_eval (bounds_env a q ty n donor p c) (bound_add high) k) K (State M f))
    (Running (k (RVal (VBool (fits (x+y))))) K (State N (add_end f))).
Proof.
  intros * Below Old Get Fit Put.
  pose proof (prepared_add E M f (if high then S n else n) x y N k K Below Old Fit Put) as Add.
  destruct high; expose_source; eapply two_inputs with (v:=RLoc out) (w:=RVal (V_wide y)).
  - intros h J. apply resting.
  - eapply (wide_input _ _ _ (at_cell (S c))); [intro; reflexivity|exact Get|exact Fit].
  - exact Add.
  - intros h J. apply resting.
  - eapply (wide_input _ _ _ (at_cell c)); [intro; reflexivity|exact Get|exact Fit].
  - exact Add.
Qed.
