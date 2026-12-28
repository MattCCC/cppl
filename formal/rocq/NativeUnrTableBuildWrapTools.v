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
From CppL Require Semantics NativeKernelLinearWrap NativeKernelLinearState Linear Normalize NativeUnrTablePathGuard NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractRange.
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

(* The hint may consult a factor of the unbounded integer type.
   For width zero, the shift is zero and the signed division rounds
   1/2 down to zero. *)
Lemma factor_bounds : forall E s ty w sign, fetch (memory s) ty = Some (type_value w sign) ->
  Syntax.int_ty_ok w sign = true ->
  table_path E 430 [RLoc ty] s [] s (Normal (RVal (V_wide (Semantics.min_int w sign)))) /\
  table_path E 431 [RLoc ty] s [] s (Normal (RVal (V_wide (Semantics.max_int w sign)))).
Proof.
  intros * Read OK. destruct (NativeKernelLinearWrap.admitted_cases _ _ OK) as [[-> ->]|Width].
  2: exact (conj (minimum_passage E s ty w sign Read Width) (maximum_passage E s ty w sign Read Width)).
  assert (Mod : table_path E 429 [RLoc ty] s [] s (Normal (RVal (V_wide 1)))).
  { intros k K. nested_call. expose_source. eapply pass_peek; [exact Read|reflexivity|].
    expose_source. eapply pass_load;
      [exact (NativeCxxLogic.fetch_member _ _ F_width _ (VInt (KU 16) 0) Read eq_refl)|reflexivity|reflexivity|].
    expose_source. change (NativeCxxInteger.arith BShl (KI 128) 1 (KU 16) 0) with (Some (KI 128,1%Z)).
    expose_source. step_control. apply resting. }
  split; intros k K; nested_call; expose_source.
  all: eapply pass_peek; [exact Read|reflexivity|].
  all: expose_source; eapply pass_load;
    [exact (NativeCxxLogic.fetch_member _ _ F_signedness _
      (VEnum E_Signedness (Z.of_nat (sign_number true))) Read eq_refl)|reflexivity|reflexivity|].
  all: expose_source;
    lazymatch goal with |- passage _ _ (Running (Invoke ?j _ _) _ _) _ => change j with 429%positive end;
    eapply (passage_join E [] _ _ [] _ (Mod _ _)); cbn [ends]; expose_source;
    change (NativeCxxInteger.arith BDiv (KI 128) 1 (KI 32) 2) with (Some (KI 128,0%Z)); expose_source.
  - change (NativeCxxInteger.negate (KI 128) 0) with (Some (KI 128,0%Z)). expose_source.
    step_control. apply resting.
  - change (NativeCxxInteger.arith BSub (KI 128) 0 (KI 32) 1) with (Some (KI 128,(-1)%Z)).
    expose_source. step_control. apply resting.
Qed.

(* In the product the coefficient can be read before or after evaluating
   either bound. No writes or requests occur until both are prepared. *)
Definition unchanged_input E s (op : NativeUnrLibrary.operand) v :=
  forall k K, passage E [] (Running (act op k) K s) (Running (k v) K s).
Lemma wide_input : forall E s op p x,
  reads_wide op p -> fetch (memory s) p = Some (V_wide x) -> fits_wide x ->
  unchanged_input E s op (RVal (V_wide x)).
Proof.
  intros * Eval Get Fit k K. eapply (wide_argument op p x); [exact Eval|exact Get|exact Fit|apply resting].
Qed.

Local Ltac prepared_input Prog :=
  lazymatch goal with |- passage _ _ (Running (act ?op _) _ _) _ =>
    lazymatch type of Prog with unchanged_input ?E ?s op _ =>
      eapply (passage_join E [] _ _ _ _ (Prog _ _))
    end end.

Lemma bound_order : forall E s A (l r dst : NativeUnrLibrary.operand) v w p
    (fn : list rv -> NativeUnrLibrary.prog A) k K rs last,
  unchanged_input E (tick s) l v -> unchanged_input E (tick s) r w ->
  (forall h, act dst h = h (RLoc p)) ->
  passage E rs (Running (fn [v;w;RLoc p] k) K (tick s)) last ->
  passage E rs (Running (Choose (fun i => in_any_order i [l;r;dst] fn k)) K s) last.
Proof.
  intros * First Second Out Next. apply pass_order. intro n.
  assert (One : n mod 3 = 0 \/ n mod 3 = 1 \/ n mod 3 = 2)
    by (pose proof (Nat.mod_upper_bound n 3 ltac:(discriminate)); lia).
  assert (Two : n / 3 mod 2 = 0 \/ n / 3 mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound (n/3) 2 ltac:(discriminate)); lia).
  unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct One as [-> | [-> | ->]]; cbn [NativeCxxOperands.taken_out];
    destruct Two as [-> | ->]; rewrite Nat.mod_1_r;
    cbn [NativeCxxOperands.taken_out]; cbv beta iota delta [NativeUnrLibrary.each NativeUnrLibrary.sequel].
  all: repeat first [rewrite Out | prepared_input First | prepared_input Second]. all: exact Next.
Qed.

Lemma two_inputs : forall E s A (l r : NativeUnrLibrary.operand) v w
    (fn : list rv -> NativeUnrLibrary.prog A) k K rs last,
  unchanged_input E (tick s) l v -> unchanged_input E (tick s) r w ->
  passage E rs (Running (fn [v;w] k) K (tick s)) last ->
  passage E rs (Running (Choose (fun i => in_any_order i [l;r] fn k)) K s) last.
Proof.
  intros * First Second Next. apply pass_order. intro n.
  assert (One : n mod 2 = 0 \/ n mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound n 2 ltac:(discriminate)); lia).
  unfold in_any_order. cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct One as [-> | ->]; cbn [NativeCxxOperands.taken_out]; rewrite Nat.mod_1_r;
    cbn [NativeCxxOperands.taken_out]; cbv beta iota delta [NativeUnrLibrary.each NativeUnrLibrary.sequel].
  all: repeat first [prepared_input First | prepared_input Second]. all: exact Next.
Qed.
