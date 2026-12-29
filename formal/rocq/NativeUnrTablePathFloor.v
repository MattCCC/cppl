(* Project the pure floor helper at the scalar arguments supplied by the
   two arithmetic branches of Builder::define_conversion. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Linear Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferAgreement NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathEmplace NativeUnrTablePathWrite NativeUnrTablePathRepeat.
From CppL Require NativeKernelLinearConstraints NativeKernelLinearMembers NativeKernelLinearFactors
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathPrepared NativeUnrTablePathGuard NativeUnrTablePathContinuation.
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathConvertReturn.
From CppL Require Typing.
From CppL Require Import NativeUnrTablePathConvertText.
From CppL Require Import NativeUnrTablePathConvertValue NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTablePathConverted NativeUnrTablePathRangeInsert NativeUnrTablePathRanges
  NativeUnrTableStaticTypes.
From CppL Require Semantics.
From CppL Require Import NativeUnrTablePathConvertTarget NativeUnrTablePathConvertLift.
From CppL Require Import NativeUnrTablePathConvertMachine NativeUnrTablePathWrapTerm
  NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableSubtractCopy
  NativeUnrTableSubtractText NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTablePathWrapText NativeUnrTablePathConvertEqual.
From CppL Require NativeKernelLinearTranslation NativeKernelLogic.
From CppL Require Import NativeUnrTablePathWrapCopy.
From CppL Require NativeUnrTableFactory.
From CppL Require Import NativeUnrTablePathWrapPush.
From CppL Require Import NativeUnrTablePathWrapStore.
From CppL Require Import NativeUnrTablePathWrapIndex.
From CppL Require NativeKernelModulusClock NativeKernelFloorTotal NativeKernelLinearWrap
  NativeKernelSpanArithmetic NativeKernelConversionSites NativeKernelConversionWitness.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).

Local Abbreviation anchored n K := (In (S n) (NativeUnrBufferStack.automatics K)).
Local Abbreviation settled := (Normal (RVal VUnit)).

Definition floor_expr high low :=
  ECall (EFunction 442) (NativeKernelConversionSites.floor_args high low).
Definition first_floor := SDecl (TyConst (TyName "Wide" [])) "least"
  (IEq (EUn UNeg (floor_expr "target" "from"))).
Definition last_floor := SDecl (TyConst (TyName "Wide" [])) "greatest" (IEq (floor_expr "from" "target")).
Definition with_limits := SSeq first_floor (SSeq last_floor (wrap_suffix true (wrap_push true))).

Lemma floor_site : forall body rest,
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand
      (inspect_target (inspect_machine body rest))))) ->
  rest = with_limits.
Proof.
  intros * Site.
  assert (At : exists other, kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand
      (inspect_target (inspect_machine other with_limits)))))).
  { let decl := eval vm_compute in (kernel_function 448) in
    change (exists other, decl =
      Some (conversion_method type_of_call (inspect_source (inspect_operand
        (inspect_target (inspect_machine other with_limits)))))).
    eexists. reflexivity. }
  destruct At as [other At]. rewrite At in Site. injection Site as _ ->. reflexivity.
Qed.

Definition span_value (first : bool) w s fw fs :=
  if first then NativeKernelSpanArithmetic.limit_span w s fw fs
  else NativeKernelSpanArithmetic.limit_span fw fs w s.
Definition floor_values first w s fw fs :=
  [RVal (V_wide (span_value first w s fw fs)); RVal (V_wide (Semantics.modulus w))].
Definition floor_value first w s fw fs := (span_value first w s fw fs / Semantics.modulus w)%Z.
Definition limit_value first w s fw fs :=
  let v := floor_value first w s fw fs in if first then (-v)%Z else v.

Lemma floor_range : forall first w s fw fs,
  NativeKernelLinear.machine_width w -> NativeKernelLinear.machine_width fw ->
  fits_wide (span_value first w s fw fs) /\ fits_wide (Semantics.modulus w) /\
  (2 <= Semantics.modulus w)%Z /\ fits_wide (floor_value first w s fw fs) /\
  fits_wide (limit_value first w s fw fs).
Proof.
  intros * Width Source.
  pose proof (NativeKernelConversionWitness.conversion_modulus _ Width) as Modulus.
  assert (Span : fits_wide (span_value first w s fw fs)).
  { unfold fits_wide. destruct first; cbn [span_value].
    - pose proof (NativeKernelSpanArithmetic.span_bounds _ s _ fs Width Source). lia.
    - pose proof (NativeKernelSpanArithmetic.span_bounds _ fs _ s Source Width). lia. }
  pose proof (proj2 (NativeKernelLinearWrap.quotient_small _ _ Span (proj1 Modulus))) as Quot.
  split; [exact Span|]. split; [unfold fits_wide;lia|]. split; [exact (proj1 Modulus)|].
  unfold limit_value,floor_value,fits_wide. split; [lia|destruct first;lia].
Qed.

(* Order selects whether the span or modulus is evaluated first. The span
   also has a nested order choice and advances the clock exactly once. *)
Lemma timed_pair : forall E K s left right x y digit,
  (forall k, passage E [] (Running (act left k) K s) (Running (k x) K (tick s))) ->
  (forall t, memory t = memory s -> reads_argument E K t right y) ->
  forall A (fn : list rv -> prog A) k,
  passage E [] (Running (in_any_order digit [left;right] fn k) K s)
    (Running (fn [x;y] k) K (tick s)).
Proof.
  intros * Left Right A fn k.
  assert (Order : digit mod 2 = 0 \/ digit mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound digit 2 ltac:(discriminate)); lia).
  unfold in_any_order. cbn [List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct Order as [-> | ->]; cbn [NativeCxxOperands.taken_out];
    rewrite Nat.mod_1_r; cbn [each fst snd sequel].
  - refine (passage_join E [] _ _ [] _ (Left _) _).
    exact (Right (tick s) eq_refl _).
  - refine (passage_join E [] _ _ [] _ (Right s eq_refl _) _). exact (Left _).
Qed.

Definition pending_floor a n p f d (first : bool) lo :=
  if first then converted_tail a n p f d with_limits else
    run_statement division_kind None
      (("least",LObj (RInt (KI 128)) (at_cell lo))::conversion_env a n p f d)
      (SSeq last_floor (wrap_suffix true (wrap_push true))) (fun _ => done CNext)
      (fun u => Leave (operand_leave n u)).
Definition limits_leave n u := Leave (Leave (operand_leave n u)).
Definition after_floor a n p f d (first : bool) lo b :=
  if first then pending_floor a n p f d false b else
    wrap_start a n p f d true lo b (limits_leave n).
Definition floor_heap M (b : nat) z := (b,Cell 0 (V_wide z))::M.

Local Ltac floor_pair E digit x y :=
  lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
    let head := eval hnf in us in
    let list := lazymatch head with ?first :: ?t1 =>
      let tail := eval hnf in t1 in lazymatch tail with ?second :: _ => constr:([first;second]) end end in
    change us with list;
    refine (passage_join E [] _ _ [] _
      (timed_pair E _ state _ _ (RVal (V_wide x)) (RVal (V_wide y)) digit _ _ A fn k) _)
  end.

Lemma issue_floor : forall E a n p f d first lo K M c w s fw fs,
  let cmd := pending_floor a n p f d first lo in let args := floor_values first w s fw fs in
  fetch M (target_place p) = Some (type_value w s) ->
  fetch M (at_cell (S f)) = Some (type_value fw fs) ->
  NativeKernelLinear.machine_width w -> NativeKernelLinear.machine_width fw ->
  exists call,
    passage E [] (Running cmd K (State M c)) (Running (Invoke 442 args call) K (State M (S (S c)))) /\
    forall b, passage E []
      (Running (call (RVal (V_wide (floor_value first w s fw fs)))) K (State M b))
      (Running (after_floor a n p f d first lo b) (Automatic b::K)
        (State (floor_heap M b (limit_value first w s fw fs)) (S b))).
Proof.
  intros * Target From Width Source.
  destruct (floor_range first w s fw fs Width Source) as (Span & Mod & Den & Quot & Limit).
  unfold Semantics.modulus in Mod. destruct first; eexists; split.
  1,3: expose_source; apply pass_order; intro digit; cbv beta.
  1: floor_pair E digit (span_value true w s fw fs) (Semantics.modulus w).
  4: floor_pair E digit (span_value false w s fw fs) (Semantics.modulus w).
  3,6: apply resting.
  2,4: intros t Same ret; expose_source; refine (passage_join E [] _ _ [] _
       (@modulus_passage ClientOnly E t _ _ _ (eq_trans (f_equal (fun H => fetch H (target_place p)) Same) Target)
          Width _ K) _); cbn [ends]; expose_source;
       rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Mod)); apply resting.
  1,2: intro ret; expose_source; apply pass_order; intro inner; cbv beta.
  1: limit_operands E inner (Semantics.max_int w s) (Semantics.min_int fw fs).
  3: limit_operands E inner (Semantics.max_int fw fs) (Semantics.min_int w s).
  1,3: constructor; [|constructor;[|constructor]]; intro k; expose_source.
  1: limit_read (@maximum_passage ClientOnly E (State M (S (S c))) _ _ _ Target Width).
  1: limit_read (@minimum_passage ClientOnly E (State M (S (S c))) _ _ _ From Source).
  1: limit_read (@maximum_passage ClientOnly E (State M (S (S c))) _ _ _ From Source).
  1: limit_read (@minimum_passage ClientOnly E (State M (S (S c))) _ _ _ Target Width).
  1,2: cbv beta iota delta [sequel read NativeUnrLibrary.done binary integer].
  1: rewrite (NativeKernelSpanArithmetic.span_subtract w s fw fs Width Source).
  2: rewrite (NativeKernelSpanArithmetic.span_subtract fw fs w s Source Width).
  1,2: expose_source; cbn [span_value] in Span;
    rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Span)); apply resting.
  all: intro b; expose_source.
  1: unfold NativeCxxInteger.negate;
     change (NativeCxxInteger.promote (KI 128)) with (Some (KI 128));
     cbv beta iota; cbn [limit_value] in Limit;
     rewrite (NativeCxxInteger.represent_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Limit)); expose_source.
  all: cbn [limit_value] in Limit;
       rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) Limit));
       apply pass_begin; apply resting.
Qed.
