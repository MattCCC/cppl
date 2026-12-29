(* The two comparisons in the machine-type path share the same
   unmodified IntType cells. Each comparison uses its actual picks. *)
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

Definition lift_pair :=
  SExpr (ECall (EMember (EId "ranges_" []) "emplace")
      [EId "variable" [];
       EBraced (TyName "std::pair" []) [type_query 430 "from"; type_query 431 "from"]]).
Definition same_range :=
  EBin BLogAnd (EBin BGe (type_query 430 "from") (type_query 430 "target"))
    (EBin BLe (type_query 431 "from") (type_query 431 "target")).
Definition if_within := SIf false SSkip (CExpr same_range)
    (SBlock (SSeq lift_pair equal_result)) SSkip.
Definition if_source_integer body := SIf false SSkip (CExpr (type_query 501 "from")) (SBlock body) SSkip.
Definition inspect_machine body rest := SSeq (if_source_integer body) (SSeq if_within rest).

Lemma machine_site : forall next,
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand (inspect_target next)))) ->
  exists body rest, next = inspect_machine body rest.
Proof.
  intros * Site.
  assert (At : exists body rest, kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand (inspect_target (inspect_machine body rest)))))).
  { let decl := eval vm_compute in (kernel_function 448) in
    change (exists body rest, decl = Some
      (conversion_method type_of_call (inspect_source (inspect_operand (inspect_target (inspect_machine body rest)))))).
    eexists. eexists. reflexivity. }
  destruct At as (body & rest & At). rewrite At in Site. injection Site as <-. now exists body,rest.
Qed.

Definition conversion_env a n p f d :=
    ("converted",LObj (RClass C_Expression) (at_cell (S d))) ::
    ("operand",LObj (RExp (RClass C_Expression) (RClass C_CoreError)) (at_cell d)) ::
    ("from",LObj (RClass C_IntType) (at_cell (S f))) :: source_env a n p (at_cell f).
Definition operand_leave n u := Leave (Leave (Leave (Leave (after_conversion n u)))).
Definition wrap_code a n p f d body rest :=
  let env := conversion_env a n p f d in
  then_ (run_statement division_kind None env (SBlock body) (fun _ => done CNext))
    (run_statement division_kind None env (SSeq if_within rest) (fun _ => done CNext)) (operand_leave n).
Definition check_width a n p f d body rest fw :=
  match fw with
  | 0 => wrap_code a n p f d body rest
  | S _ => converted_tail a n p f d (SSeq if_within rest)
  end.

Lemma machine_start : forall E a n p f d body rest s K fw fs,
  fetch (memory s) (at_cell (S f)) = Some (type_value fw fs) ->
  Syntax.int_ty_ok fw fs = true ->
  passage E [] (Running (converted_tail a n p f d (inspect_machine body rest)) K s)
    (Running (check_width a n p f d body rest fw) K s).
Proof.
  intros * From OK. expose_source.
  refine (passage_join E [] _ _ [] _ (unbounded_passage E s (at_cell (S f)) fw fs From OK _ K) _).
  destruct fw; apply resting.
Qed.

Definition covers_min w sign fw fs := (lo_bound w sign <=? lo_bound fw fs)%Z.
Definition covers_max w sign fw fs := (hi_bound fw fs <=? hi_bound w sign)%Z.
Definition within_clock s w sign fw fs :=
  if covers_min w sign fw fs then tick (tick s) else tick s.
Definition within_cmd a n p f d rest w sign fw fs :=
  if covers_min w sign fw fs && covers_max w sign fw fs then
    converted_tail a n p f d (SSeq lift_pair equal_result)
  else converted_tail a n p f d rest.

Ltac limit_operands E digit x y :=
  lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
    let head := eval hnf in us in
    let list := lazymatch head with ?first :: ?t1 =>
      let tail := eval hnf in t1 in lazymatch tail with ?second :: _ => constr:([first;second]) end end in
    change us with list;
    refine (passage_join E [] _ _ [] _
      (arguments_in_order E _ state list [RVal (V_wide x);RVal (V_wide y)] digit _ A fn k) _)
  end.

Ltac limit_read lemma :=
  refine (crossing _ _ (Action Access) _ _ _ _ _ _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]|intros; reflexivity|];
  expose_source;
  refine (passage_join _ [] _ _ [] _ (lemma _ _) _);
  cbn [ends]; expose_source;
  refine (crossing _ _ (Action Access) _ _ _ _ _ _);
    [split; [reflexivity|intros; exact (conj I eq_refl)]
    |intros; cbn [step NativeUnrMachine.perform];
     rewrite (proj2 (NativeCxxOperands.heap_same_iff _ _) eq_refl); reflexivity
    |apply resting].

Lemma within_test : forall E a n p f d rest s K w sign fw fs,
  fetch (memory s) (target_place p) = Some (type_value w sign) ->
  fetch (memory s) (at_cell (S f)) = Some (type_value fw fs) ->
  NativeKernelLinear.machine_width w -> NativeKernelLinear.machine_width fw ->
  passage E [] (Running (converted_tail a n p f d (SSeq if_within rest)) K s)
    (Running (within_cmd a n p f d rest w sign fw fs) K (within_clock s w sign fw fs)).
Proof.
  intros * Target From Width Source.
  expose_source. apply pass_order; intro digit. cbv beta.
  limit_operands E digit (lo_bound fw fs) (lo_bound w sign).
  - constructor; [|constructor; [|constructor]]; intro k; expose_source.
    + limit_read (@minimum_passage ClientOnly E (tick s) _ _ _ From Source).
    + limit_read (@minimum_passage ClientOnly E (tick s) _ _ _ Target Width).
  - pose proof (NativeKernelLinearConstraints.bounds_wide _ fs Source) as B1.
    pose proof (NativeKernelLinearConstraints.bounds_wide _ sign Width) as B2.
    assert (Min : NativeCxxInteger.arith BGe (KI 128) (lo_bound fw fs) (KI 128) (lo_bound w sign) =
      Some (KBool,Z.b2z (covers_min w sign fw fs))).
    { eapply NativeCxxLogic.arith_compares with (c := KI 128); [reflexivity| | |reflexivity].
      all: apply NativeKernelLinear.wide_in_kind; unfold lo_bound,fits_wide; lia. }
    cbv beta iota delta [sequel read NativeUnrLibrary.done binary integer]. rewrite Min.
    unfold within_cmd,within_clock. destruct (covers_min w sign fw fs); [|apply resting].
    expose_source. apply pass_order; intro high. cbv beta.
    limit_operands E high (hi_bound fw fs) (hi_bound w sign).
    + constructor; [|constructor; [|constructor]]; intro k; expose_source.
      * limit_read (@maximum_passage ClientOnly E (tick (tick s)) _ _ _ From Source).
      * limit_read (@maximum_passage ClientOnly E (tick (tick s)) _ _ _ Target Width).
    + assert (Max : NativeCxxInteger.arith BLe (KI 128) (hi_bound fw fs) (KI 128) (hi_bound w sign) =
        Some (KBool,Z.b2z (covers_max w sign fw fs))).
      { eapply NativeCxxLogic.arith_compares with (c := KI 128); [reflexivity| | |reflexivity].
        all: apply NativeKernelLinear.wide_in_kind; unfold hi_bound,fits_wide; lia. }
      cbv beta iota delta [sequel read NativeUnrLibrary.done binary integer]. rewrite Max.
      destruct (covers_max w sign fw fs); apply resting.
Qed.

Lemma pair_bounds : forall E a n p f d s K fw fs,
  fetch (memory s) (at_cell (S f)) = Some (type_value fw fs) ->
  NativeKernelLinear.machine_width fw ->
  passage E [] (Running (converted_tail a n p f d (SSeq lift_pair equal_result)) K s)
    (Running (keep_bounds true a n p f d fw fs) K (tick s)).
Proof.
  intros * From Width.
  expose_source. apply pass_order; intro digit.
  cbv beta.
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
       (EId "ranges_" []) = true) by (vm_compute; reflexivity).
  rewrite Mark.
  lazymatch goal with |- passage _ _ (Running (@in_any_order ?A _ ?us ?fn ?k) _ ?state) _ =>
    let head := eval hnf in us in
    let list := lazymatch head with ?x :: ?t1 =>
      let tail := eval hnf in t1 in lazymatch tail with ?y :: _ => constr:([x;y]) end end in
    change us with list;
    refine (passage_join E [] _ _ [] _
      (arguments_in_order E _ state list
        [RLoc (at_cell n);RVal (pair_value (lo_bound fw fs) (hi_bound fw fs))] digit _ A fn k) _)
  end.
  - constructor; [intro k; apply resting|]. constructor; [|constructor]. intro k.
    expose_source.
    refine (passage_join E [] _ _ [] _ (@minimum_passage ClientOnly E (tick s) _ _ _ From Width _ K) _).
    cbn [ends]. expose_source.
    refine (passage_join E [] _ _ [] _ (@maximum_passage ClientOnly E (tick s) _ _ _ From Width _ K) _).
    apply resting.
  - apply resting.
Qed.

Definition machine_next a n p f d body rest w sign fw fs :=
  match fw with
  | 0 => wrap_code a n p f d body rest
  | S _ => if covers_min w sign fw fs && covers_max w sign fw fs
           then keep_bounds true a n p f d fw fs else converted_tail a n p f d rest
  end.
Definition machine_store s w sign fw fs :=
  match fw with
  | 0 => s
  | S _ => if covers_min w sign fw fs && covers_max w sign fw fs
           then tick (within_clock s w sign fw fs) else within_clock s w sign fw fs
  end.

Theorem machine_suffix : forall E a n p f d body rest s K w sign fw fs,
  fetch (memory s) (target_place p) = Some (type_value w sign) ->
  fetch (memory s) (at_cell (S f)) = Some (type_value fw fs) ->
  NativeKernelLinear.machine_width w -> Syntax.int_ty_ok fw fs = true ->
  passage E [] (Running (converted_tail a n p f d (inspect_machine body rest)) K s)
    (Running (machine_next a n p f d body rest w sign fw fs) K (machine_store s w sign fw fs)).
Proof.
  intros * Target From Width OK.
  refine (passage_join E [] _ _ [] _ (machine_start E a n p f d body rest s K fw fs From OK) _).
  destruct fw as [|fw];[apply resting|].
  pose proof (NativeKernelLinearConstraints.type_machine _ _ OK (Nat.neq_succ_0 _)) as Source.
  refine (passage_join E [] _ _ [] _ (within_test E a n p f d rest s K w sign (S fw) fs
    Target From Width Source) _).
  unfold machine_next,machine_store,within_cmd.
  destruct (covers_min w sign (S fw) fs && covers_max w sign (S fw) fs); [|apply resting].
  apply pair_bounds; [unfold within_clock; destruct (covers_min w sign (S fw) fs); exact From|exact Source].
Qed.
