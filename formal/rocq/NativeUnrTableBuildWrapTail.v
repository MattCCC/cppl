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
From CppL Require NativeUnrTableIndexGuard NativeKernelTypes NativeKernelLinearStatic LinearCanonical Semantics NativeKernelLinearWrap NativeKernelLinearState Linear Normalize NativeUnrTablePathGuard NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableBuildWrapTools NativeUnrTableSubtractLoop.
From CppL Require Import NativeUnrTableBuildWrapRow NativeUnrTableBuildWrapProduct NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildWrapDiv.
From CppL Require Import NativeUnrTableBuildWrapMagnitude.
From CppL Require Import NativeUnrTableBuildWrapSigned.
From CppL Require Import NativeUnrTableBuildWrapFloor NativeUnrTableBuildWrapRange NativeUnrTableBuildWrapNumerators.
Import SignedSteps MagnitudeSteps DivisionSteps.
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
Local Opaque Z.quot Z.rem Z.div.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).
Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Definition lower_result x d :=
  (Z.quot x d + if Z.ltb 0 (Z.rem x d) then 1 else 0)%Z.

Lemma finish_divisions : forall E M n a q ty w sign lo hi c x y g k K,
  let N := wide_pair c x y (wide_pair n lo hi M) in let d := power w in
  NativeCxxLogic.below g N -> S (S c) <= g ->
  fetch N ty = Some (type_value w sign) -> NativeKernelLinear.machine_width w ->
  fits_wide x -> fits_wide y ->
  exists f, g <= f /\ fits_wide (lower_result x d) /\ fits_wide (y / d) /\
    passage E [] (Running (wrap_after_shift a q ty n c CNext)
      (pair_stack c (pair_stack n (Caller k::K))) (State N g))
      (Running (k (wide_result (lower_result x d) (y / d))) K (State M f)).
Proof.
  intros * Below Later Ty Width X Y.
  pose proof (NativeKernelLinear.machine_powers _ Width) as Powers.
  assert (Pos : (2 <= d)%Z) by (unfold d; lia).
  assert (D : fits_wide d) by (unfold fits_wide,d; lia).
  pose proof (NativeKernelLinearWrap.quotient_small x d X Pos) as [Range _].
  pose proof (NativeKernelLinearWrap.quotient_small y d Y Pos) as [_ Floor].
  assert (Q : fits (Z.quot x d) = true) by (apply NativeKernelLinear.wide_in_kind; unfold fits_wide; lia).
  assert (R : fits (Z.rem x d) = true).
  { apply NativeKernelLinear.wide_in_kind. pose proof (Z.rem_bound_abs x d ltac:(lia)).
    unfold fits_wide in *; lia. }
  assert (L : fits_wide (lower_result x d))
    by (unfold lower_result,fits_wide; destruct (Z.ltb _ _); lia).
  assert (F : fits_wide (y / d)) by (unfold fits_wide; lia).
  set (P := (g,Cell 0 (V_wide d))::N).
  assert (Ready : NativeCxxLogic.below (S (S g)) P).
  { apply NativeCxxLogic.below_cons; [|lia]. eapply NativeCxxLogic.below_later; [exact Below|lia]. }
  destruct (signed_division false E P (S (S g)) x d Ready X D Pos) as (h & Lh & Div).
  set (T := (h,Cell 0 (V_wide (Z.quot x d)))::P).
  assert (Next : forall j, h < j -> NativeCxxLogic.below j T).
  { intros. apply NativeCxxLogic.below_cons; [|lia]. eapply NativeCxxLogic.below_later; [exact Ready|lia]. }
  destruct (signed_division true E T (S (S (S h))) x d (Next (S (S (S h))) ltac:(lia)) X D Pos) as (j & Lj & Rem).
  set (U := (j,Cell 0 (V_wide (lower_result x d)))::T).
  assert (Last : NativeCxxLogic.below (S (S j)) U).
  { apply NativeCxxLogic.below_cons; [apply Next; lia|lia]. }
  destruct (divide_floor E U (S (S j)) y d Last Y D Pos) as (f & Lf & High).
  assert (Add : NativeCxxInteger.arith BAdd (KI 128) (Z.quot x d) (KI 32)
    (if Z.ltb 0 (Z.rem x d) then 1 else 0) = Some (KI 128, lower_result x d)).
  { eapply NativeCxxLogic.arith_exact; [reflexivity|exact Q|destruct (Z.ltb _ _);reflexivity|
      reflexivity|apply NativeKernelLinear.wide_in_kind;exact L|discriminate]. }
  exists f. split; [lia|]. split; [exact L|]. split; [exact F|].
  expose_source. eapply (passage_join E [] _ _ [] _ (modulus_passage E (State N g) ty w sign Ty Width _ _)).
  cbn [ends]. expose_source. fold d. rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) D)).
  apply pass_begin. unfold U,T,P,N in *. prepare_division c g x d X D. take_division Div.
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Q). apply pass_begin.
  expose_source. apply pass_order. intro u. binary_arguments.
  expose_source. apply NativeUnrTableIndexGuard.pass_remember.
  prepare_division c g x d X D. take_division Rem.
  expose_source. change (Z.max 128 32) with 128%Z.
  rewrite (NativeCxxInteger.convert_in_kind _ _ R), (NativeCxxInteger.convert_in_kind (KI 128) 0 eq_refl).
  destruct (Z.ltb 0 (Z.rem x d)).
  all: expose_source; apply NativeUnrTableIndexGuard.pass_unchanged; [reflexivity|].
  all: scalar_load; expose_source; rewrite Add; expose_source;
    rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) L));
    apply pass_begin; scalar_load; prepare_division (S c) g y d Y D; take_division High.
  all: do 7 (expose_source; apply pass_leave); expose_source; step_control;
    rewrite (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) L)),
            (NativeCxxInteger.convert_in_kind _ _ (proj2 (NativeKernelLinear.wide_in_kind _) F)); apply resting.
Qed.

(* Both the product loop and the subsequent numerator additions return
   the sentinel pair on overflow. Either exit pops just the live locals. *)
Local Ltac no_range clock :=
  exists clock,1%Z,0%Z; split; [lia|]; split; [unfold fits_wide;lia|];
  split; [unfold fits_wide;lia|].

Lemma wrap_tail_returns : forall E M n a q ty w sign lo hi c k K ctl,
  NativeCxxLogic.below n M -> S (S n) <= c -> row_outcome ctl lo hi ->
  fetch M ty = Some (type_value w sign) -> NativeKernelLinear.machine_width w ->
  exists f l h, c <= f /\ fits_wide l /\ fits_wide h /\
    passage E [] (Running (wrap_next a q ty n ctl)
      (pair_stack n (Caller k::K)) (State (wide_pair n lo hi M) c))
      (Running (k (wide_result l h)) K (State M f)).
Proof.
  intros * Below Later Out Ty Width.
  destruct ctl as [| | |answer]; try contradiction.
  2: { cbn [row_outcome] in Out. subst answer. no_range c.
       do 2 (expose_source;apply pass_leave). expose_source. step_control. apply resting. }
  destruct Out as [Lo Hi].
  destruct (shift_bounds E M n a q ty w sign lo hi c (pair_stack n (Caller k::K))
    Below Later Lo Hi Ty Width) as (g & x & y & ctl & Next & Shift & Done).
  destruct ctl as [| | |answer]; try contradiction.
  2: { cbn [row_outcome] in Shift. subst answer. no_range g.
       eapply (passage_join E [] _ _ [] _ Done).
       do 4 (expose_source;apply pass_leave). expose_source. step_control. apply resting. }
  destruct Shift as [X Y].
  set (N := wide_pair c x y (wide_pair n lo hi M)).
  assert (Ready : NativeCxxLogic.below g N).
  { unfold N,wide_pair. do 4 (apply NativeCxxLogic.below_cons; [|lia]).
    eapply NativeCxxLogic.below_later; [exact Below|lia]. }
  assert (Read : fetch N ty = Some (type_value w sign)).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Below).
    unfold N,wide_pair. rewrite !NativeCxxLogic.fetch_there by lia. exact Ty. }
  destruct (finish_divisions E M n a q ty w sign lo hi c x y g k K Ready Next Read Width X Y)
    as (f & Time & Low & High & Divisions).
  exists f. do 2 eexists. split; [lia|]. split; [exact Low|]. split; [exact High|].
  exact (passage_join E [] _ _ [] _ Done Divisions).
Qed.

Theorem wrap_range_invoked : forall i u sigma own h K M n a q ty k ds limits G r St rs z w sign D donor,
  let cmd := wrap_call a q ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let initial := at_host i sigma own h cmd K in
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M q = Some (enc_expression rs z) -> fits_wide z -> fetch M ty = Some (type_value w sign) ->
  Syntax.int_ok w = true ->
  holds_terms (memory (blocks D)) donor rs -> NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  every (fun x => fst x < List.length (Linear.svars St)) rs -> client_at i initial origin ->
  exists es events final f lo hi,
    let result := wide_result lo hi in
    let finish := at_host i sigma own final (k result) K in
    let target := (sigma,Running (k result) K (State M f)) in
    physical_path initial events finish /\ requests es = [] /\ requests events = [] /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) (Normal result) (requests es) /\ n <= f /\ fits_wide lo /\ fits_wide hi.
Proof.
  intros * Model Exp Fit Ty OK Held Small Bounds At.
  pose proof (running_below i sigma own h cmd K M n At) as Below.
  assert (Width : NativeKernelLinear.machine_width w).
  { unfold NativeKernelLinear.machine_width. apply andb_true_iff in OK as [Left Right].
    apply Nat.leb_le in Left,Right. lia. }
  destruct (wrap_to_tail i u sigma own K M n a q ty k ds limits G r St rs z w sign D donor
    Below Model Exp Fit Ty Held Small Bounds) as (c & x & y & ctl & Later & Out & Range).
  destruct (wrap_tail_returns (actual i) M n a q ty w sign x y c k K ctl Below Later Out Ty Width)
    as (f & l & v & Time & Lo & Hi & Done).
  destruct (reads_join _ _ _ _ _ _ _ _ _ _ _ _ _ Range
    (reads_client _ _ _ _ _ _ _ _ _ _ Done) h At) as (es & fs & final & Walk & No & Free & Through & Linked).
  exists es,fs,final,f,l,v.
  split; [exact Walk|]. split; [exact No|]. split; [exact Free|].
  split; [exact Through|]. split; [exact Linked|].
  split; [intros e Bad; discriminate Bad|]. split; [lia|exact (conj Lo Hi)].
Qed.
