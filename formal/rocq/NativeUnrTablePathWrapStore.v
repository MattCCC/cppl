(* Carry the same caller and stack through Term::primitive, the append
   and the copy of the operand. No table is copied on a failed append. *)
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

Definition append_store i c xs (M N : NativeCxxLogic.heap) :=
  match serve (actual i) c 0 (variable_cost xs) with Some _ => M | None => N end.

Lemma append_issued : forall i a fields k K M N c xs cls,
  fetch M (at_cell a) = Some (VObj C_Builder cls) ->
  fetch M (variables_at a) = Some (variables xs) ->
  assign true M (variables_at a) (appended xs fields) = Some N ->
  passage (actual i) [(c,0,variable_cost xs)]
    (Running (variable_push a fields k) K (State M c))
    (ends k K (State (append_store i c xs M N) (S c)) (granted i c (variable_cost xs))).
Proof.
  intros * Builder Read Put.
  destruct (variable_member a fields k) as (f & -> & Step).
  eapply pass_inside_load; [exact Read|reflexivity|intros Bad; discriminate|].
  rewrite Step. apply pass_acquire. cbn [next]. unfold append_store,granted.
  destruct (serve _ _ 0 _); [apply resting|].
  unfold variable_write. eapply pass_write; [exact Builder|reflexivity|exact Put|apply resting].
Qed.

Definition wrap_trace i entry first plan sigma own K M a n p f d put lo hi j cont c w s x expr
    ds limits G r St var rs z (done : closing) :=
  let next := reduced_source a n p f d put lo hi j cont in
  let index := List.length (Linear.svars St) in
  let copy := serve (actual i) (S c) 0 (wrap_copy x) in
  let tick := quotient_cell c in
  match copy with
  | Some e => exists history held,
      gate_end i entry first own done plan history sigma held Return K M (S (S c)) (Thrown e)
  | None =>
      exists history held xs cell,
        let N := update a cell M in
        let result := granted i tick (variable_cost xs) in
        let passed := append_store i tick xs M N in
        let U := with_wrap St w s x expr in
        List.length xs = index /\ fetch M (variables_at a) = Some (variables xs) /\
        gate_end i entry first own done plan history sigma held (fun _ => next) K passed (S tick) result /\
        match result with
        | Thrown _ => passed = M
        | Normal _ => passed = N /\ NativeKernelLinear.builder_at N a ds limits G r U /\
            lookup d N = Some (Cell 0 (operand_box true (enc_expression rs z))) /\
            forall store vs tree,
              spot_fetch store vs = Some (expression_at tree z) -> NativeCxxValue.next (client store) = S tick ->
              holds_terms (memory (blocks store)) tree rs ->
              NativeCxxLogic.below (NativeCxxValue.next (blocks store)) (memory (blocks store)) ->
              reduction_result i entry first plan sigma own K N a d cont rs z index w expr
                ds limits G r U var done j put (S tick) store vs tree
        end
  end.

Theorem push_wrap : forall i entry first plan head sigma own h K M a n p f d put lo hi j cont c
    w s x expr ds limits G r St var rs z l u done stamp,
  let cmd := push_source a n p f d put lo hi j cont in
  let node := at_host i sigma own h cmd K in let site := (sigma,Running cmd K (State M c)) in
  let index := List.length (Linear.svars St) in
  following first head node -> through_call i entry (table_reply i plan) head site ->
  client_at i node site -> resumes i entry stamp done -> anchored stamp K ->
  a < d -> a < j -> root p <> a -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (at_cell (S d)) = Some (enc_expression [(var,1%Z)] 0) -> fits_index var ->
  fetch M (at_cell j) = Some (V_index index) -> fits_index index ->
  lookup d M = Some (Cell 0 (operand_box true (enc_expression rs z))) ->
  fetch M p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) ->
  expr_same rs z expr -> rows_fit rs -> fits_wide z -> Linear.bounded index expr ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.machine_width w -> NativeKernelTrees.term_fits x ->
  wrap_read put M lo hi l u -> fits_wide l -> fits_wide u ->
  wrap_trace i entry first plan sigma own K M a n p f d put lo hi j cont c w s x expr
    ds limits G r St var rs z done.
Proof.
  intros i entry first plan head sigma own h K M a n p f d put lo hi j cont c
    w s x expr ds limits G r St var rs z l u done stamp cmd node site index.
  intros Prior Run At Finish Slot Low Later Apart Builder Read Fit Key Index CellAt Prim
    Same Rows Constant Bound OK Width Term Hint LowFit HighFit.
  destruct (wrap_variable _ _ _ _ _ _ _ _ _ _ expr _ _ Builder Index OK Term LowFit HighFit)
    as (xs & cons & dis & cell & System & Vars & Size & Put & Updated).
  assert (Target : fetch M (target_place p) = Some (type_value w s))
    by (eapply NativeCxxLogic.fetch_member; [exact Prim|reflexivity]).
  assert (Vector : fetch M (NativeCxxValue.member p F_arguments) = Some (Factory.arg_value [x]))
    by (eapply NativeCxxLogic.fetch_member; [exact Prim|reflexivity]).
  destruct (before_factory i a n p f d put lo hi j cont K M c w s x xs cons dis l u
    System Target Vector Term Hint LowFit HighFit) as (call & Before & After).
  set (invoke := Invoke 235 (factory_id w s x) call).
  destruct (client_progress i entry head plan sigma own h cmd K M c (fun _ => invoke) K
    (State M (S (S c))) (granted i (S c) (wrap_copy x)) _ Run At Before)
    as (es & path & saved & Cost & Paid & Walk & Through & Ready).
  pose proof (extend_part _ _ _ _ _ _ Prior (physical_client _ _ _ Walk) (eq_trans Paid (eq_sym Cost))) as First.
  unfold wrap_trace,granted in First,Through,Ready |- *.
  destruct (serve (actual i) (S c) 0 (wrap_copy x)) as [e|] eqn:Serve.
  - exists (head ++ es),saved. split; [exact First|]. split; [exact Through|]. split; [exact Ready|].
    exact (Finish _ _ _ Through Slot).
  - destruct (Factory.build_primitive M (S (S c)) K call Syntax.OConvert w s [x] i sigma own saved Ready)
      as (fs & carried & Quiet & Done & Action & Here).
    pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ (proj1 Through) (Action _)) as Course.
    pose proof (keep_course _ _ _ _ _ Course ltac:(intros [Lost|Lost]; discriminate)) as Whole.
    pose proof (extend_client _ _ _ _ _ First Done) as Second.
    set (tick := quotient_cell c). set (N := update a cell M).
    set (ret := after_wrap_push a n p f d put lo hi j cont).
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (cls & Get).
    pose proof (append_issued i a _ ret K _ _ tick _ cls Get Vars Put) as Append.
    pose proof (passage_join _ _ _ _ _ _ After Append) as Tail.
    destruct (client_progress i entry ((head ++ es) ++ fs) plan sigma own carried
      (call (RVal (enc_of_term (wrap_prim w s x)))) K M tick ret K
      (State (append_store i tick xs M N) (S tick)) (granted i tick (variable_cost xs))
      _ Whole Here Tail) as (ns & events & held & Bill & Due & Move & Last & End).
    pose proof (extend_part _ _ _ _ _ _ Second (physical_client _ _ _ Move) (eq_trans Due (eq_sym Bill))) as Final.
    exists (((head ++ es) ++ fs) ++ ns),held,xs,cell.
    split; [exact Size|]. split; [exact Vars|].
    split.
    { split; [exact Final|]. split; [exact Last|]. split; [exact End|].
      apply (Finish _ _ _ Last). destruct (granted i tick (variable_cost xs)); exact Slot. }
    unfold append_store. destruct (serve (actual i) tick 0 (variable_cost xs)) as [err|] eqn:Granted; [reflexivity|].
    split; [reflexivity|]. split; [exact Updated|].
    unfold append_store,granted in Last,End,Final. rewrite Granted in Last,End,Final.
    destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
      as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & _).
    assert (Stored : lookup d N = Some (Cell 0 (operand_box true (enc_expression rs z)))).
    { unfold N. rewrite (NativeCxxFrames.lookup_update _ _ _ _ _ Look).
      rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_sym _ _ (Nat.lt_neq _ _ Low))). exact CellAt. }
    split; [exact Stored|]. intros store vs tree Pool Time Held Below.
    eapply (copy_operand i _ _ _ _ sigma own held K N a d cont rs z index w s expr
      ds limits G r _ var done stamp n p f put lo hi j _ store vs tree)
      ; [exact Final|exact Last|exact End|exact Finish|exact Slot|exact Low|exact Updated| |exact Fit|
         |exact Index|exact Stored| |exact Same|exact Rows|exact Constant|exact Bound|exact Width|exact Pool|exact Time|
        exact Held|exact Below].
    + unfold N. rewrite (NativeKernelLinearConstraints.fetch_update_away _ _ _ _ _ Look)
        by (change (S d <> a);lia). exact Read.
    + unfold N. rewrite (NativeKernelLinearConstraints.fetch_update_away _ _ _ _ _ Look)
        by (change (j <> a);lia). exact Key.
    + unfold N. rewrite (NativeKernelLinearConstraints.fetch_update_away _ _ _ _ _ Look)
        by exact Apart. exact Target.
Qed.
