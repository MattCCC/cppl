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
From CppL Require NativeUnrTableParked NativeUnrTableLibrary NativeUnrTableClone NativeKernelOrderedTableCopy
  NativeKernelOrderedTableRotate LinearCanonical NativeUnrTableEnds.
From CppL Require Import NativeUnrTableSubtractCopy NativeUnrTableSubtractRelease.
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

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation term_need := ([Row (i_key T_terms) (i_value T_terms)]).

Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).


Local Abbreviation converted x y := (NativeCxxInteger.convert (KI 128) (x-y)).
Local Abbreviation fits x y := (NativeCxxInteger.in_kind (KI 128) (x-y)).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation charged := NativeUnrTableStack.charged.

Definition physical_leave E full cq t rs (result : ending rv) :=
  match result with
  | Normal (RVal (VExp _ _ true v)) =>
      exists k, v = enc_expression rs k /\ transferred E full cq t rs k
  | Normal (RVal v) => released E full cq t (Normal (HVal v))
  | Thrown e => released E full cq t (Thrown e)
  | _ => False
  end.

Lemma final_storage : forall E h cq t keys rs x y result,
  natural_table T_terms h cq 0 t keys -> holds_terms (memory (blocks h)) t rs ->
  outcome_for rs x y result -> physical_leave E h cq t rs result.
Proof.
  intros * Table Held. destruct result as [v|err].
  - intros [[_ ->]|[->|[_ ->]]].
    + exists (x-y)%Z. split; [reflexivity|exact (transfer_result _ _ _ _ _ _ _ Table Held)].
    + exact (release_result E _ _ _ _ _ (Normal (HVal _)) Table Held).
    + exact (release_result E _ _ _ _ _ (Normal (HVal _)) Table Held).
  - intros _. exact (release_result E _ _ _ _ _ (Thrown err) Table Held).
Qed.

(* Both the physical copy and the source request are taken at the
   client's clock. The donor's read-only header is projected into
   the iterator site, including when both arguments name the same
   Expression. The copy's fresh header is the receiver of the writes. *)
Definition after_copy E n lhs x y ready result :=
  match copy_refusal E n lhs x with
  | Some err => result = Thrown err
  | None =>
      exists start cq full t keys rs,
        ready = ready_header start cq /\
        natural_table T_terms full cq 0 t keys /\
        holds_terms (memory (blocks full)) t rs /\
        outcome_for rs x y result /\ physical_leave E full cq t rs result
  end.

Theorem subtract_invoked : forall i u sigma own h K M n p q lhs rhs x y ret
    store vs left right D,
  let cmd := Invoke 462 [RLoc p;RLoc q] ret in
  let origin := (sigma,Running cmd K (State M n)) in
  let initial := at_host i sigma own h cmd K in
  fetch M p = Some (enc_expression lhs x) -> fetch M q = Some (enc_expression rhs y) ->
  spot_fetch store vs = Some (expression_at left x) -> next (client store) = n ->
  holds_terms (memory (blocks store)) left lhs ->
  NativeCxxLogic.below (next (blocks store)) (memory (blocks store)) ->
  holds_terms (memory (blocks D)) right rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  fits_wide y -> client_at i initial origin ->
  exists ready es events final f result,
    let target := (sigma,ends ret K (State M f) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    copied_to (actual i) store vs left lhs x ready /\
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) result (requests es) /\
    after_copy (actual i) n lhs x y ready result.
Proof.
  intros * Left Right Get Clock Lhs Low Rhs Bound Y At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Old.
  destruct (copy_result (actual i) _ _ _ _ _ Get Lhs Low) as [ready Copy].
  pose proof Copy as (copy_events & ns & CopyRun & CopySafe & Paid & Outcome).
  rewrite Clock in Outcome.
  pose proof (begin_subtract (actual i) M n p q lhs rhs x y ret K Left Right) as Begin.
  assert (Before : through_call i origin (table_reply i u) [] origin).
  { apply keep_course; [constructor|intros [Bad|Bad]; discriminate]. }
  set (a := copied_clock n lhs x) in *.
  destruct (copy_refusal (actual i) n lhs x) as [e|] eqn:Serve.
  - assert (Unwind : passage (actual i) [] (Unwound e (Caller ret :: K) (State M a))
        (Unwound e K (State M a))).
    { refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros; reflexivity]. }
    pose proof (passage_join _ _ _ _ _ _ Begin Unwind) as Refused. rewrite app_nil_r in Refused.
    destruct (client_progress i origin [] u sigma own h cmd K M n ret K (State M a) (Thrown e)
        _ Before At Refused) as (es & events & final & Cost & Bill & Walk & Through & Back).
    exists ready,es,events,final,a,(Thrown e).
    split; [exact Copy|]. split; [exact (physical_client _ _ _ Walk)|]. split; [now rewrite Cost|].
    split; [exact Through|]. split; [exact Back|].
    split; [|unfold after_copy; now rewrite Serve].
    rewrite Cost. intros err Eq _. injection Eq as <-.
    unfold copy_refusal in Serve. unfold copy_questions.
    destruct (owns_storage (enc_expression lhs x)); [|discriminate].
    do 3 eexists. split; [left; reflexivity|exact Serve].
  - destruct Outcome as (fresh & cq & tree & Ready & Cost & Copied & Table & Rows).
    set (N := working a M 0 lhs x). set (F := result_stack a ret K).
    set (run := terms_range a p q (range_ret a p q)).
    destruct (client_progress i origin [] u sigma own h cmd K M n (fun _ => run) F (State N (S a))
        (Normal (RVal VUnit)) _ Before At Begin)
      as (prefix & first & held & Free & FFree & Walk & Pre & Next).
    pose proof (local_header _ _ _ Rhs (unique_terms _ _ _ Rhs) Bound) as Donor.
    destruct Donor as (_ & _ & Input & _ & B).
    pose proof Rhs as (_ & _ & _ & Here & Fit & _).
    pose proof Lhs as (_ & _ & _ & _ & Valid & _).
    assert (Live : NativeCxxLogic.below a M).
    { apply (NativeCxxLogic.below_later _ _ _ Old). unfold a, copied_clock.
      destruct (owns_storage _); [apply Nat.le_succ_diag_r|apply le_n]. }
    destruct (close_range i u sigma own held K M a x p q cq 0 _ _ _ _ right rhs y fresh tree
      (map fst lhs) lhs ret Live Right B Input Here Fit Y Table Rows Valid Next)
      as (es & events & final & f & full & out & keys & rs & result &
          Run & Same & Through & Back & Charge & End & Written & Values & Last).
    exists ready,(prefix ++ es),(first ++ events),final,f,result.
    split; [exact Copy|]. split; [exact (physical_join _ _ _ _ _ (physical_client _ _ _ Walk) Run)|].
    split; [exact (charges_app _ _ _ _ (eq_trans FFree (eq_sym Free)) Same)|].
    split.
    { apply keep_course; [eapply course_app; [exact (proj1 Pre)|exact (proj1 Through)]
      |intros [Bad|Bad]; destruct result; discriminate]. }
    split; [exact Back|]. split; [now apply paid_tail|].
    unfold after_copy. rewrite Serve.
    exists fresh,cq,full,out,keys,rs. split; [exact Ready|]. split; [exact End|].
    pose proof (held_table _ _ _ _ _ _ End Written Values) as Kept.
    split; [exact Kept|]. split; [exact Last|exact (final_storage _ _ _ _ _ _ _ _ _ End Kept Last)].
Qed.
