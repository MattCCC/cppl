(* A recursive variable that defines an already recorded quotient returns
   to its own selector.  Follow the actual policies, including allocation
   refusals, without assuming the post-state of the table or of the caller. *)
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
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize NativeUnrBufferStack.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTablePathOutcome NativeUnrTableBuildPrefixExit
  NativeUnrTablePathSelector NativeUnrTablePathQuotient NativeUnrTablePathConvertReturn.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_) (only parsing).

Definition no_level E d : ending rv :=
  match serve E d 0 [Text (String.length exhausted)] with
  | Some err => Thrown err
  | None => Normal (rejected (NativeKernelSubtractDiagnostic.malformed exhausted))
  end.

Lemma no_level_exit : forall E a M n k K fail,
  let c := S (S n) in let f := diagnostic_clock E c exhausted in
  fail (malformed_reply exhausted) = exit_scope n
    (CReturn (rejected (NativeKernelSubtractDiagnostic.malformed exhausted))) ->
  passage E (diagnostic_cost c exhausted)
    (Running (report_limit fail) (division_stack n k K) (frame_at a M n false))
    (ends k K (State M f) (no_level E c)).
Proof.
  intros * ReturnError.
  refine (passage_join E _ _ _ [] _
    (report_passage E exhausted (memory (frame_at a M n false)) c (division_stack n k K) fail) _).
  unfold f, diagnostic_clock, diagnostic_result, no_level, division_stack.
  destruct (serve E c 0 _); cbn [ends].
  - refine (crossing E _ (Action Destroy) _ _ [] _ _ _); [exact I|intros; reflexivity|].
    refine (passage_join E [] _ _ [] _ (release_inactive E a M n _ _ _) _).
    refine (crossing E _ (Action Destroy) _ _ [] _ _ _).
    + split; [reflexivity|intros; exact (conj I eq_refl)].
    + intros; reflexivity.
    + unfold frame_at. cbn [born memory next]. apply pass_drop.
      refine (crossing E _ (Action Unwind) _ _ [] _ _ _); [exact I|intros; reflexivity|apply resting].
  - rewrite ReturnError. expose_source. step_control. step_control. unfold close_scope.
    refine (passage_join E [] _ _ [] _ (release_inactive E a M n _ _ _) _).
    step_control. unfold frame_at. cbn [born memory next]. apply pass_leave.
    expose_source. step_control. apply resting.
Qed.

Definition definition_answer i origin first own M k K :=
  exists plan history rho held clock r,
    let target := (rho,ends k K (State M clock) r) in
    let node := response_point (actual i) rho own held k K r 0 in
    followed first history node /\ through_call i origin (table_reply i plan) history target /\
    client_at i node target /\
    (r = Normal (accepted VUnit) \/ (exists err, r = Normal (rejected err) /\ core_error err) \/
       exists e, r = Thrown e).

Lemma definition_limit : forall i origin first pre base sigma own h cmd M n K k fail F L d,
  let node := at_host i sigma own h cmd K in let site := (sigma,Running cmd K (State M n)) in
  followed first pre node -> through_call i origin (table_reply i base) pre site ->
  client_at i node site ->
  paired cmd K (State M n) (report_limit fail) F (State L d) ->
  passage (actual i) (diagnostic_cost d exhausted)
    (Running (report_limit fail) F (State L d))
    (ends k K (State M (diagnostic_clock (actual i) d exhausted)) (no_level (actual i) d)) ->
  definition_answer i origin first own M k K.
Proof.
  intros * Prior Before Seen Run Text.
  destruct (Run i sigma own h Seen) as (es & saved & _ & Walk & Course & At).
  pose proof (keep_course _ _ _ _ _ (course_app _ _ _ _ _ _ _ _ _ _ _ (proj1 Before) (Course _))
    ltac:(intros [Lost|Lost]; discriminate)) as Full.
  set (result := no_level (actual i) d).
  set (clock := diagnostic_clock (actual i) d exhausted).
  destruct (client_progress i origin (pre ++ es) base sigma own saved (report_limit fail)
    F L d k K (State M clock) result _
    Full At Text)
    as (fs & events & final & Cost & Paid & Next & Through & End).
  exists base,((pre ++ es) ++ fs),sigma,final,clock,result. split.
  { eapply follow_part; [exact (follow_client _ _ _ _ _ Prior Walk)|exact (physical_client _ _ _ Next)|].
    now rewrite Cost. }
  split; [exact Through|]. split; [exact End|]. right.
  unfold result,no_level. destruct (serve (actual i) d 0 _) as [err|].
  - right. now exists err.
  - left. exists (NativeKernelSubtractDiagnostic.malformed exhausted). split; [reflexivity|].
    exists 6%Z,exhausted. split; [lia|reflexivity].
Qed.

Lemma no_level_reply : forall i origin first pre base sigma own h M n K a p k op w s x y,
  let c := division_entry a p k in let node := at_host i sigma own h c K in
  let site := (sigma,Running c K (State M n)) in
  followed first pre node -> through_call i origin (table_reply i base) pre site ->
  client_at i node site ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  fetch M (fuel_place a) = Some (enc_fuel 0) ->
  definition_answer i origin first own M k K.
Proof.
  intros * Prior Before Seen Prim Fuel.
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
  destruct division_method_site as (yes & no & rest & Decl).
  destruct (opens_division_exact a M n 0 M p k K op w s x y
    (NativeCxxLogic.fetch_root _ _ _ _ Fuel Low) ltac:(lia) Fuel eq_refl Prim yes no rest Decl)
    as (cmd & Run & fail & -> & Callback).
  exact (definition_limit i origin first pre base sigma own h c M n K k fail
    (division_stack n k K) (memory (frame_at a M n false)) (S (S n)) Prior Before Seen Run
    (no_level_exit (actual i) a M n k K fail (Callback _))).
Qed.

Lemma duplicate_reply : forall i origin first pre base sigma own h M n K a p k op w s x y
    cq A B method j gq tree dt g pending D m slot gen vt ds limits G fuel St mark,
  let c := division_entry a p k in let node := at_host i sigma own h c K in
  let site := (sigma,Running c K (State M n)) in
  followed first pre node -> through_call i origin (table_reply i base) pre site ->
  client_at i node site ->
  variable_link a M D m slot gen vt ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) -> root p <> a ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  Linear.mem_div (Linear.sdivs St) w s (quotient w s x y) = true ->
  In (S mark) (NativeUnrBufferStack.automatics K) ->
  division_use i origin pre base sigma own h M n K a p k fuel w s x y
    cq A B method j gq tree dt g pending ->
  definition_answer i origin first own M k K.
Proof.
  intros * Prior Before Seen Vars Prim Away Model Fit Recorded Slot Use.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model) as (Fuel & _ & Bound).
  destruct fuel as [|r].
  { exact (no_level_reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prior Before Seen Prim Fuel). }
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Below.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  set (resume := fun plan history target => through_call i origin (table_reply i plan) history target).
  assert (Finish : resumes i origin mark resume) by (intros u es z Run _; exact Run).
  destruct (guard_record i origin resume pre base sigma own h M n K a p k (S r) w s x y
    cq A B method j gq tree dt g pending D m slot gen vt fields mark
    Vars (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) Obj (proj1 (primitive_parts _ _ _ _ _ _ _ Prim)) Away
    (NativeCxxLogic.fetch_root _ _ _ _ Prim Below) Fuel ltac:(unfold fuel_bound in Bound; lia) Use Finish Slot)
    as [[Empty _]|[Done|(u & L & Eq & Insert & _)]].
  - discriminate.
  - destruct Done as (plan & history & rho & held & N & clock & z &
      (After & Run & At & _) & _ & Case & [(Body & Debit & Refund)|(L & Fresh)]).
    + rewrite (undo_level _ _ _ _ _ _ _ _ Model Debit) in Refund. injection Refund as <-.
      destruct (join_prefix _ _ _ _ _ _ Prior After) as (fs & -> & Walk).
      exists plan,(pre ++ fs),rho,held,clock,z. split; [exact Walk|]. split; [exact Run|].
      split; [exact At|]. destruct Case as [Yes|No]; [now left|now right; right].
    + destruct (Fresh _ _ _ _ Model Fit) as (Absent & _). congruence.
  - injection Eq as <-. destruct (proj1 Insert _ _ _ _ Model Fit) as (Absent & _). congruence.
Qed.

Definition index_answer i origin first own H finish n K ix :=
  exists plan history rho held clock r,
    let target := (rho,ends (return_index finish n) K (State H clock) r) in
    let node := response_point (actual i) rho own held (return_index finish n) K r 0 in
    followed first history node /\ through_call i origin (table_reply i plan) history target /\
    client_at i node target /\
    (r = Normal (as_index ix) \/
     (exists err, r = Normal (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false err)) /\ core_error err) \/
     exists e, r = Thrown e).

Lemma definition_returns : forall i origin first own nested a ty q finish n f c b sf d ptr H K ix,
  let k := definition_resume nested a ty q finish n f c b sf d in
  fetch H (at_cell c) = Some (V_index ix) ->
  definition_answer i origin first own ((d,ptr) :: H) k (Automatic d :: K) ->
  index_answer i origin first own H finish n K ix.
Proof.
  intros * Read (plan & history & rho & held & clock & r & Prior & Before & Seen & Case).
  assert (Text : exists price next result,
    passage (actual i) price (ends k (Automatic d :: K) (State ((d,ptr) :: H) clock) r)
      (ends (return_index finish n) K (State H next) result) /\
    (result = Normal (as_index ix) \/
     (exists err, result = Normal (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false err)) /\ core_error err) \/
     exists e, result = Thrown e)).
  { destruct Case as [->|[(err & -> & Valid)|(e & ->)]].
    - exists [],(S clock),(Normal (as_index ix)). split; [|now left].
      exact (defined_success (actual i) nested a ty q finish n f c b sf d ptr H clock K ix Read).
    - exists (copy_request err (S clock)),(after err (S clock)),(definition_refused (actual i) clock err).
      split; [exact (defined_failure (actual i) nested a ty q finish n f c b sf d ptr H clock K err Valid)|].
      right. unfold definition_refused. destruct (refusal _ _ _) as [err'|].
      + right. now exists err'.
      + left. now exists err.
    - exists [],clock,(Thrown e). split; [apply pass_drop; apply resting|now right; right; exists e]. }
  destruct Text as (price & next & result & Tail & Outcome).
  destruct (response_progress i origin history plan rho own held k (Automatic d :: K) _ clock r
    (return_index finish n) K (State H next) result price Before Seen Tail)
    as (es & events & saved & Cost & Paid & Walk & Through & End).
  exists plan,(history ++ es),rho,saved,next,result.
  split; [|exact (conj Through (conj End Outcome))].
  eapply follow_part; [exact Prior|exact (physical_client _ _ _ Walk)|now rewrite Cost].
Qed.

(* Keep both quotient and remainder selections. The trace prefix from bound
   fixes the callback of the real Invoke. The untouched automatic index
   and the restored heap are then read on precisely that execution. *)
Lemma division_chosen : forall i origin first pre base sigma own h H d F a n f c b sf ty q finish ix
    op w s x y fuel cq A B method j gq tree dt pending D m slot gen vt ds limits G St initial past close,
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  let resume := fun env => run_statement variable_kind None env SSkip cont in
  let ret := fun v => Leave (Leave (index_exit finish n v)) in
  let cv := conversion_branch definition_test definition_error SSkip in
  let cmd := select_code a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv definition_test definition_error SSkip resume ret in
  let entry := (sigma,Running cmd F (State H (S d))) in
  let node := at_host i sigma own h cmd F in
  let terms := [Syntax.Prim op w s [x;y]] in
  followed first pre node -> through_call i origin (table_reply i base) pre entry ->
  client_at i node entry -> variable_link a H D m slot gen vt ->
  fetch H ty = Some (type_value w s) -> fetch H q = Some (factor_vector terms) ->
  NativeKernelLinear.builder_at H a ds limits G fuel St ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  selected_call i origin pre base sigma own h H (S d) F a b cmd q ix w s terms fuel
    cq A B method j gq tree dt pending D m slot gen vt ds limits G St initial past close ->
  exists cl es saved g,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (S d,Cell 0 (VPtr (Some p))) :: H in
    let n' := selector_clock (S d) op in let L := Automatic (S d) :: F in
    let k := definition_resume true a ty q finish n f c b sf (S d) in
    let call := division_entry a p k in let dst := (sigma,Running call L (State N n')) in
    followed first (pre ++ es) (at_host i sigma own saved call L) /\
    through_call i origin (table_reply i base) (pre ++ es) dst /\
    client_at i (at_host i sigma own saved call L) dst /\
    linked (Site (divisions_field a) cq A B method j) saved gq tree dt g /\
    variable_link a N D m slot gen vt /\
    fetch N p = Some (NativeKernelLinear.enc_prim op w s [x;y]) /\ root p <> a /\
    NativeKernelLinear.builder_at N a ds limits G fuel St /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinearValues.key_fits (quotient_key w s x y) /\
    division_use i origin (pre ++ es) base sigma own saved N n' L a p k fuel w s x y
      cq A B method j gq tree dt g pending /\
    unit_response i origin (pre ++ es) base sigma own saved N n' a 449
      [RLoc p] k L ds limits G fuel (division_post ds limits G St w s x y) close.
Proof.
  intros * Prior Before Seen Vars Ty Factors Model Ops Select.
  assert (Split : branch w s terms = Divide op x y).
  { unfold branch,terms. rewrite Nat.eqb_refl. destruct Ops as [->| ->]; destruct s; reflexivity. }
  unfold selected_call in Select. rewrite Split in Select.
  destruct Select as (_ & cl & k & es & saved & g & Look & Quiet & Walk &
     Full & At & Link & (_ & Term & _) & Use & _ & Built & OK & Fit & _ & Response).
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
  rewrite NativeCxxLogic.fetch_there in Term by exact (Nat.lt_neq _ _ (Low _ _ Look)).
  destruct (pointed_builder H (S d) a b cl ds limits G fuel St op w s [x;y] Low Model Term Look)
    as (_ & Away & Prim).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Older.
  pose proof (proj1 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model)) as Fuel.
  pose proof (source_suffix _ _ _ _ _ (proj1 Before) _ _ (proj1 Full)) as Taken.
  destruct (selection_client_exact i (table_reply i base) sigma own h a (at_cell c) (at_cell f)
    (at_cell (S n)) (RClass 9%positive) ty q (at_cell b) (at_cell sf) variable_kind None
    cv definition_test definition_error SSkip resume ret H (S d) F cl op w s x y _ fields fuel es sigma k
    Seen Look Term Factors Ty Obj Fuel Prim Ops Taken) as (-> & _).
  exists cl,es,saved,g. split; [exact (follow_client _ _ _ _ _ Prior Walk)|].
  split; [exact Full|]. split; [exact At|]. split; [exact Link|]. split.
  - destruct Vars as (Table & Bound & Earlier). split; [exact Table|]. split; [exact Bound|].
    now rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Older).
  - exact (conj Prim (conj Away (conj Built (conj OK (conj Fit (conj Use Response)))))).
Qed.

Theorem variable_without_division : forall i origin first pre base sigma own h H d F a n f c b sf ty q finish ix
    op w s x y fuel cq A B method j gq tree dt pending D m slot gen vt ds limits G St initial past close,
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  let resume := fun env => run_statement variable_kind None env SSkip cont in
  let ret := fun v => Leave (Leave (index_exit finish n v)) in
  let cv := conversion_branch definition_test definition_error SSkip in
  let cmd := select_code a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv definition_test definition_error SSkip resume ret in
  let entry := (sigma,Running cmd F (State H (S d))) in
  let node := at_host i sigma own h cmd F in
  let terms := [Syntax.Prim op w s [x;y]] in
  followed first pre node -> through_call i origin (table_reply i base) pre entry ->
  client_at i node entry -> variable_link a H D m slot gen vt ->
  fetch H (at_cell c) = Some (V_index ix) ->
  fetch H ty = Some (type_value w s) -> fetch H q = Some (factor_vector terms) ->
  NativeKernelLinear.builder_at H a ds limits G fuel St ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  (fuel = 0 \/ Linear.mem_div (Linear.sdivs St) w s (quotient w s x y) = true) ->
  selected_call i origin pre base sigma own h H (S d) F a b cmd q ix w s terms fuel
    cq A B method j gq tree dt pending D m slot gen vt ds limits G St initial past close ->
  index_answer i origin first own H finish n F ix.
Proof.
  intros * Prior Before Seen Vars Read Ty Factors Model Ops Recorded Select.
  destruct (division_chosen i origin first pre base sigma own h H d F a n f c b sf ty q finish ix
    op w s x y fuel cq A B method j gq tree dt pending D m slot gen vt ds limits G St initial past close
    Prior Before Seen Vars Ty Factors Model Ops Select)
    as (cl & es & saved & g & Path & Full & At & _ & New & Prim & Away & Built & _ & Fit & Use & _).
  refine (definition_returns i origin first own true a ty q finish n f c b sf (S d)
    (Cell 0 (VPtr (Some (prim_at (at_cell b) (generation cl))))) H F ix Read _).
  destruct Recorded as [->|Recorded].
  { exact (no_level_reply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      Path Full At Prim
      (proj1 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Built))). }
  eapply duplicate_reply with (mark := d) (D := D) (m := m) (slot := slot) (gen := gen) (vt := vt);
    [exact Path|exact Full|exact At|exact New|exact Prim|exact Away|exact Built|
     exact Fit|exact Recorded|exact (or_introl eq_refl)|exact Use].
Qed.

Theorem variable_duplicate : forall i origin first pre base sigma own h H d F a n f c b sf ty q finish ix
    op w s x y fuel cq A B method j gq tree dt pending D m slot gen vt ds limits G St initial past close,
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  let resume := fun env => run_statement variable_kind None env SSkip cont in
  let ret := fun v => Leave (Leave (index_exit finish n v)) in
  let cv := conversion_branch definition_test definition_error SSkip in
  let cmd := select_code a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None cv definition_test definition_error SSkip resume ret in
  let entry := (sigma,Running cmd F (State H (S d))) in
  let node := at_host i sigma own h cmd F in
  let terms := [Syntax.Prim op w s [x;y]] in
  followed first pre node -> through_call i origin (table_reply i base) pre entry ->
  client_at i node entry -> variable_link a H D m slot gen vt ->
  fetch H (at_cell c) = Some (V_index ix) ->
  fetch H ty = Some (type_value w s) -> fetch H q = Some (factor_vector terms) ->
  NativeKernelLinear.builder_at H a ds limits G fuel St ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  Linear.mem_div (Linear.sdivs St) w s (quotient w s x y) = true ->
  selected_call i origin pre base sigma own h H (S d) F a b cmd q ix w s terms fuel
    cq A B method j gq tree dt pending D m slot gen vt ds limits G St initial past close ->
  index_answer i origin first own H finish n F ix.
Proof.
  intros * Prior Before Seen Vars Read Ty Factors Model Ops Recorded Select.
  exact (variable_without_division i origin first pre base sigma own h H d F a n f c b sf ty q finish ix
    op w s x y fuel cq A B method j gq tree dt pending D m slot gen vt ds limits G St initial past close
    Prior Before Seen Vars Read Ty Factors Model Ops (or_intror Recorded) Select).
Qed.
