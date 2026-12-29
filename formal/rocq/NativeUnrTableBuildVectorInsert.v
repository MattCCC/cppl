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
  NativeKernelLinearValueModel NativeKernelLinearConversion NativeKernelLinearTranslation.
From CppL Require NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferActive.
From CppL Require Import NativeUnrTablePathReturn NativeUnrTablePathOutcome NativeUnrTablePathGuard.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

From CppL Require Import NativeUnrTableBuildVectorWrite NativeUnrTableBuildVector NativeUnrTableVariableReturn NativeUnrBufferReview
  NativeUnrTableVariableUnwind NativeUnrTableVariableLayout NativeUnrTableVariableFailure
  NativeUnrTableBuildLinks NativeUnrTableBuildCacheRestore NativeUnrTableVariableBound
  NativeUnrTableVariableInsertion NativeUnrTableVariableEntry NativeUnrTableVariableSearch
  NativeUnrTablePathBound NativeUnrTablePathConversion NativeUnrTablePathContinuation
  NativeUnrTablePathDuplicate NativeUnrTablePathRanges NativeUnrTableValueLookup
  NativeUnrTableBuildPrefixExit NativeUnrTablePathSelector NativeUnrTableVariableResult.
From CppL Require Import NativeUnrTableRangeSteps.
Import BodySteps.
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation temp_args a p t :=
  [RLoc (at_cell a);RLoc (NativeCxxValue.member p F_type);RVal (factor_vector [t])].
Local Abbreviation vector_heap M n t := ((S n,Cell 0 (factor_vector [t])) :: M).

Local Abbreviation frame_heap a M clock := (memory (frame_at a M clock true)).
Local Abbreviation drop_vector := (fun z => Leave (Return z)).
Local Abbreviation keeping i origin :=
  (fun plan es target => through_call i origin (table_reply i plan) es target).
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.
Local Abbreviation pending_vector n v := (leave_scope drop_vector (S (S n)) (CReturn v)).
Local Abbreviation short_vector n := (short_stack (S (S n)) [Automatic (S n)]).

(* A hit, a full table and the depth diagnostic leave the tables untouched.
   All three paths return through the destructor and the same vector slot. *)
Lemma vector_release : forall i sigma own h k K M n a p ds limits G budget St w s t
    slot gen cq gq xc xg rc rg history base picks saved L d v cmd F H,
  let c := Invoke 443 (temp_args a p t) k in
  let site := (sigma,Running c K (State M (S n))) in let first := at_host i sigma own h c K in
  let start := S (S n) in let R := memory (frame_at a L start (has_level budget)) in
  let cfg := Running (pending_vector n v) (short_vector n) (State R d) in
  let node := under_caller k K (picks,cfg) in
  let here := (picks,Running cmd F (State H d)) in let prev := at_host i picks own saved cmd F in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits t ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  a < S n -> took_level a (vector_heap M n t) budget L ->
  followed first history prev -> through_call i site (table_reply i base) history here ->
  client_at i prev here -> passage (actual i) [] (snd here) (snd node) ->
  vector_result i sigma own h k K M n a p ds limits G budget St w s t slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Well At Builder Ty Away OK Fit Links Low Take Prior Start ReadyAt Pass.
  destruct (client_progress i site history base picks own saved cmd F H d (fun _ => pending_vector n v)
    (short_stack start (singleton_stack n k K)) (State R d) (Normal (RVal VUnit)) [] Start ReadyAt Pass)
    as (es & events & entry & Cost & Paid & Path & Prefix & Seen).
  set (point := staged i picks own entry (snd node)).
  assert (Reached : followed first (history ++ es) point).
  { eapply follow_part; [exact Prior|exact (physical_client _ _ _ Path)|now rewrite Cost]. }
  destruct (vector_stack [] n (Caller k :: K)) as (Slot & No & Stack).
  assert (Ready : route cfg).
  { refine (scoped_remainder i k K picks cfg point Ow Seen (conj Stack _)).
    exact (vector_return_scope n 0 0 0 0 v). }
  destruct (vector_suffix i sigma own h k K M n a p ds limits G budget St w s t
    (history ++ es) base picks cfg entry Ow Well At Builder Ty Away OK Fit Prefix Seen Slot I Ready)
    as (suffix & tau & held & u & out & Walk & Run & Back & Local & Move & Time & Post).
  assert (Finish : passage (actual i) [] cfg (Stopped (Returned (State M d) v))).
  { unfold cfg,short_stack. expose_source. step_control. step_control. unfold close_scope.
    destruct budget as [|r].
    - change (L = vector_heap M n t) in Take. subst L.
      refine (passage_join _ [] _ _ [] _ (release_inactive (actual i) a _ start _ _ _) _).
      step_control. unfold R,frame_at. cbn [born memory next]. apply pass_leave.
      expose_source. apply pass_leave. step_control. apply resting.
    - assert (B : NativeKernelLinear.builder_at (vector_heap M n t) a ds limits G (S r) St).
      { eapply NativeKernelLinearConstraints.builder_at_extends; [exact Builder|].
        eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|
          exact (running_below _ _ _ _ _ _ _ _ At)|lia]. }
      pose proof (undo_level _ _ _ _ _ _ _ _ B Take) as Undo.
      pose proof (proj2 (NativeKernelLinearMembers.level_assigned _ _ r _ Take)) as Level.
      refine (passage_join _ [] _ _ [] _ (release_fuel (actual i) a _ start _ r _ _ _ ltac:(lia) Level Undo) _).
      step_control. unfold R,frame_at. cbn [born memory next]. apply pass_leave.
      expose_source. apply pass_leave. step_control. apply resting. }
  destruct (local_path_result i (combine_turns node base (turn (actual i))) picks cfg
    suffix tau u out [] _ (Normal v) Local Finish) as (_ & -> & -> & _).
  exists (combine_turns node base (turn (actual i))),((history ++ es) ++ suffix),tau,held,(State M d),(Normal v).
  split; [exact (follow_client _ _ _ _ _ Reached Walk)|]. split; [exact Run|]. split; [exact Back|].
  split; [exact Move|]. split; [exact Time|]. split; [exact Post|]. intros. exact Links.
Qed.
Lemma vector_report : forall i sigma own h k K M n a p ds limits G budget St w s t
    slot gen cq gq xc xg rc rg history base picks saved L d locals H msg fail v,
  let c := Invoke 443 (temp_args a p t) k in
  let site := (sigma,Running c K (State M (S n))) in let first := at_host i sigma own h c K in
  let start := S (S n) in let R := memory (frame_at a L start (has_level budget)) in
  let stack := short_stack start (singleton_stack n k K) in let F := map Automatic locals ++ stack in
  let cmd := diagnostic msg fail in let here := (picks,Running cmd F (State H d)) in
  let point := at_host i picks own saved cmd F in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits t ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  a < S n -> took_level a (vector_heap M n t) budget L ->
  followed first history point -> through_call i site (table_reply i base) history here ->
  client_at i point here ->
  passage (actual i) [] (Running (fail (malformed_reply msg)) F (State H (S (S d))))
    (Running (pending_vector n v) stack (State R (S (S d)))) ->
  vector_result i sigma own h k K M n a p ds limits G budget St w s t slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Well At Builder Ty Away OK Fit Links Low Take Prior Start Ready Pass.
  destruct (client_progress i site history base picks own saved cmd F H d fail F _ _ _ Start Ready
    (report_passage (actual i) msg H d F fail))
    as (es & events & entry & Cost & Paid & Path & Prefix & Seen).
  pose proof (follow_part _ _ _ es _ _ Prior (physical_client _ _ _ Path) (eq_trans Paid (eq_sym Cost))) as Reached.
  unfold diagnostic_result,diagnostic_clock in Prefix,Seen,Reached.
  destruct (serve (actual i) d 0 _) as [err|].
  - assert (Frames : F = (map Automatic locals ++ short_vector n) ++ Caller k :: K).
    { unfold F,stack. rewrite <- app_assoc. reflexivity. }
    rewrite Frames in Prefix,Seen,Reached.
    exact (vector_throw i sigma own h k K M n a p ds limits G budget St w s t slot gen cq gq xc xg rc rg
      (history ++ es) base picks locals err (State H (S d)) entry Ow Well At Builder Ty Away OK Fit
      Reached Prefix Seen).
  - exact (vector_release i sigma own h k K M n a p ds limits G budget St w s t slot gen cq gq xc xg rc rg
      (history ++ es) base picks entry L (S (S d)) v _ F H Ow Well At Builder Ty Away OK Fit Links Low Take
      Reached Prefix Seen Pass).
Qed.

Lemma vector_insert : forall i sigma own h k K M n a p ds limits G r St w s op lhs rhs
    D m slot gen vt cq gq tree dt g A B method j X mx xc xg xt C mc rc rg ct
    plan history picks entry L f clock tail,
  let t := Syntax.Prim op w s [lhs;rhs] in
  let c := Invoke 443 (temp_args a p t) k in
  let site := (sigma,Running c K (State M (S n))) in let first := at_host i sigma own h c K in
  let ty := NativeCxxValue.member p F_type in let q := at_cell (S n) in
  let arg := temporary p (S n) in let start := S (S n) in
  let V := vector_heap M n t in let idx := S clock in
  let N := (f,Cell 0 (enc_typed w s t)) :: frame_heap a L start in
  let F := Automatic f :: short_stack start (singleton_stack n k K) in
  let act := on_miss a arg start f tail in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M ty = Some (type_value w s) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinearValues.key_fits (w,s,t) ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  Linear.mem_div (Linear.sdivs St) w s (quotient w s lhs rhs) = true ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  a < S n -> start < f -> f < idx -> took_level a V (S r) L ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) ->
  NativeKernelLinear.builder_at N a ds limits G r St ->
  fetch N ty = Some (type_value w s) -> root p <> f ->
  fetch N q = Some (factor_vector [t]) -> NativeUnrBufferHost.whole own q = false ->
  Linear.find_var (Linear.svarmap St) w s t = None ->
  followed first history (at_host i picks own entry act F) ->
  carrying i site plan history picks own entry act F N clock
    a 0 D m slot gen vt cq gq tree dt g A B method j ->
  vector_result i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Well At Builder Ty Away OK Fit Ops Recorded Cache Ranges Links Low High Later Take
    Site Active TypeAt Previous Factors Proper Missing Prior Current.
  destruct (variable_command a arg start f idx) as (test & ok & bad & result & yes & no & Branch & Code).
  rewrite Branch in Site. injection Site as <-.
  set (cv := conversion_branch test ok bad).
  set (rest := SSeq (division_selection cv result yes no) final_index).
  destruct (proj1 (proj2 (proj2 (proj2 Current)))) as (xs & Get & _).
  set (P := new_local N idx xs). set (stack := Automatic idx :: F).
  set (reg := registration_command a arg start f idx cv result yes no final_index).
  change (registered_at a arg start f rest idx = reg) in Code.
  destruct (index_path_exact i site plan history picks own entry F N clock
    a 0 D m slot gen vt cq gq tree dt g A B method j arg start f rest xs (registered_at a arg start f rest idx)
    Current Get (fun _ => resting _ _))
    as [(es & events & held & fail & Cost & Free & Walk & Run & Seen & Exit)|
       (Fits & _ & es & events & saved & Quiet & Free & Prefix & Live)].
  { refine (vector_report i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg
      (history ++ es) plan picks held L (S clock) [f] N full_message fail
      (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false (NativeKernelSubtractDiagnostic.malformed full_message)))
      Ow Well At Builder Ty Away OK (proj2 Fit) Links Low Take _ Run Seen _).
    - eapply follow_part; [exact Prior|exact (physical_client _ _ _ Walk)|now rewrite Free].
    - unfold malformed_reply,NativeKernelSubtractDiagnostic.malformed. rewrite Exit.
      apply pass_leave. apply resting. }
  rewrite Code in Prefix,Live.
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Current))) as Before.
  assert (Extend : NativeCxxLogic.extends N P).
  { unfold P,new_local. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Before|lia]. }
  assert (Still : NativeKernelLinear.builder_at P a ds limits G r St)
    by (eapply NativeKernelLinearConstraints.builder_at_extends; eassumption).
  refine (vector_written i sigma own h k K M n a p ds limits G r St w s op lhs rhs
    D m slot gen vt cq gq tree dt g A B method j X mx xc xg xt C mc rc rg ct
    plan (history ++ es) picks saved L f clock xs test ok bad result yes no
    Ow Well At Builder Ty Away OK (proj2 Fit) Ops Recorded Cache Ranges Low High Later Take Fits Branch _ Live _).
  { eapply follow_part; [exact Prior|exact (physical_client _ _ _ Prefix)|now rewrite Quiet]. }
  exact (register_factors_exact i site plan (history ++ es) picks own saved P (S idx) stack
    a idx f (at_cell (S start)) (RClass 9%positive) ty q variable_kind None test ok bad result yes no SSkip
    (after_selected a arg start f final_index idx) (index_exit drop_vector start) w s [t] (List.length xs)
    D m method j slot gen vt ds limits G r St cq A B method j gq tree dt g xs start (keeping i site) Live Still
    (NativeCxxLogic.fetch_extends _ _ _ _ TypeAt Extend) Away Previous
    (NativeCxxLogic.fetch_extends _ _ _ _ Factors Extend)
    ltac:(change (S n <> a);lia) ltac:(change (S n <> f);lia) Proper OK
    (NativeCxxLogic.fetch_extends _ _ _ _ (NativeCxxLogic.fetch_here _ _ _ [] _) Extend)
    (NativeCxxLogic.fetch_here _ _ _ [] _) Fits Fit (NativeCxxLogic.fetch_extends _ _ _ _ Get Extend)
    eq_refl Missing ltac:(lia) (fun _ _ _ run _ => run) (or_intror (or_intror (or_introl eq_refl)))).
Qed.
