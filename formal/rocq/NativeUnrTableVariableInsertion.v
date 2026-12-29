From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments.
From CppL Require Import NativeUnrTableBirth NativeUnrTableRegistrationInput NativeUnrTableRegistrationHost
  NativeUnrTableRegistrationNext NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain
  NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathBorrow NativeUnrTablePathGuard
  NativeUnrTablePathRepeat NativeUnrTablePathProduct NativeUnrTablePathCoverage
  NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixExit NativeUnrTableBuildPrefixKey.
From CppL Require NativeKernelLinearFactors NativeKernelLinearConstraints NativeKernelLinearLevels
  NativeKernelSubtractDiagnostic NativeUnrBufferFuel Normalize NativeUnrTablePathValue NativeKernelCheckRefinement.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
From CppL Require Import NativeUnrTableVariableEntry NativeUnrTablePathMove NativeUnrTableVariableRender NativeUnrTableSubtractResult.
From CppL Require Import NativeUnrTablePathEmplace NativeUnrTableCompared NativeUnrTablePickedWalk
  NativeUnrTablePickedPolicy NativeUnrTableBuilder NativeUnrTableDepth NativeUnrTableRegistrationFlow.
From CppL Require Linear NativeKernelLinearValueModel NativeKernelLinearSteps NativeUnrTableVariableSearch.
From CppL Require Import NativeUnrTablePathValue NativeUnrTablePathReturn NativeUnrTablePathState NativeUnrTablePathConversion NativeUnrTablePathContinuation NativeUnrTableVariableMonomial.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).
From CppL Require NativeUnrBufferReview.
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.

Definition full_failure E c : ending rv :=
  match serve E c 0 [Text (String.length full_message)] with
  | Some err => Thrown err
  | None => Normal (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false
      (NativeKernelSubtractDiagnostic.malformed full_message)))
  end.

Lemma full_return : forall E a M n L r f kv c k K fail,
  let N := (f,Cell 0 kv) :: frame_heap a L n in let F := Automatic f :: division_stack n k K in
  a < n -> NativeKernelLinear.level_at L a r ->
  assign false L (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some M ->
  (forall fields, fail (RVal (VUnexpected (VObj C_CoreError fields))) = Leave (leave_scope Return n
    (CReturn (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false (VObj C_CoreError fields)))))) ->
  passage E (diagnostic_cost c full_message)
    (Running (report_full fail) F (State N c))
    (ends k K (State M (diagnostic_clock E c full_message)) (full_failure E c)).
Proof.
  intros * Low Level Undo Fail.
  refine (passage_join E _ _ _ [] _ (report_passage E full_message N c F fail) _).
  unfold diagnostic_clock, diagnostic_result, full_failure, F, N.
  destruct (serve E c 0 _); cbn [ends].
  - apply pass_drop. exact (release_raised _ _ _ _ _ _ _ _ _ _ Low Level Undo).
  - unfold malformed_reply, NativeKernelSubtractDiagnostic.malformed. rewrite Fail. apply pass_leave. expose_source.
    step_control. step_control. unfold close_scope.
    refine (passage_join E [] _ _ [] _ (release_fuel E a _ n _ r _ _ _ Low Level Undo) _).
    step_control. unfold frame_at. cbn [born memory next]. apply pass_leave.
    expose_source. step_control. apply resting.
Qed.

Lemma full_variable : forall i origin first own M n k K a ds limits G r St
    L f kv c plan history sigma h fail,
  let N := (f,Cell 0 kv) :: frame_heap a L n in let F := Automatic f :: division_stack n k K in
  let cmd := report_full fail in
  a < n -> n <= c -> NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) L -> NativeKernelLinear.level_at L a r ->
  (forall fields, fail (RVal (VUnexpected (VObj C_CoreError fields))) =
    Leave (leave_scope Return n
      (CReturn (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false (VObj C_CoreError fields)))))) ->
  followed first history (at_host i sigma own h cmd F) ->
  through_call i origin (table_reply i plan) history (sigma,Running cmd F (State N c)) ->
  client_at i (at_host i sigma own h cmd F) (sigma,Running cmd F (State N c)) ->
  variable_failure i origin first own M n k K.
Proof.
  intros * Low Later Builder Put Level Exit Prior Run Seen.
  set (d := diagnostic_clock (actual i) c full_message). set (ans := full_failure (actual i) c).
  destruct (client_progress i origin history plan sigma own h cmd F N c k K (State M d) ans _
    Run Seen (full_return _ _ _ _ _ _ _ _ _ _ _ _ Low Level (undo_level _ _ _ _ _ _ _ _ Builder Put) Exit))
    as (es & events & final & Cost & Paid & Walk & Done & Back).
  exists plan,(history ++ es),sigma,final,d,ans.
  split; [eapply follow_part; [exact Prior|exact (physical_client _ _ _ Walk)|now rewrite Cost]|].
  split; [exact Done|]. split; [exact Back|].
  unfold d,ans,diagnostic_clock,full_failure. destruct (serve (actual i) c 0 _) as [err|] eqn:Serve.
  - split; [lia|]. split; [|exact (serve_kind _ _ _ _ _ Serve)].
    intros x Eq _. injection Eq as <-. exists c,0,[Text (String.length full_message)].
    split; [unfold requests in Cost |- *; rewrite flat_map_app; apply in_or_app; right; rewrite Cost; now left|exact Serve].
  - split; [lia|]. split; [intros e Eq; discriminate Eq|].
    exists (NativeKernelSubtractDiagnostic.malformed full_message).
    split; [reflexivity|]. exists 6%Z,full_message. split; [lia|reflexivity].
Qed.

(* The only continuation that can allocate an index starts at the
   actual missed lookup. Keep the concrete caller stack under the
   key and index so either exception can be unwound to that caller. *)
Definition variable_insertion i origin first own M n k K
    a D m slot gen vt cq gq t dt g A B method j ty q ds limits G fuel St w s parts close :=
  exists plan history sigma h L r f c xs test ok bad result yes no,
    let u := Normalize.rfactors w s parts in let arg := borrowed ty q in
    let N := (f,Cell 0 (enc_typed w s u)) :: frame_heap a L n in
    let ix := S c in let P := new_local N ix xs in
    let F := Automatic ix :: Automatic f :: division_stack n k K in
    let cmd := registration_command a arg n f ix (conversion_branch test ok bad) result yes no final_index in
    let site := (sigma,Running cmd F (State P (S ix))) in
    let point := at_host i sigma own h cmd F in
    fuel = S r /\ a < n /\ S (S n) <= f /\ S (S (S f)) <= c /\
    took_level a M (S r) L /\ NativeKernelLinear.level_at L a r /\
    fits_index (List.length xs) /\ List.length xs = List.length (Linear.svars St) /\
    Linear.find_var (Linear.svarmap St) w s u = None /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt (index_code
      (SSeq (division_selection (conversion_branch test ok bad) result yes no) final_index)))) /\
    followed first history point /\
    carrying i origin plan history sigma own h cmd F P (S ix)
      a 0 D m slot gen vt cq gq t dt g A B method j /\
    registered_here i origin history site point a D m method j slot gen vt f ix w s parts (List.length xs)
      r cq A B method j gq t dt ds limits G St close sigma own F P xs
      (at_cell (S n)) (RClass 9%positive) ty q variable_kind None test ok bad result yes no SSkip
      (after_selected a arg n f final_index ix) (index_exit Return n).

Theorem insert_variable : forall i origin first own M n k K
    a D m slot gen vt cq gq t dt g A B method j ty q ds limits G fuel St w s parts close,
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  root ty <> a -> root q <> a -> NativeUnrBufferHost.whole own q = false ->
  Syntax.int_ty_ok w s = true ->
  NativeUnrTableVariableSearch.variable_absent i origin first own k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G fuel St ->
  resumes i origin n close ->
  variable_failure i origin first own M n k K \/
  variable_insertion i origin first own M n k K
    a D m slot gen vt cq gq t dt g A B method j ty q ds limits G fuel St w s parts close.
Proof.
  intros * Builder Apart Other Proper OK
    (plan & history & sigma & h & L & r & f & tail & c & Site & -> & Earlier & Lower & Later &
      Take & Level & Active & Good & Missing & Ty & TKey & Factors & FKey & Prior & Current) Resume.
  set (arg := borrowed ty q). set (u := Normalize.rfactors w s parts).
  set (N := (f,Cell 0 (enc_typed w s u)) :: frame_heap a L n).
  set (F := Automatic f :: division_stack n k K).
  destruct (variable_command a arg n f (S c)) as (test & ok & bad & result & yes & no & Branch & Code).
  rewrite Branch in Site. injection Site as <-.
  set (cv := conversion_branch test ok bad).
  set (rest := SSeq (division_selection cv result yes no) final_index).
  destruct (proj1 (proj2 (proj2 (proj2 Current)))) as (xs & Get & _).
  assert (Length : List.length xs = List.length (Linear.svars St)).
  { destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Active)
      as (g' & pc & pl & lv & hints & vt' & xt & dt' & rt & Look & (Len & _) & _).
    unfold fetch in Get. change (root (variables_at a)) with a in Get. rewrite Look in Get.
    change (Some (variables (NativeKernelLinearValues.enc_vars (Linear.svars St) hints)) =
      Some (variables xs)) in Get.
    injection Get as <-. unfold NativeKernelLinearValues.enc_vars. rewrite map_length, combine_length, Len.
    apply Nat.min_id. }
  set (ix := S c). set (P := new_local N ix xs). set (stack := Automatic ix :: F).
  set (reg := registration_command a arg n f ix cv result yes no final_index).
  change (registered_at a arg n f rest ix = reg) in Code.
  destruct (index_path_exact i origin plan history sigma own h F N c
    a 0 D m slot gen vt cq gq t dt g A B method j arg n f rest xs (registered_at a arg n f rest ix)
    Current Get (fun _ => resting _ _))
    as [(es & events & held & fail & Cost & Free & Walk & Run & Seen & Exit)|
       (Fits & _ & es & events & saved & Quiet & Free & Prefix & Live)].
  { left. eapply full_variable with (L:=L) (f:=f) (kv:=enc_typed w s u) (c:=S c) (fail:=fail);
    [exact Earlier|lia|exact Builder|exact Take|exact Level|exact Exit| |exact Run|exact Seen].
    eapply follow_part; [exact Prior|exact (physical_client _ _ _ Walk)|now rewrite Free]. }
  rewrite Code in Prefix,Live.
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Current))) as Low.
  assert (Extend : NativeCxxLogic.extends N P).
  { unfold P,new_local. eapply NativeCxxLogic.extends_cons; [apply NativeCxxLogic.extends_refl|exact Low|lia]. }
  assert (Still : NativeKernelLinear.builder_at P a ds limits G r St)
    by (eapply NativeKernelLinearConstraints.builder_at_extends; eassumption).
  right. exists plan,(history ++ es),sigma,saved,L,r,f,c,xs,test,ok,bad,result,yes,no.
  split; [reflexivity|]. split; [exact Earlier|]. split; [exact Lower|]. split; [exact Later|].
  split; [exact Take|]. split; [exact Level|]. split; [exact Fits|]. split; [exact Length|].
  split; [exact Missing|]. split; [exact Branch|]. split.
  { eapply follow_part; [exact Prior|exact (physical_client _ _ _ Prefix)|now rewrite Quiet]. }
  split; [exact Live|].
  exact (register_factors_exact i origin plan (history ++ es) sigma own saved P (S ix) stack
    a ix f (at_cell (S n)) (RClass 9%positive) ty q variable_kind None test ok bad result yes no SSkip
    (after_selected a arg n f final_index ix) (index_exit Return n) w s parts (List.length xs)
    D m method j slot gen vt ds limits G r St cq A B method j gq t dt g xs n close Live Still
    (NativeCxxLogic.fetch_extends _ _ _ _ Ty Extend) Apart TKey
    (NativeCxxLogic.fetch_extends _ _ _ _ Factors Extend) Other FKey Proper OK
    (NativeCxxLogic.fetch_extends _ _ _ _ (NativeCxxLogic.fetch_here _ _ _ [] _) Extend)
    (NativeCxxLogic.fetch_here _ _ _ [] _) Fits Good (NativeCxxLogic.fetch_extends _ _ _ _ Get Extend)
    eq_refl Missing ltac:(lia) Resume (or_intror (or_intror (or_introl eq_refl)))).
Qed.
