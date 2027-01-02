From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxSemantics
  NativeCxxMachine NativeCxxPlatform NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget NativeUnrMachine NativeUnrLibrary
  NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTablePickedHost
  NativeUnrTablePicks NativeUnrTableStored NativeUnrTableOrigin NativeUnrTableOwnership
  NativeUnrTableBufferFrame NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAgreement
  NativeUnrTableClientPath NativeUnrTableAlive NativeUnrTableReceivers NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableRequests NativeUnrTableRevisit.
From CppL Require NativeCxxLogic NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSource.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableRegistrationInput
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationHost NativeUnrTableSites
  NativeUnrTableSubtractReference NativeUnrTableSubtractText NativeUnrTableInitialBuilder
  NativeUnrTableConstraintReturn NativeUnrTableArguments NativeUnrTableCacheMiss.
From CppL Require Import NativeUnrTableAddressPath NativeUnrBufferJoin NativeUnrBufferStoreSites
  NativeUnrTableBuilderFrame NativeUnrTableSumCalls NativeUnrTableBirth.
From CppL Require NativeCxxHeapLogic NativeUnrBufferEvidence NativeUnrTableBuilder NativeUnrOpaque
  NativeUnrTableCacheTag NativeUnrTableCombination.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
From CppL Require Import NativeUnrTableExpressionFrame NativeUnrTableSave NativeUnrTableCopiedRows
  NativeUnrTablePickedHost NativeUnrTableSearch NativeUnrTableLogic.
From CppL Require NativeUnrTablePosted.
Local Abbreviation body := (walk segment event segment_step).

From CppL Require Import NativeUnrTableFactorSave NativeUnrTableVariableState
  NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit
  NativeUnrTableBuildPoly NativeUnrTableBuildMonomials NativeUnrTableBuildReturn
  NativeUnrTableFactorReturn NativeUnrTableLimitReturn NativeUnrTableBuildBoundary
  NativeUnrTablePathBorrow NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTableCompared
  NativeUnrTableLastCache NativeUnrTableQueries
  NativeUnrTableSecured NativeUnrTableRecorded NativeUnrTableRegistrationNext NativeUnrTablePickedPolicy.
From CppL Require NativeUnrTablePathValue NativeUnrTablePathState
  NativeKernelLinearValues NativeKernelLinearMembers NativeKernelLinear NativeUnrTablePathStep
  NativeUnrTablePathCoverage NativeUnrTableRegistrationPhysical NativeKernelInterface.
Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.

From CppL Require Import NativeUnrTableBuildFactorResult NativeUnrTableFactorLookup
  NativeUnrTableDepth NativeUnrTablePathMove NativeUnrTablePathConversion
  NativeUnrTableBuildPrefixFlow NativeUnrTableSubtractResult.
From CppL Require NativeUnrTableVariableInsertion NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic
  NativeUnrTablePathContinuation NativeUnrTablePathProduct NativeKernelLinearConstraints
  NativeKernelLinearValueModel NativeKernelLinearSteps.

From CppL Require Import NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationPhysical NativeUnrTablePathRank NativeUnrTablePathProduct
  NativeUnrTablePathStep NativeUnrTableRegistrationTerms.
From CppL Require NativeUnrTableVariableLayout NativeKernelLinearRanges NativeUnrBufferClient.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.declared_class.

Lemma variables_in_builder : forall M a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  exists xs, fetch M (variables_at a) = Some (variables xs) /\
    fetch M (NativeCxxValue.member (at_cell a) F_system_) =
      Some (enc_system xs (map LinearCanonical.canonical (Linear.scons St))
        (map LinearCanonical.canonical_pair (Linear.sdisj St))) /\
    List.length xs = List.length (Linear.svars St) /\ (Z.of_nat (List.length xs) <= 2^32)%Z.
Proof.
  intros * (g & b & pc & pl & lv & rev & q & first & t0 & before & after & Old & Of & _).
  destruct Of as (hints & vt & xt & dt & rt & Len & -> & _ & _ & _ & _ & Fits & _).
  set (xs := map (fun p => enc_avar (fst p) (snd p)) (combine (Linear.svars St) hints)).
  assert (Size : List.length xs = List.length (Linear.svars St)).
  { unfold xs. rewrite map_length,length_combine,Len. apply Nat.min_id. }
  exists xs. split;[|split].
  - unfold fetch. change (root (variables_at a)) with a. rewrite Old. reflexivity.
  - unfold fetch. change (root (NativeCxxValue.member (at_cell a) F_system_)) with a.
    rewrite Old. reflexivity.
  - split;[exact Size|rewrite Size;exact (proj1 Fits)].
Qed.

Definition rejected_at_limit i init es z a own M n F :=
  exists tau clock r, value_released i init es z a own n F M tau M clock r /\
    ((exists err, NativeCxxLogic.only_allocation err /\ r = Thrown err) \/
     r = Normal (RVal (VExp (RClass C_Expression) (RClass C_CoreError) false
       (NativeKernelSubtractDiagnostic.malformed full_message)))).

Lemma full_in_run : forall i init es z a own M n F w s poly j g rows term ty f key d tail c,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let L := expression_cells M d w s poly g rows 0 in
  forall tau P b kv clock fail ds limits G r St dest,
  let N := (b,Cell 0 kv) :: memory (frame_at a P c true) in
  let frames := Automatic b :: division_stack c k K in
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s ->
  a < c -> NativeKernelLinear.builder_at L a ds limits G (S r) St -> took_level a L (S r) P ->
  (forall fields, fail (RVal (VUnexpected (VObj C_CoreError fields))) = Leave (leave_scope Return c
    (CReturn (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false (VObj C_CoreError fields)))))) ->
  routed_term i init es z tau own (report_full fail) frames N clock (S d) rows ->
  rejected_at_limit i init es z a own M n F.
Proof.
  intros * End Frame Input Low Model Debit Exit (pre & data & post & out & h & Cut & Beg & Rem & At & _).
  set (actualClock := NativeUnrTablePathRepeat.diagnostic_clock (actual i) clock full_message).
  set (answer := NativeUnrTableVariableInsertion.full_failure (actual i) clock).
  assert (Past : past_result i init es z tau own k K (State L actualClock) answer).
  { refine (advance_result i init es z tau own (fun _ => report_full fail) frames N clock
      (Normal (RVal VUnit)) k K (State L actualClock) answer _ dest End _
      (NativeUnrTableVariableInsertion.full_return _ _ _ _ _ _ _ _ _ _ _ _ Low
        (proj2 (NativeKernelLinearMembers.level_assigned _ _ r _ Debit))
        (undo_level _ _ _ _ _ _ r _ Model Debit) Exit)).
    eexists pre,_,post,out,h. exact (conj Cut (conj Beg (conj Rem (conj eq_refl At)))). }
  destruct Input as (_ & _ & ds0 & limits0 & G0 & U & t & Builder & _).
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder) as Moved.
  pose proof (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Builder) as Level.
  unfold answer,actualClock,NativeUnrTableVariableInsertion.full_failure,
    NativeUnrTablePathRepeat.diagnostic_clock in Past.
  destruct (serve (actual i) clock 0 [Text (String.length full_message)]) as [err|] eqn:Cost.
  - exists tau,(S clock),(Thrown err). split.
    + refine (prepared_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame Moved Level _).
      refine (advance_result i init es z tau own k K L (S clock) (Thrown err)
        (fun v => prepared_exit n (CReturn v)) F (State M (S clock)) (Thrown err) [] dest End Past _).
      apply pass_drop. apply pass_drop. apply resting.
    + left. exists err. exact (conj (serve_kind _ _ _ _ _ Cost) eq_refl).
  - set (err := NativeKernelSubtractDiagnostic.malformed full_message) in *.
    set (t0 := S (S clock)).
    exists tau,(NativeUnrTableCompared.after err (S t0)),(rejected_answer (actual i) t0 err).
    split.
    + refine (prepared_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame Moved Level _).
      refine (advance_result i init es z tau own k K L t0 (Normal (factor_error err))
        (fun v => prepared_exit n (CReturn v)) F (State M (NativeUnrTableCompared.after err (S t0)))
        (rejected_answer (actual i) t0 err) _ dest End Past _).
      refine (passage_join _ _ _ _ [] _ (factor_rejected (actual i) L n a term ty f key d K
        w j (Some tail) t0 err (prepared_exit n) _) _).
      * exists 6%Z,full_message. split;[lia|reflexivity].
      * unfold rejected_answer. destruct (refusal (actual i) err (S t0)).
        -- apply pass_drop. apply pass_drop. apply resting.
        -- apply pass_leave. apply pass_leave. apply resting.
    + unfold rejected_answer,refusal. destruct (owns_storage err);[|now right].
      destruct (serve (actual i) (S t0) 0 (copy_needs err)) as [ex|] eqn:Throw;[|now right].
      left. exists ex. exact (conj (serve_kind _ _ _ _ _ Throw) eq_refl).
Qed.

Definition indexed_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let p := NativeUnrTablePathValue.item_at d 0 j in let arg := borrowed ty (NativeUnrTablePathState.factor_slot p) in
  let L := expression_cells M d w s poly g rows 0 in
  exists tau fs cf P b ds limits G St ts idx xs test ok bad result yes no,
    let cv := conversion_branch test ok bad in
    let reg := registration_command a arg c b idx cv result yes no final_index in
    let u := Normalize.rfactors w s fs in
    let frames := Automatic b :: division_stack c k K in
    let N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
    nth_error (fst poly) j = Some (fs,cf) /\ fs <> [] /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    a < c /\ S (S c) <= b /\ took_level a L (Nat.pred fuel_bound) P /\
    NativeKernelLinearValues.key_fits (w,s,u) /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred (Nat.pred fuel_bound)) St /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) St /\
    NativeUnrTablePathCoverage.accounted St /\ NativeUnrTablePathCoverage.cache_room 0 St /\
    NativeKernelLinearValueModel.gathered (NativeKernelInterface.signature_of ds)
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (fst poly)
      j St ts rows /\
    S b <= idx /\ Linear.find_var (Linear.svarmap St) w s u = None /\
    fetch N (variables_at a) = Some (variables xs) /\ fits_index (List.length xs) /\
    NativeCxxLogic.below idx N /\
    tracked_term open_case i init es z a N tau own reg (Automatic idx :: frames) (new_local N idx xs) (S idx) (S d) rows.

Lemma miss_in_run : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest own M n F w s poly j g rows term ty f key d tail c,
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s -> a < d ->
  next_factor prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  missing_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  rejected_at_limit i init es z a own M n F \/
  indexed_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Frame Input Low Next
    (tau & fs & cf & P & b & rest & ds & limits & G & St & ts & clock &
     Pos & Nonempty & Site & Old & Later & Debit & Key & Model & Builder & Paid & Room & Gather &
     Time & Missing & pre & data & suffix & site & h & Cut & Beg & Rem & At & [Terms Known]).
  set (env := prepared_env a term ty n f key) in *.
  set (k := factor_callback env (prepared_exit n) d w j (Some tail)) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 j) in *.
  set (arg := borrowed ty (NativeUnrTablePathState.factor_slot p)) in *.
  set (K := expression_stack d F) in *.
  set (L := expression_cells M d w s poly g rows 0) in *.
  set (r := Nat.pred (Nat.pred fuel_bound)) in *.
  set (u := Normalize.rfactors w s fs) in *.
  set (frames := Automatic b :: division_stack c k K) in *.
  set (N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true)) in *.
  set (idx := S (S (S clock))).
  destruct (NativeUnrTablePathContinuation.variable_command a arg c b idx)
    as (test & ok & bad & result & yes & no & Branch & Code).
  rewrite Branch in Site. injection Site as <-.
  set (cv := conversion_branch test ok bad).
  set (rest := SSeq (division_selection cv result yes no) final_index).
  set (reg := registration_command a arg c b idx cv result yes no final_index).
  change (registered_at a arg c b rest idx = reg) in Code.
  destruct (variables_in_builder _ _ _ _ _ _ _ Model) as (xs & Get & Sys & SizeXs & Short).
  destruct (try_index_exact (actual i) a arg c b rest N (S (S clock)) frames xs Get
    ltac:(change (Z.of_nat (List.length xs) <= 2^63-1)%Z;lia)) as (fail & Test & Exit).
  assert (Size : S d < c).
  { destruct Next as (pre0 & data0 & site0 & tau0 & h0 & suffix0 & fs0 & cf0 & _ & _ & _ & Launch & _).
    exact (running_below _ _ _ _ _ _ _ _ Launch _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  assert (Kept : lookup (S d) N = Some (Cell g (enc_expression rows 0))).
  { unfold N,frame_at. cbn [born memory next].
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
    destruct (NativeKernelLinearMembers.level_assigned _ _ r _ Debit) as [[saved Put] _].
    rewrite Put,NativeCxxHeapLogic.lookup_update_other by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  set (cmd := on_miss a arg c b (index_code rest)) in *.
  destruct (2^32 - 1 <? Z.of_nat (List.length xs))%Z eqn:Full.
  - left.
    destruct (follow_terms i init es z Ready Ow Fit Earlier Prior pre data site suffix tau own h
      frames N (S (S clock)) (S d) g _ rows 0 cmd (report_full fail) frames N idx [] dest
      Cut Beg Rem End At Kept Kept Terms Test) as (before & D & post & live & Facts).
    refine (full_in_run i init es z a own M n F w s poly j g rows term ty f key d tail c
      tau P b (enc_typed w s u) idx fail ds limits G r St dest End Frame Input Old Builder Debit Exit _).
    now exists before,D,post,site,live.
  - right. apply Z.ltb_ge in Full.
    assert (Fits : fits_index (List.length xs)) by (unfold fits_index;lia).
    pose proof (declare_index (actual i) a arg c b rest N idx frames xs Get Fits) as Born.
    rewrite Code in Born.
    destruct (follow_terms_from i init es z Ready Ow Fit Earlier Prior pre data site suffix tau own h
      frames N (S (S clock)) (S d) g _ rows 0 cmd reg (Automatic idx :: frames)
      (new_local N idx xs) (S idx) [] dest Cut Beg Rem End At Kept
      ltac:(unfold new_local;rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;exact Kept)
      Terms (passage_join _ _ _ _ _ _ Test Born)) as (before & D & post & live & Flow & Cut2 & Beg' & Rest & Here & Saved).
    exists tau,fs,cf,P,b,ds,limits,G,St,ts,idx,xs,test,ok,bad,result,yes,no.
    split;[exact Pos|]. split;[exact Nonempty|]. split;[exact Branch|].
    split;[exact Old|]. split;[exact Later|]. split;[exact Debit|]. split;[exact Key|].
    split;[exact Model|]. split;[exact Builder|]. split;[exact Paid|]. split;[exact Room|].
    split;[exact Gather|]. split;[lia|]. split;[exact Missing|]. split;[exact Get|]. split;[exact Fits|].
    split;[intros l cl Look;exact (Nat.lt_lt_succ_r _ _ (running_below _ _ _ _ _ _ _ _ At _ _ Look))|].
    exists before,D,post,site,live. exact (conj Cut2 (conj Beg' (conj Rest (conj Here
      (conj Saved (current_reads _ _ _ _ _ _ _ _ _ Known Flow)))))).
Qed.

Definition registration_failure i init es z a own n F M :=
  exists tau R clock err, value_released i init es z a own n F M tau R clock (Thrown err).

Lemma failed_factor : forall i init es z a own M n F w s poly g rows term ty f key d j tail tau
    clock err R dest,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let L := expression_cells M d w s poly g rows 0 in
  calling (snd z) = Some dest -> value_frame a n F M -> a < d ->
  NativeKernelLinearMembers.moved a L R -> NativeKernelLinear.level_at R a (Nat.pred fuel_bound) ->
  past_result i init es z tau own k K (State R clock) (Thrown err) ->
  registration_failure i init es z a own n F M.
Proof.
  intros * End Frame Low [cell Eq] Level Past.
  unfold L,expression_cells in Eq. rewrite !NativeCxxHeapLogic.update_cons_ne in Eq by lia. subst R.
  exists tau,(update a cell M),clock,err.
  refine (prepared_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame (ex_intro _ cell eq_refl) _ _).
  - unfold NativeKernelLinear.level_at in Level.
    rewrite !NativeCxxLogic.fetch_there in Level by (cbn;lia). exact Level.
  - refine (advance_result i init es z tau own k K _ clock (Thrown err)
      (fun v => prepared_exit n (CReturn v)) F (State (update a cell M) clock) (Thrown err) [] dest End Past _).
    apply pass_drop. apply pass_drop. apply resting.
Qed.

Lemma pushed_frame_layout : forall a L P c b idx w s u xs N v r,
  let W := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
  let U := new_local W idx xs in
  a < c -> S (S c) <= b -> S b <= idx -> took_level a L (S r) P ->
  (N = U \/ assign true U (variables_at a) v = Some N) ->
  exists R, N = (idx,Cell 0 (V_index (List.length xs))) ::
      (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a R c true) /\
      NativeKernelLinearMembers.moved a L R /\ NativeKernelLinear.level_at R a r.
Proof.
  intros * Old Later Time Debit Change.
  destruct (NativeKernelLinearMembers.level_assigned _ _ r _ Debit) as [Moved Level].
  change (NativeKernelLinearMembers.moved a L P) in Moved.
  destruct Change as [->|Push].
  - exists P. exact (conj eq_refl (conj Moved Level)).
  - unfold U,new_local,W,frame_at in Push. cbn [born memory next] in Push.
    rewrite !assign_beside in Push by (change (root (variables_at a)) with a;lia).
    destruct (assign true P (variables_at a) v) as [R|] eqn:Write;[|discriminate].
    injection Push as <-. exists R. split;[reflexivity|]. split.
    + destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Write) as [cl ->].
      now apply NativeKernelLinearMembers.moved_step.
    + exact (level_field _ _ _ _ (fuel_sibling a (variables_at a) P true v R eq_refl eq_refl Write) Level).
Qed.

Lemma failed_registration : forall i init es z a own M n F w s poly g rows term ty f key d j tail tau
    c P b u idx xs N v clock err dest,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let L := expression_cells M d w s poly g rows 0 in
  let W := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
  let U := new_local W idx xs in
  let J := Automatic idx :: Automatic b :: division_stack c k K in
  calling (snd z) = Some dest -> value_frame a n F M -> a < d -> a < c -> S (S c) <= b -> S b <= idx ->
  took_level a L (Nat.pred fuel_bound) P ->
  (N = U \/ assign true U (variables_at a) v = Some N) ->
  past_result i init es z tau own Return J (State N clock) (Thrown err) ->
  registration_failure i init es z a own n F M.
Proof.
  intros * End Frame Low Old Later Time Debit Change Past.
  set (r := Nat.pred (Nat.pred fuel_bound)) in *.
  destruct (pushed_frame_layout a L P c b idx w s u xs N v r Old Later Time Debit Change) as (R & -> & Move & At).
  destruct (level_raise _ _ _ At) as [V Put].
  pose proof (release_raised (actual i) a R c V r clock k K err Old At Put) as Release.
  rewrite fuel_restored in Put by (vm_compute;reflexivity).
  destruct (NativeKernelLinearMembers.level_assigned _ _ _ _ Put) as [[saved Get] Paid].
  refine (failed_factor i init es z a own M n F w s poly g rows term ty f key d j tail tau
    clock err V dest End Frame Low _ Paid _).
  - rewrite Get. now apply NativeKernelLinearMembers.moved_step.
  - refine (advance_result i init es z tau own Return J _ clock (Thrown err) k K (State V clock)
      (Thrown err) [] dest End Past _).
    apply pass_drop. apply pass_drop. exact Release.
Qed.

Definition registration_continuation a arg c b idx test ok bad result yes no clock :=
  let cv := conversion_branch test ok bad in
  let after := SSeq (division_selection cv result yes no) SSkip in
  after_variables a (at_cell idx) (at_cell b) (at_cell (S c)) (RClass 9%positive)
    (type_ref arg) (factors_ref arg) variable_kind None after
    (after_selected a arg c b final_index idx) (index_exit (after_args arg) c) (at_cell clock).

Lemma registration_prefix : forall i tau own h K M a arg c b idx test ok bad result yes no
    w s u ds limits G r St xs,
  let cv := conversion_branch test ok bad in
  let reg := registration_command a arg c b idx cv result yes no final_index in
  let start := (tau,Running reg K (State M (S idx))) in
  let initial := at_host i tau own h reg K in
  let field := variables_at a in let pushed := appended xs (variable_fields w s u) in
  client_at i initial start -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (type_ref arg) = Some (type_value w s) ->
  fetch M (at_cell b) = Some (enc_typed w s u) ->
  fetch M (at_cell idx) = Some (V_index (List.length xs)) ->
  fetch M field = Some (variables xs) -> fits_index (List.length xs) ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinearValues.key_fits (w,s,u) -> a < idx ->
  (exists N d err saved, NativeCxxLogic.only_allocation err /\
     (N = M \/ assign true M field pushed = Some N) /\
     joint_prefix i start initial (tau,Unwound err K (State N d))
       ((actual i,(tau,NativeUnrBufferHost.PUnwound err K own saved)) : NativeUnrBufferEndpoint.point)) \/
  (exists N clock entry,
     let picks := fun n => tau (S n) in
     let cmd := vars_call a (at_cell idx) (at_cell b)
       (registration_continuation a arg c b idx test ok bad result yes no clock) in
     let F := Automatic clock :: K in let L := (clock,Cell 0 (enc_of_term u)) :: N in
     assign true M field pushed = Some N /\ S idx <= clock /\
     NativeKernelLinear.builder_at L a ds limits G r (pushed_state St w s u) /\
     joint_prefix i start initial (picks,Running cmd F (State L (S clock)))
       (at_host i picks own entry cmd F)).
Proof.
  intros * At Builder Ty Key Index Get Fit OK Good Low.
  set (frame := at_cell (S c)).
  set (t := RClass 9%positive).
  set (ty := type_ref arg). set (q := factors_ref arg).
  set (tail := SSeq (division_selection cv result yes no) SSkip).
  set (cont := after_selected a arg c b final_index idx).
  set (ret := index_exit (after_args arg) c).
  set (next := variable_tail variable_kind None tail cont).
  set (key := at_cell b). set (index := at_cell idx).
  set (local := after_register a index key frame t ty q variable_kind None next ret).
  set (push := variable_push a (variable_fields w s u) (fun _ => local)).
  destruct (variables_in_builder _ _ _ _ _ _ _ Builder) as (ys & Check & System & Size & Small).
  unfold field in Get. rewrite Get in Check. injection Check as <-.
  assert (Count : registered a Leaf M 0).
  { exists xs. split;[exact Get|]. split;[apply Nat.le_0_l|].
    change (Z.of_nat (List.length xs) <= 2^63-1)%Z. lia. }
  assert (First : joint_prefix i start initial start initial).
  { exists []. split;[constructor|]. split;[intro;constructor|exact At]. }
  pose proof (NativeCxxLogic.fetch_member _ _ F_term _ (enc_of_term u) Key eq_refl) as Term.
  destruct (joint_copy_on_exact i start initial tau own h reg K M (S idx) (enc_of_term u) push First
    (register_prefix M (S idx) K a index key frame t ty q (fun _ => local) xs _ _ w s u
      System Ty Term (proj2 Good))) as [(err & entry & Failure & Raised)|(n & entry & Before)].
  { left. exists M,(S (S idx)),err,entry. split;[exact Failure|]. exact (conj (or_introl eq_refl) Raised). }
  pose proof Before as (_ & _ & _ & Seen).
  destruct (register_step _ _ _ _ _ _ _ _ _ _ _ _ Seen Count)
    as (ys & N & saved & Read & Walk & Call & Back & _ & Changed).
  pose proof (joint_step _ _ _ _ _ _ _ _ Before Walk (fun b => proj1 (Call b)) Back) as Written.
  unfold granted in Written,Changed.
  destruct (serve (actual i) n 0 (variable_cost ys)) as [err|] eqn:Grant.
  { left. exists N,(S n),err,saved. split;[exact (serve_kind _ _ _ _ _ Grant)|]. exact (conj (or_introl (proj1 Changed)) Written). }
  destruct Changed as [Put Live].
  rewrite Get in Read. injection Read as <-.
  destruct (pushed_builder _ _ _ _ _ _ _ _ _ _ _ _ Builder Get Put Fit OK Good) as [_ Model].
  rewrite <- (registered_key _ _ _ b _ Put) in Term.
  set (decl := Begin (enc_of_term u) (term_live a index key frame t ty q next ret)).
  destruct (joint_copy_on_exact i start initial tau own saved local K N (S n) (enc_of_term u) decl Written
    (local_prefix N (S n) K a index key frame t ty q variable_kind None next ret u Term (proj2 Good)))
    as [(err & entry' & Failure & Raised)|(clock & held & Open)].
  { left. exists N,(S (S n)),err,entry'. split;[exact Failure|]. exact (conj (or_intror Put) Raised). }
  pose proof Open as (_ & _ & _ & Client).
  destruct (NativeUnrTableBuilder.declares_cell _ _ _ _ _ _ _ _ _ Client) as (Step & BeginStep & Born).
  set (v := enc_of_term u).
  set (L := (clock,Cell 0 v) :: N). set (F := Automatic clock :: K).
  set (live := NativeUnrBufferClient.declared v held).
  destruct (NativeUnrTableRegistrationHost.variable_client i tau own live a index key frame t ty q
    variable_kind None tail cont ret (at_cell clock) F (State L (S clock)) Born) as (Arranged & Shift & Placed).
  right. exists N,clock,live. split;[exact Put|]. split.
  { destruct (registered_variables _ _ _ _ Put) as [_ Outside].
    rewrite <- Outside in Index by (change (idx <> a);lia).
    exact (NativeCxxLogic.fetch_root _ _ _ _ Index (running_below _ _ _ _ _ _ _ _ Client)). }
  split.
  { eapply NativeKernelLinearConstraints.builder_at_extends;[exact Model|].
    eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|exact (running_below _ _ _ _ _ _ _ _ Client)|lia]. }
  eapply joint_step with (es := [BeginCell v;Action Control]);[exact Open| | |exact Placed].
  - econstructor;[exact Step|]. econstructor;[exact Arranged|constructor].
  - intros policy. econstructor;[exact (BeginStep _)|]. econstructor;[exact (Shift _)|constructor].
Qed.

Definition recording_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let p := NativeUnrTablePathValue.item_at d 0 j in let arg := borrowed ty (NativeUnrTablePathState.factor_slot p) in
  let L := expression_cells M d w s poly g rows 0 in
  exists tau fs cf P b ds limits G St ts idx xs test ok bad result yes no Q clock,
    let cv := conversion_branch test ok bad in
    let cont := registration_continuation a arg c b idx test ok bad result yes no clock in
    let cmd := vars_call a (at_cell idx) (at_cell b) cont in
    let u := Normalize.rfactors w s fs in
    let frames := Automatic b :: division_stack c k K in
    let N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
    nth_error (fst poly) j = Some (fs,cf) /\ fs <> [] /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    a < c /\ S (S c) <= b /\ took_level a L (Nat.pred fuel_bound) P /\
    NativeKernelLinearValues.key_fits (w,s,u) /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred (Nat.pred fuel_bound)) St /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) St /\
    NativeUnrTablePathCoverage.accounted St /\ NativeUnrTablePathCoverage.cache_room 0 St /\
    NativeKernelLinearValueModel.gathered (NativeKernelInterface.signature_of ds)
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (fst poly)
      j St ts rows /\
    S b <= idx /\ Linear.find_var (Linear.svarmap St) w s u = None /\
    fetch N (variables_at a) = Some (variables xs) /\ fits_index (List.length xs) /\
    let J := Automatic clock :: Automatic idx :: frames in
    let R := (clock,Cell 0 (enc_of_term u)) :: Q in
    S idx <= clock /\
    assign true (new_local N idx xs) (variables_at a) (appended xs (variable_fields w s u)) = Some Q /\
    NativeKernelLinear.builder_at R a ds limits G (Nat.pred (Nat.pred fuel_bound)) (pushed_state St w s u) /\
    exists prefix data e post site h,
      let picks := fun n => tau (S n) in let first := at_host i picks own h cmd J in
      let y := (data,(A.outside false site first,0)) in
      es = prefix ++ e :: post /\ runs (initial i init) prefix y /\ runs y (e :: post) z /\
      client_at i first (picks,Running cmd J (State R (S clock))) /\ stored_terms (fst data) (S d) rows /\
      current_variables open_case i init es z a R prefix.

Lemma record_in_run : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own M n F w s poly j g rows term ty f key d tail c,
  value_frame a n F M -> a < d -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  next_factor prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  indexed_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (field_write i init (List.length es) z a F_variables_ /\ open_case) \/
  recording_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Frame Low Away Valid
    (pre0 & data0 & site0 & tau0 & h0 & suffix0 & fs0 & cf0 & _ & _ & _ & Launch & _ & _ & _ & _ & Ty & _)
    (tau & fs & cf & P & b & ds & limits & G & St & ts & idx & xs & test & ok & bad & result & yes & no &
     Pos & Nonempty & Site & Old & Later & Debit & Key & Model & Builder & Paid & Room & Gather &
     Time & Missing & Get & Fits & Below & pre & data & suffix & site & h & Cut & Beg & Rem & At & [Terms Current]).
  set (env := prepared_env a term ty n f key) in *.
  set (k := factor_callback env (prepared_exit n) d w j (Some tail)) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 j) in *.
  set (arg := borrowed ty (NativeUnrTablePathState.factor_slot p)) in *.
  set (K := expression_stack d F) in *.
  set (L := expression_cells M d w s poly g rows 0) in *.
  set (r := Nat.pred (Nat.pred fuel_bound)) in *.
  set (u := Normalize.rfactors w s fs) in *.
  set (frames := Automatic b :: division_stack c k K) in *.
  set (N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true)) in *.
  set (cv := conversion_branch test ok bad) in *.
  set (reg := registration_command a arg c b idx cv result yes no final_index) in *.
  set (H := Automatic idx :: frames) in *.
  set (U := new_local N idx xs) in *.
  set (dest := at_host i rho held mem op J) in *.
  pose proof (running_below _ _ _ _ _ _ _ _ Launch) as Bound.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Bound) as TLow.
  assert (Size : S d < c) by (exact (Bound _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _))).
  destruct (NativeKernelLinearMembers.level_assigned _ _ r _ Debit) as [[saved Put] _].
  assert (Extend : NativeCxxLogic.extends N U).
  { unfold U,new_local. eapply NativeCxxLogic.extends_cons;[apply NativeCxxLogic.extends_refl|exact Below|lia]. }
  assert (Start : NativeKernelLinear.builder_at U a ds limits G r St)
    by (eapply NativeKernelLinearConstraints.builder_at_extends; eassumption).
  assert (Read : fetch U ty = Some (type_value w s)).
  { unfold U,new_local,N,frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there by lia.
    unfold fetch. rewrite Put,NativeCxxHeapLogic.lookup_update_other by exact Away. exact Ty. }
  assert (Typed : fetch U (at_cell b) = Some (enc_typed w s u)).
  { unfold U,new_local. rewrite NativeCxxLogic.fetch_there by (change (b <> idx);lia).
    apply NativeCxxLogic.fetch_here. }
  assert (Ix : fetch U (at_cell idx) = Some (V_index (List.length xs))) by apply NativeCxxLogic.fetch_here.
  destruct (registration_prefix i tau own h H U a arg c b idx test ok bad result yes no
    w s u ds limits G r St xs At Start Read Typed Ix
    (NativeCxxLogic.fetch_extends _ _ _ _ Get Extend) Fits Valid Key ltac:(lia))
    as [(Q & clock & err & live & Failure & Change & events & Walk & _ & Seen)|
        (Q & clock & live & Push & After & StateR & events & Walk & Course & Seen)].
  - destruct (client_prefix _ _ _ Walk data site suffix z dest Rem End) as (R & after & Split & Go & Rest).
    exfalso. refine (no_storage_before_table _ _ _ Ready Ow Fit Earlier (pre ++ events) _ after z
      site tau own live H (State Q clock) err dest _ (routed_join _ _ _ _ _ Beg Go)
      Rest eq_refl Seen End Failure).
    now rewrite Cut,Split,app_assoc,<- length_app.
  - set (R := (clock,Cell 0 (enc_of_term u)) :: Q) in *.
    set (cont := registration_continuation a arg c b idx test ok bad result yes no clock) in *.
    set (cmd := vars_call a (at_cell idx) (at_cell b) cont) in *.
    set (stack := Automatic clock :: H) in *.
    set (picks := fun n => tau (S n)) in *.
    destruct (client_prefix _ _ _ Walk data site suffix z dest Rem End) as (D & after & Split & Go & Rest).
    destruct (registered_variables _ _ _ _ Push) as [_ Outside].
    destruct after as [|e post].
    + set (target := at_host i picks own live cmd stack) in *.
      assert (Eq : (D,(A.outside false site target,0)) = z) by now inversion Rest.
      rewrite <- Eq in End. change (Some target = Some dest) in End.
      unfold target,dest in End. injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
      pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen) as Mem.
      assert (ReadIndex : fetch (memory (src own live)) (at_cell idx) = Some (V_index (List.length xs))).
      { rewrite Mem. cbn [memory]. unfold R.
        rewrite NativeCxxLogic.fetch_there by (change (idx <> clock);lia).
        rewrite Outside by (change (idx <> a);lia). exact Ix. }
      assert (ReadKey : fetch (memory (src own live)) (at_cell b) = Some (enc_typed w s u)).
      { rewrite Mem. cbn [memory]. unfold R.
        rewrite NativeCxxLogic.fetch_there by (change (b <> clock);lia).
        rewrite Outside by (change (b <> a);lia). exact Typed. }
      destruct (variable_request _ _ _ _ _ Ready Ow Fit Earlier Prior (src own live) cmd b w s u
        ds limits G r (pushed_state St w s u) Path ltac:(rewrite Mem;exact StateR)
        (or_intror (ex_intro _ idx (ex_intro _ (List.length xs) (ex_intro _ cont
          (conj eq_refl (conj ReadIndex Fits)))))) ReadKey Key) as [Done|[Bad Recover]];[now left|].
      destruct Current as [Gone|[Known _]];[right;left;now split|left]. apply Recover. rewrite Mem.
      apply (variable_guard_at i init es z a R es _ _ _ _ _ StateR).
      pose proof (variable_guard_from i init es z a N pre _ _ _ _ _ Model Known) as Guard.
      assert (EqLen : es = pre ++ events) by now rewrite Cut,Split,app_nil_r.
      rewrite EqLen in Guard |- *.
      exact (carry_variables _ _ _ _ _ _ _ _ Guard (variable_interval _ _ _ _ _
        (reads_terms_only _ _ _ _ (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk)))).
    + right;right.
      exists tau,fs,cf,P,b,ds,limits,G,St,ts,idx,xs,test,ok,bad,result,yes,no,Q,clock.
      split;[exact Pos|]. split;[exact Nonempty|]. split;[exact Site|].
      split;[exact Old|]. split;[exact Later|]. split;[exact Debit|]. split;[exact Key|].
      split;[exact Model|]. split;[exact Builder|]. split;[exact Paid|]. split;[exact Room|].
      split;[exact Gather|]. split;[exact Time|]. split;[exact Missing|]. split;[exact Get|]. split;[exact Fits|].
      split;[exact After|]. split;[exact Push|]. split;[exact StateR|].
      exists (pre ++ events),D,e,post,site,live.
      split;[now rewrite Cut,Split,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Go)|].
      split;[exact Rest|]. split;[exact Seen|]. split.
      2: { exact (current_reads _ _ _ _ _ _ _ _ _
        (current_move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Model StateR eq_refl eq_refl eq_refl Current)
        (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk)). }
      assert (Kept : lookup (S d) U = Some (Cell g (enc_expression rows 0))).
      { unfold U,new_local,N,frame_at. cbn [born memory next].
        rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
        rewrite Put,NativeCxxHeapLogic.lookup_update_other by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
      refine (carried_terms _ _ _ Ready Ow Fit Earlier Prior pre data site events _ tau own h reg H U (S idx)
        picks live cmd stack R (S clock) Beg Go ltac:(rewrite Cut,Split,!length_app;lia) eq_refl At Seen (Course _) Walk
        (S d) g _ rows 0 Kept _ Terms).
      unfold R. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
      destruct (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Push) as [cl ->].
      change (root (variables_at a)) with a.
      rewrite NativeCxxHeapLogic.lookup_update_other by lia. exact Kept.
Qed.

From CppL Require Import NativeUnrTablePathWrite NativeUnrTablePathEmplace NativeUnrTableAllocation
  NativeUnrTableRegionUpdate NativeUnrTableCacheTag NativeUnrTableRegistrationNext.
From CppL Require NativeUnrTableLiteralReturn NativeUnrTableCallbacks NativeUnrTableLoan NativeUnrTableDonors.

Lemma variable_site : forall R M c D a f idx k,
  NativeUnrTableReceivers.linked R M c D (vars_call a (at_cell idx) (at_cell f) k) ->
  exists slot tag vt budget, addresses R (vars a) = Some slot /\ table_in D slot tag vt /\
    fetch M (vars a) = Some (map_value T_variables (rows vt)) /\ variable_budget vt budget.
Proof.
  intros * Link. inversion Link;subst.
  do 4 eexists. split;[eassumption|]. split;[eassumption|]. split;eassumption.
Qed.

From CppL Require NativeUnrTablePickedWalk.

(* The last comparison in a refused search is an actual callback, even
   when a prefix of either subtree has already been inspected. *)
Lemma comparison_storage : forall E ks t M p q g c start ms out,
  NativeUnrTablePickedWalk.picked_walk E ks t M p q g c start ms out ->
  forall a b err, In (Refused a b err) ms -> NativeCxxLogic.only_allocation err.
Proof.
  intros * Walk. induction Walk;intros x1 x2 err Seen.
  - apply in_map_iff in Seen as (n & Eq & _). discriminate.
  - destruct Seen as [Eq|Seen].
    + destruct r as [bit|ex];[discriminate|]. injection Eq as _ _ ->.
      match goal with
      | H : NativeUnrTableCallbacks.typed_reply _ _ _ _ |- _ =>
         destruct H as (_ & _ & _ & _ & _ & _ & Kind);exact Kind
      end.
    + exact (IHWalk _ _ _ Seen).
Qed.

Definition recorded_variables i init n z a pre suffix fs N :=
  let now := (pre ++ fs)%list in
  ~ calls_before (reads_field (vars a)) i init a (List.length now) /\
  (forall lo, List.length pre < lo -> field_since i init a F_variables_ lo (List.length now)) /\
  (forall full, full = pre ++ suffix -> n = List.length full ->
     variables_recorded i init full z a N now).

(* The endpoint may be the next table call or an expression copy.
   Preserve both the segment's actual client and its clock-adjusted reply. *)
Definition client_terminal i init n (z : NativeUnrTableRouting.point) dest eligible :=
  at_client z dest /\ complete_walk eligible z /\
  forall pre y suffix out tau own h K u ex,
    let target := (actual i,(tau,NativeUnrBufferHost.PUnwound ex K own h)) in
    List.length pre + List.length suffix <= n -> runs (initial i init) pre y ->
    runs y suffix z -> snd y = (A.outside false out target,0) ->
    client_at i target (tau,Unwound ex K u) -> NativeCxxLogic.only_allocation ex -> False.

Lemma table_terminal : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall z dest eligible, calling (snd (z : NativeUnrTableRouting.point)) = Some dest ->
  client_terminal i init n z dest eligible.
Proof.
  intros * Ready Ow Fit Earlier z dest eligible Call.
  split.
  - destruct (called _ _ Call) as (flag & old & op & notes & policy & Eq & _).
    exists old. now rewrite Eq.
  - split;[exact (complete_to_call _ _ _ Call)|].
    intros * Bound Beg Run Here At.
    exact (no_storage_before_table _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ _ dest
      Bound Beg Run Here At Call).
Qed.

Definition member_receipt x first path last out final :=
  exists site fs mid back num ticks,
    calling (snd x) = Some first /\ locate (fst (fst x)) first = Some site /\
    path = fs ++ List.repeat Tick ticks /\ runs x fs mid /\ runs mid (List.repeat Tick ticks) last /\
    body (AtSite site first) fs (AtClient out back) /\
    snd mid = (A.outside false out back,num) /\ fst (fst mid) = save (fst (fst x)) out /\
    walk NativeUnrBufferEndpoint.point event non_table_step back (List.repeat Tick ticks) final /\ snd last = (A.outside false out final,0) /\
    NativeUnrTableRegionUpdate.response_memory back = NativeUnrTableRegionUpdate.response_memory final.

Lemma variables_after_receipt : forall i init, ready i -> owed i -> fit (environment i) ->
  forall pre u v sigma own h k K a addr idx path last out final,
  let cmd := Invoke 137 [RLoc (vars a);RMove (at_cell addr);RLoc (at_cell idx)] k in
  let first := at_host i sigma own h cmd K in
  runs (initial i init) pre (u,v) -> a < NativeUnrTableRouting.clock (u,v) ->
  member_receipt (u,v) first path last out final ->
  recorded_after i init (pre ++ path) last
    (fun full z => variables_recorded i init full z a
       (NativeUnrTableRegionUpdate.response_memory final) (pre ++ path)).
Proof.
  intros * Ready Ow Fit. intros * Run Old
    (site & fs & x & back & num & ticks & Call & Found & -> & Head & Go & ActualAt & Back &
     Saved & Ticks & Last & Same).
  intros full z suffix Total Rest Earlier Prior rs Get state Life Keep field Here.
  set (events := List.repeat Tick ticks) in *.
  pose proof (routed_join _ _ _ _ _ Run Head) as Before.
  assert (Lt : List.length pre < List.length full).
  { rewrite Total,!length_app. destruct fs;[inversion ActualAt|cbn [List.length];lia]. }
  assert (Recorded : recorded_field i init full z a F_variables_ T_variables rs (pre ++ fs)).
  { refine (field_recorded i init full z Ready Ow Fit Earlier Prior pre u v sigma own h K 137
      [RLoc (vars a);RMove (at_cell addr);RLoc (at_cell idx)] k
      site fs _ _ x (events ++ suffix) a F_variables_ T_variables rs ltac:(discriminate) Old Lt
      ltac:(now rewrite Total,!app_assoc) Run Call eq_refl Found ActualAt Head Saved
      (routed_join _ _ _ _ _ Go Rest) ltac:(rewrite Back;eexists;reflexivity) _).
    rewrite Same. exact Get. }
  refine (Recorded state Life (field_since_join _ _ _ _ _ _ _ _ Keep) Here).
  rewrite app_assoc,(length_app (pre ++ fs) events).
  refine (client_selected _ _ _ _ _ _ _ _ _ Before ltac:(rewrite Back;eexists;reflexivity) Ticks _).
  intros pref y who held mem J id args cb Start0 Short0 Lower0. lia.
Qed.

Lemma indexed_write_during : forall (eligible : NativeUnrBufferEndpoint.point -> Prop) i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre u v e es z dest sigma own h K a addr idx ix M c w s t fields after,
  let cmd := vars_call a (at_cell idx) (at_cell addr) after in
  let first := at_host i sigma own h cmd K in
  List.length pre + List.length (e::es) <= n ->
  runs (initial i init) pre (u,v) -> calling v = Some first ->
  runs (u,v) (e::es) z -> client_terminal i init n z dest eligible ->
  (forall tau saved r, eligible (response_point (actual i) tau own saved (fun _ => after) K r 0)) ->
  client_at i first (sigma,Running cmd K (State M c)) ->
  NativeKernelLinearValues.key_fits (w,s,t) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (enc_typed w s t) ->
  fetch M (at_cell idx) = Some (V_index ix) ->
  fits_index ix ->
  (forall n bits cmd, after <> NativeUnrLibrary.turn_number (S n) bits (fun _ => cmd)) ->
  exists vt fs x post out tau saved N f r,
    let target := (tau, ends (fun _ => after) K (State N f) r) in
    let back := response_point (actual i) tau own saved (fun _ => after) K r 0 in
    member_receipt (u,v) first fs x out back /\
    e::es = fs ++ post /\ runs (u,v) fs x /\ runs x post z /\
    snd x = (A.outside false out back,0) /\ fst (fst x) = save (fst u) out /\
    client_at i back target /\ c <= f /\
    fetch M (vars a) = Some (map_value T_variables (rows vt)) /\
    NativeUnrTableRegistrationFlow.recorded a addr vt (enc_typed w s t) ix M N /\
    (forall p ps, stored_terms (fst u) p ps -> stored_terms (fst (fst x)) p ps) /\
    (forall p select, p <> vars a -> calls_in (reads_field p) i init select (List.length pre) ->
       calls_in (reads_field p) i init select (List.length (pre ++ fs))) /\
    recorded_variables i init n z a pre (e::es) fs N /\
    match r with
    | Normal _ =>
        (rows vt = [] -> fetch N (vars a) = Some (map_value T_variables [(enc_typed w s t,V_index ix)])) /\
        (forall ds limits G fuel St,
          NativeKernelLinear.builder_at M a ds limits G fuel (pushed_state St w s t) ->
          Linear.find_var (Linear.svarmap St) w s t = None ->
          ix = List.length (Linear.svars St) -> a < addr ->
          NativeKernelLinear.builder_at N a ds limits G fuel (indexed_state St w s t))
    | Thrown _ => False
    end.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Run Call Path (End & Quiet & NoThrow) PaidEnd At Good Builder Key Index Size Plain.
  assert (Lt : List.length pre < n) by (cbn [List.length] in Len;lia).
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior pre u v sigma own h K 137
    [RLoc (vars a);RMove (at_cell addr);RLoc (at_cell idx)] (fun _ => after) Lt Run Call)
    as (pi & Past & View & Owned & Link).
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Source.
  rewrite Source in Link.
  destruct (variable_site (fst u) M c _ a addr idx after Link) as (slot & tag & vt & budget & Addr & Stored & Vars & Budget).
  destruct (member_until_client _ _ _ _ _ _ Path Call End)
    as (site & fs & x & post & out & back & num & Found & Cut & Head & Tail & Text & Back & Saved & Done & _).
  assert (Free : NativeUnrTableLoan.delivered false (AtClient out back) = false)
    by (unfold NativeUnrTableLoan.delivered;destruct (snd (snd back));reflexivity).
  change (snd x = (A.outside (NativeUnrTableLoan.delivered false (AtClient out back)) out back,num)) in Back.
  rewrite Free in Back.
  pose proof (located_at (fst u) (actual i) sigma own h 137
    [RLoc (vars a);RMove (at_cell addr);RLoc (at_cell idx)] (fun _ => after) K
    (vars a) slot site eq_refl Addr Found) as Located.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  assert (Origin : launched i init n (fst u) (AtClient out back)).
  { exists pre,u,v,first,site,fs. exact (conj Lt (conj Run (conj eq_refl (conj Call (conj Found Text))))). }
  pose proof (returned_with _ (saved_change NativeUnrTableCacheTag.launched_cache)
    (fun R t => unchanged_space R t (NativeUnrTableProjection.slot t)) _ _ _ _ _ _ Ready Ow Fit Prior Earlier Origin Owned) as Frame.
  assert (Fields : forall p select, p <> vars a -> calls_in (reads_field p) i init select (List.length pre) ->
      calls_in (reads_field p) i init select (List.length (pre ++ fs))).
  { intros p choose Away Before. rewrite length_app.
    refine (member_selected (reads_field p) i init choose pre (u,v) first site fs out back sigma own h K 137
      [RLoc (vars a);RMove (at_cell addr);RLoc (at_cell idx)] (fun _ => after) Run Call eq_refl _ Found Text Before).
    intros tail Eq. exfalso. injection Eq as Same _. exact (Away (eq_sym Same)). }
  pose proof Text as ActualAt. rewrite Located in Text.
  destruct (space (fst u)) as [D m] eqn:Heap.
  assert (Live : variable_link a M D m slot tag vt).
  { split;[exact Stored|]. split;[exact Small|exact Vars]. }
  destruct (variables_emplace i (turn (actual i)) sigma own h (fun _ => after) K M c a D m slot tag vt
    addr idx ix w s t [] (calls (fst u)) (claims (fst u)) TReturn [] budget fields At Live Builder Key Index
    Size Budget Good)
    as (g & marks & earlier & notes & res & d & policy & qs & last & extra & N & f & r & trace & tau &
      saved & final & vt' & physical & version & events & clock & Map & Split & Result & Script & _ & _ & _ & Le &
      Cost & Paid & Change & Written & Steps & Equal & InvokeCall & BackAt & Marked & Next & Walk & Safe &
      Price & Nonempty & More).
  pose proof (selected_write i sigma own h (fun _ => after) K M c a (local_store site) D m
    (calls (fst u)) (claims (fst u)) slot tag vt addr idx ix w s t fields g res d extra policy trace tau
    saved N f r final vt' physical version events clock At Live Builder Key Map Change Written Equal
    InvokeCall BackAt Next Walk Safe Price Nonempty More) as Delivered.
  destruct Delivered as (_ & _ & Actual & Ticks & _ & _ & _ & _ & _ & Last & _).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Actual eq_refl) as [_ Same].
  injection Same as -> ->.
  set (ticks := List.repeat Tick (f - next (client final))) in *.
  assert (FreeTicks : requests ticks = []).
  { unfold ticks. generalize (f - next (client final)). intros j. induction j;[reflexivity|exact IHj]. }
  destruct (Quiet _ _ _ x post Ticks FreeTicks (PaidEnd _ _ _) Tail ltac:(eexists;rewrite Back;reflexivity))
    as (last0 & rest & Parts & Go & Rest & _).
  destruct (counted_frame _ _ _ Ticks _ _ _ _ Back Go) as (count & LastAt & Kept).
  assert (Short : List.length ((pre ++ fs) ++ ticks) <= n).
  { rewrite !length_app. rewrite Cut,Parts,!length_app in Len. lia. }
  pose proof (routed_join _ _ _ _ _ Run Head) as Before.
  pose proof (routed_join _ _ _ _ _ Before Go) as Reached.
  pose proof (NativeUnrTableLiteralReturn.immediate_reply _ _ _ Ready Ow Fit Earlier
    false _ _ _ _ _ _ _ _ _ _ Short Reached LastAt (fun _ => Plain)) as Zero. subst count.
  assert (EqualStore : fst (fst last0) = fst (fst x)).
  { apply Kept. apply Forall_forall. intros x0 Member.
    apply repeat_spec in Member. subst x0. exact I. }
  let out := lazymatch type of LastAt with snd _ = (A.outside false ?o _,_) => o end in
  assert (Receipt : member_receipt (u,v) first (fs ++ ticks) last0 out
    (response_point (actual i) tau own (NativeUnrTableCallbacks.at_clock saved f) (fun _ => after) K r 0)).
  { eexists _,fs,x,_,num,(f - next (client final)).
    refine (conj Call (conj Found (conj eq_refl (conj Head (conj Go _))))).
    refine (conj ActualAt (conj Back (conj Saved (conj Ticks (conj LastAt _))))).
    destruct r;reflexivity. }
  eexists vt,(fs ++ ticks),last0,rest,_,tau,(NativeUnrTableCallbacks.at_clock saved f),N,f,r.
  split;[exact Receipt|].
  split;[now rewrite Cut,Parts,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Head Go)|].
  split;[exact Rest|]. split;[exact LastAt|]. split;[now rewrite EqualStore|].
  split;[exact Last|]. split;[exact Le|]. split;[exact Vars|].
  split;[exact (result_writes _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change)|]. split.
  { intros p ps (q & gen & tree & Loc & Table & Rows).
    rewrite EqualStore,Saved. exists q,gen,tree. split;[exact Loc|]. split;[|exact Rows].
    refine (saved_table _ _ _ _ _ _ _ Frame Loc _ Table).
    change (q <> slot). intros ->.
    pose proof (NativeUnrTableDonors.place_paths _ _ (slot_unique _ _ _ _ (directory_owned _ Owned) Addr Loc)) as Same.
    discriminate Same. }
  split.
  { intros p choose Away Seen. rewrite app_assoc,length_app.
    exact (client_selected _ _ _ _ _ _ _ _ _ Before ltac:(rewrite Back;eexists;reflexivity) Ticks (Fields _ choose Away Seen)). }
  split.
  { assert (Old : a < NativeUnrTableRouting.clock (u,v)).
    { rewrite (active_member_clock _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ Run Lt Call At).
      exact (NativeCxxLogic.fetch_root _ _ _ _ Builder (running_below _ _ _ _ _ _ _ _ At)). }
    assert (Pass : forall lo, List.length pre < lo ->
        field_since i init a F_variables_ lo (List.length (pre ++ (fs ++ ticks)))).
    { intros lo Bound. rewrite app_assoc,length_app.
      refine (client_selected _ _ _ _ _ _ _ _ _ Before ltac:(rewrite Back;eexists;reflexivity) Ticks _).
      exact (member_tail _ _ _ _ _ _ _ _ _ _ Run Call Found ActualAt Head a F_variables_ _ Bound). }
    split.
    - intro No. assert (Larger : List.length pre < List.length (pre ++ (fs ++ ticks))).
      { rewrite !length_app. destruct fs;[inversion ActualAt|cbn [List.length];lia]. }
      specialize (No pre (u,v) sigma own h K 137%positive
        [RLoc (vars a);RMove (at_cell addr);RLoc (at_cell idx)] (fun _ => after)
        Run Larger Old Call _ eq_refl). discriminate.
    - split;[exact Pass|]. intros full0 Total Eq. subst n.
      pose proof (variables_after_receipt i init Ready Ow Fit pre u v sigma own h (fun _ => after) K a addr idx
        _ _ _ _ Run Old Receipt full0 z rest ltac:(now rewrite Total,Cut,Parts,!app_assoc)
        Rest Earlier Prior) as Current.
      assert (SameMemory : NativeUnrTableRegionUpdate.response_memory
        (response_point (actual i) tau own (NativeUnrTableCallbacks.at_clock saved f) (fun _ => after) K r 0) = N)
        by (destruct r;destruct Last as [[_ See] _];inversion See;reflexivity).
      now rewrite SameMemory in Current. }
  destruct r as [v'|err].
  - split.
    + intro Empty. specialize (Nonempty v' eq_refl).
      destruct More as [(_ & -> & _ & _)|(j & _ & _ & Rows & _)].
      * exact (False_rect _ (proj1 Nonempty Empty)).
      * pose proof (proj2 (proj2 Next)) as Get. rewrite Rows,Empty in Get. destruct j;exact Get.
    + intros ds limits G fuel St Model Missing Length Older.
      pose proof (walk_marks _ _ _ _ _ _ _ _ _ _ _ Steps) as Typed.
      rewrite Split in Typed. apply Forall_app in Typed as [PrefixMarks _].
      exact (builder_after_emplace _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Model Vars Missing Length Older Size Good Result PrefixMarks Change).
  - refine (NoThrow ((pre ++ fs) ++ ticks) last0 rest
      _ tau own (NativeUnrTableCallbacks.at_clock saved f) K (State N f) err _
      Reached Rest LastAt Last _).
    + rewrite !length_app. rewrite Cut,Parts,!length_app in Len. lia.
    + destruct res as [[j [|]]|exception];cbn [variable_result] in Change.
      * destruct Change as (_ & _ & _ & Eq). discriminate.
      * destruct Change as [_ Change]. destruct (serve (actual i) d 0 [Row (i_key T_variables) (i_value T_variables)]) eqn:Serve in Change.
        -- destruct Change as (_ & _ & Eq). injection Eq as <-. exact (serve_kind _ _ _ _ _ Serve).
        -- destruct Change as (_ & Eq & _). discriminate.
      * destruct Change as (_ & _ & _ & Eq). injection Eq as <-.
        destruct (refused_walks _ _ _ _ _ Result) as (front & l & other & _ & _ & _ & Same & _).
        apply (comparison_storage _ _ _ _ _ _ _ _ _ _ _ Steps l other).
        rewrite Split,Same. apply in_or_app. left. apply in_or_app. right. now left.
Qed.

Lemma indexed_write_return : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre u v e es z dest sigma own h K a addr idx ix M c w s t fields after,
  let cmd := vars_call a (at_cell idx) (at_cell addr) after in
  let first := at_host i sigma own h cmd K in
  List.length pre + List.length (e::es) <= n ->
  runs (initial i init) pre (u,v) -> calling v = Some first ->
  runs (u,v) (e::es) z -> calling (snd z) = Some dest ->
  client_at i first (sigma,Running cmd K (State M c)) ->
  NativeKernelLinearValues.key_fits (w,s,t) ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (enc_typed w s t) ->
  fetch M (at_cell idx) = Some (V_index ix) ->
  fits_index ix ->
  (forall n bits cmd, after <> NativeUnrLibrary.turn_number (S n) bits (fun _ => cmd)) ->
  exists vt fs x post out tau saved N f r,
    let target := (tau, ends (fun _ => after) K (State N f) r) in
    let back := response_point (actual i) tau own saved (fun _ => after) K r 0 in
    e::es = fs ++ post /\ runs (u,v) fs x /\ runs x post z /\
    snd x = (A.outside false out back,0) /\ fst (fst x) = save (fst u) out /\
    client_at i back target /\ c <= f /\
    fetch M (vars a) = Some (map_value T_variables (rows vt)) /\
    NativeUnrTableRegistrationFlow.recorded a addr vt (enc_typed w s t) ix M N /\
    (forall p ps, stored_terms (fst u) p ps -> stored_terms (fst (fst x)) p ps) /\
    (forall p select, p <> vars a -> calls_in (reads_field p) i init select (List.length pre) ->
       calls_in (reads_field p) i init select (List.length (pre ++ fs))) /\
    recorded_variables i init n z a pre (e::es) fs N /\
    match r with
    | Normal _ =>
        (rows vt = [] -> fetch N (vars a) = Some (map_value T_variables [(enc_typed w s t,V_index ix)])) /\
        (forall ds limits G fuel St,
          NativeKernelLinear.builder_at M a ds limits G fuel (pushed_state St w s t) ->
          Linear.find_var (Linear.svarmap St) w s t = None ->
          ix = List.length (Linear.svars St) -> a < addr ->
          NativeKernelLinear.builder_at N a ds limits G fuel (indexed_state St w s t))
    | Thrown _ => False
    end.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Run Call Path End At Good Builder Key Index Size Plain.
  destruct (indexed_write_during (fun _ => True) _ _ _ Ready Ow Fit Earlier Prior
    pre u v e es z dest sigma own h K a addr idx ix M c w s t fields after
    Len Run Call Path (table_terminal _ _ _ Ready Ow Fit Earlier _ _ _ End)
    ltac:(intros;exact I) At Good Builder Key Index Size Plain)
    as (vt & fs & x & post & out & tau & saved & N & f & r & _ & Return).
  exists vt,fs,x,post,out,tau,saved,N,f,r. exact Return.
Qed.

Definition recorded_factor open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let k := factor_callback env (prepared_exit n) d w j (Some tail) in
  let p := NativeUnrTablePathValue.item_at d 0 j in let arg := borrowed ty (NativeUnrTablePathState.factor_slot p) in
  let L := expression_cells M d w s poly g rows 0 in
  exists fs cf P b ds limits G St ts idx xs test ok bad result yes no Q clock,
    let cv := conversion_branch test ok bad in
    let cont := registration_continuation a arg c b idx test ok bad result yes no clock in
    let u := Normalize.rfactors w s fs in
    let frames := Automatic b :: division_stack c k K in
    let N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true) in
    nth_error (fst poly) j = Some (fs,cf) /\ fs <> [] /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt
      (index_code (SSeq (division_selection cv result yes no) final_index)))) /\
    a < c /\ S (S c) <= b /\ took_level a L (Nat.pred fuel_bound) P /\
    NativeKernelLinearValues.key_fits (w,s,u) /\
    NativeKernelLinear.builder_at N a ds limits G (Nat.pred (Nat.pred fuel_bound)) St /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) St /\
    NativeUnrTablePathCoverage.accounted St /\ NativeUnrTablePathCoverage.cache_room 0 St /\
    NativeKernelLinearValueModel.gathered (NativeKernelInterface.signature_of ds)
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) (NativeUnrTableFreshTerms.constraints_only prefix_rows) w s (fst poly)
      j St ts rows /\
    S b <= idx /\ Linear.find_var (Linear.svarmap St) w s u = None /\
    fetch N (variables_at a) = Some (variables xs) /\ fits_index (List.length xs) /\
    let J := Automatic clock :: Automatic idx :: frames in
    let R := (clock,Cell 0 (enc_of_term u)) :: Q in
    S idx <= clock /\
    assign true (new_local N idx xs) (variables_at a) (appended xs (variable_fields w s u)) = Some Q /\
    NativeKernelLinear.builder_at R a ds limits G (Nat.pred (Nat.pred fuel_bound)) (pushed_state St w s u) /\
    exists tree T rho tick,
      List.length xs = List.length (Linear.svars St) /\ S clock <= tick /\
      NativeCxxLogic.below (S clock) R /\
      NativeUnrTableRegistrationFlow.recorded a b tree (enc_typed w s u) (List.length xs) R T /\
      NativeKernelLinear.builder_at T a ds limits G (Nat.pred (Nat.pred fuel_bound)) (indexed_state St w s u) /\
      fetch R (at_cell b) = Some (enc_typed w s u) /\
      fetch R (at_cell idx) = Some (V_index (List.length xs)) /\
      tracked_term open_case i init es z a T rho own cont J T tick (S d) rows.

Lemma emplace_in_run : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest own M n F w s poly j g rows term ty f key d tail c,
  calling (snd z) = Some dest -> value_frame a n F M -> a < d ->
  recording_variable open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  recorded_factor open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Frame Low
    (tau & fs & cf & P & b & ds & limits & G & St & ts & idx & xs & test & ok & bad & result & yes & no & Q & clock &
     Pos & Nonempty & Site & Old & Later & Debit & Key & Model & Builder & Paid & Room & Gather &
     Time & Missing & Get & Fits & After & Push & StateR &
     pre & data & e & post & site & h & Cut & Beg & Rem & At & Terms & Current).
  set (env := prepared_env a term ty n f key) in *.
  set (k := factor_callback env (prepared_exit n) d w j (Some tail)) in *.
  set (p := NativeUnrTablePathValue.item_at d 0 j) in *.
  set (arg := borrowed ty (NativeUnrTablePathState.factor_slot p)) in *.
  set (K := expression_stack d F) in *.
  set (L := expression_cells M d w s poly g rows 0) in *.
  set (r := Nat.pred (Nat.pred fuel_bound)) in *.
  set (u := Normalize.rfactors w s fs) in *.
  set (frames := Automatic b :: division_stack c k K) in *.
  set (N := (b,Cell 0 (enc_typed w s u)) :: memory (frame_at a P c true)) in *.
  set (J := Automatic clock :: Automatic idx :: frames) in *.
  set (R := (clock,Cell 0 (enc_of_term u)) :: Q) in *.
  set (cont := registration_continuation a arg c b idx test ok bad result yes no clock) in *.
  set (picks := fun n => tau (S n)) in *.
  destruct (registered_variables _ _ _ _ Push) as [_ Outside].
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ StateR) as [fields Read].
  assert (Typed : fetch R (at_cell b) = Some (enc_typed w s u)).
  { unfold R. rewrite NativeCxxLogic.fetch_there by (change (b <> clock);lia).
    rewrite Outside by (change (b <> a);lia). unfold new_local.
    rewrite NativeCxxLogic.fetch_there by (change (b <> idx);lia). apply NativeCxxLogic.fetch_here. }
  assert (Index : fetch R (at_cell idx) = Some (V_index (List.length xs))).
  { unfold R. rewrite NativeCxxLogic.fetch_there by (change (idx <> clock);lia).
    rewrite Outside by (change (idx <> a);lia). apply NativeCxxLogic.fetch_here. }
  destruct (indexed_write_return i init (List.length es) Ready Ow Fit Earlier Prior
    pre data _ e post z dest picks own h J a b idx (List.length xs) R (S clock) w s u fields cont
    ltac:(rewrite Cut,length_app;lia) Beg eq_refl Rem End At Key Read Typed Index Fits
    ltac:(intros;discriminate))
    as (tree & events & x & rest & out & rho & live & T & tick & answer &
      Split & Head & Tail & Back & Save & EndAt & Elapsed & Vars & Update & Preserve & Others & (_ & _ & Written) & Done).
  assert (Whole : es = (pre ++ events) ++ rest) by now rewrite Cut,Split,app_assoc.
  pose proof (routed_join _ _ _ _ _ Beg Head) as Before.
  destruct answer as [v|err];[|contradiction].
  destruct (variables_in_builder _ _ _ _ _ _ _ Model) as (ys & Check & _ & Size & _).
  rewrite Get in Check. injection Check as <-.
  exists fs,cf,P,b,ds,limits,G,St,ts,idx,xs,test,ok,bad,result,yes,no,Q,clock.
  split;[exact Pos|]. split;[exact Nonempty|]. split;[exact Site|].
  split;[exact Old|]. split;[exact Later|]. split;[exact Debit|]. split;[exact Key|].
  split;[exact Model|]. split;[exact Builder|]. split;[exact Paid|]. split;[exact Room|].
  split;[exact Gather|]. split;[exact Time|]. split;[exact Missing|]. split;[exact Get|]. split;[exact Fits|].
  split;[exact After|]. split;[exact Push|]. split;[exact StateR|].
  exists tree,T,rho,tick. split;[exact Size|]. split;[exact Elapsed|].
  split;[exact (running_below _ _ _ _ _ _ _ _ At)|]. split;[exact Update|].
  pose proof (proj2 Done _ _ _ _ _ StateR Missing Size ltac:(lia)) as Updated.
  split;[exact Updated|].
  split;[exact Typed|]. split;[exact Index|].
  pose proof (Preserve _ _ Terms) as Kept.
  destruct x as [D X]. cbn [snd] in Back. subst X.
  exists (pre ++ events),D,rest,out,live.
  refine (conj Whole (conj Before (conj Tail (conj EndAt (conj Kept _))))).
  destruct Current as [Gone|[_ (Reads & Empty & Divs & NoDiv)]];[now left|right].
  split;[exact (Written es Cut eq_refl)|]. split.
  - exact (Others (NativeCxxValue.member (at_cell a) F_values_) _ ltac:(discriminate) Reads).
  - split;[exact (no_saved_values _ _ _ _ _ _ _ Updated (empty_cache_model _ _ _ _ _ _ _ StateR Empty))|].
    split;[exact (Others (NativeCxxValue.member (at_cell a) F_divisions_) _ ltac:(discriminate) Divs)|].
    exact (proj2 (empty_division_model _ _ _ _ _ _ _ Updated)
      (proj1 (empty_division_model _ _ _ _ _ _ _ StateR) NoDiv)).
Qed.
