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

Definition indexed_variable i init es z a own M n F w s poly j g rows term ty f key d tail c :=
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
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits)) Linear.empty w s (fst poly)
      j St ts rows /\
    S b <= idx /\ Linear.find_var (Linear.svarmap St) w s u = None /\
    fetch N (variables_at a) = Some (variables xs) /\ fits_index (List.length xs) /\
    routed_term i init es z tau own reg (Automatic idx :: frames) (new_local N idx xs) (S idx) (S d) rows.

Lemma miss_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest own M n F w s poly j g rows term ty f key d tail c,
  calling (snd z) = Some dest -> value_frame a n F M -> save_input a d key M w s -> a < d ->
  next_factor i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  missing_variable i init es z a own M n F w s poly j g rows term ty f key d tail c ->
  rejected_at_limit i init es z a own M n F \/
  indexed_variable i init es z a own M n F w s poly j g rows term ty f key d tail c.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Frame Input Low Next
    (tau & fs & cf & P & b & rest & ds & limits & G & St & ts & clock &
     Pos & Nonempty & Site & Old & Later & Debit & Key & Model & Builder & Paid & Room & Gather &
     Time & Missing & pre & data & suffix & site & h & Cut & Beg & Rem & At & Terms).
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
    destruct (follow_terms i init es z Ready Ow Fit Earlier Prior pre data site suffix tau own h
      frames N (S (S clock)) (S d) g _ rows 0 cmd reg (Automatic idx :: frames)
      (new_local N idx xs) (S idx) [] dest Cut Beg Rem End At Kept
      ltac:(unfold new_local;rewrite NativeCxxHeapLogic.lookup_cons_ne by lia;exact Kept)
      Terms (passage_join _ _ _ _ _ _ Test Born)) as (before & D & post & live & Facts).
    exists tau,fs,cf,P,b,ds,limits,G,St,ts,idx,xs,test,ok,bad,result,yes,no.
    split;[exact Pos|]. split;[exact Nonempty|]. split;[exact Branch|].
    split;[exact Old|]. split;[exact Later|]. split;[exact Debit|]. split;[exact Key|].
    split;[exact Model|]. split;[exact Builder|]. split;[exact Paid|]. split;[exact Room|].
    split;[exact Gather|]. split;[lia|]. split;[exact Missing|]. split;[exact Get|]. split;[exact Fits|].
    now exists before,D,post,site,live.
Qed.
