(* Keep the physical path to the first recursive variable call of
   define_division. Include failed requests and the guard's early return. *)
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
From CppL Require Import NativeUnrTablePathConversion NativeUnrTableRangeSteps NativeUnrTablePathSingleton
  NativeUnrTablePathReturn NativeUnrTablePathRank.
From CppL Require NativeUnrTableBuildPrefix.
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
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation anchored n K := (In (S n) (NativeUnrBufferStack.automatics K)).

(* Keep an actual path from the start of registration. Source and
   table events can differ, but each request and its clock agree. *)
Definition followed p source_events q :=
  exists events, physical_path p events q /\ requests events = requests source_events.

Lemma follow_part : forall p es q ns fs r,
  followed p es q -> physical_path q fs r -> requests fs = requests ns ->
  followed p (es ++ ns) r.
Proof.
  intros * (events & Run & Same) Next Price.
  exists (events ++ fs). split; [eapply physical_join; eassumption|].
  unfold requests in *. now rewrite !flat_map_app,Same,Price.
Qed.

Lemma follow_client : forall p es q fs r,
  followed p es q -> host_walk q fs r -> followed p (es ++ fs) r.
Proof.
  intros * Previous Next.
  eapply follow_part; [exact Previous|exact (physical_client _ _ _ Next)|reflexivity].
Qed.

(* The same suffix extends both executions. A source may switch the
   policy at comparison calls, but it never restarts its history. *)
Definition following (start : NativeUnrBufferEndpoint.point * list event) history node :=
  exists suffix, history = snd start ++ suffix /\ followed (fst start) suffix node.

Lemma follow_here : forall p pre, following (p,pre) pre p.
Proof.
  intros. exists []. split; [now rewrite app_nil_r|].
  exists []. split; [apply physical_client; constructor|reflexivity].
Qed.

Lemma extend_part : forall start history p es fs q,
  following start history p -> physical_path p fs q -> requests fs = requests es ->
  following start (history ++ es) q.
Proof.
  intros * (suffix & -> & Prior) Walk Cost.
  exists (suffix ++ es). split; [now rewrite app_assoc|].
  eapply follow_part; [exact Prior|exact Walk|exact Cost].
Qed.

Lemma extend_client : forall start history p es q,
  following start history p -> host_walk p es q ->
  following start (history ++ es) q.
Proof.
  intros * Prior Walk.
  eapply extend_part; [exact Prior|exact (physical_client _ _ _ Walk)|reflexivity].
Qed.

Lemma join_prefix : forall first past p pre history q,
  followed first past p -> following (p,pre) history q ->
  exists suffix, history = pre ++ suffix /\ followed first (past ++ suffix) q.
Proof.
  intros * Before (suffix & Same & events & Walk & Price).
  exists suffix. split; [exact Same|].
  eapply follow_part; [exact Before|exact Walk|exact Price].
Qed.

Definition gate_end i origin first own (close : closing) policy history sigma saved k K M f r :=
  let dst := (sigma,ends k K (State M f) r) in
  let node := response_point (actual i) sigma own saved k K r 0 in
  following first history node /\ through_call i origin (table_reply i policy) history dst /\
  client_at i node dst /\ close policy history dst.

Definition at_limit i origin first own close :=
  exists policy history sigma held K M c fail,
    let r := diagnostic_result (actual i) c exhausted in
    let f := diagnostic_clock (actual i) c exhausted in
    gate_end i origin first own close policy history sigma held fail K M f r.

Lemma limit_path : forall i origin first own close policy history sigma held K M c fail stamp,
  let cmd := report_limit fail in
  let d := (sigma,Running cmd K (State M c)) in
  let p := at_host i sigma own held cmd K in
  following first history p -> through_call i origin (table_reply i policy) history d ->
  client_at i p d -> resumes i origin stamp close -> anchored stamp K ->
  at_limit i origin first own close.
Proof.
  intros * Walk Run At Finish Slot.
  set (r := diagnostic_result (actual i) c exhausted).
  set (f := diagnostic_clock (actual i) c exhausted).
  destruct (client_progress i origin history policy sigma own held cmd K M c fail K (State M f) r _
    Run At (report_passage _ _ _ _ _ _))
    as (es & events & final & Cost & Paid & Ready & Full & Back).
  exists policy,(history ++ es),sigma,final,K,M,c,fail.
  split; [eapply extend_part; [exact Walk|exact (physical_client _ _ _ Ready)|now rewrite Cost]|].
  split; [exact Full|]. split; [exact Back|].
  apply (Finish _ _ _ Full). destruct r; exact Slot.
Qed.

Definition division_exit i origin first own close k K a fuel :=
  exists policy history sigma held M f r,
    gate_end i origin first own close policy history sigma held k K M f r /\
    NativeKernelLinear.level_at M a fuel /\
    (r = Normal (accepted VUnit) \/ exists err, r = Thrown err).

(* A copy or duplicate exits before an insertion.  Record the actual
   release assignment, including when a failed allocation unwinds. *)
Definition division_released i origin first own close k K a fuel (post : NativeCxxLogic.heap -> Prop) :=
  exists policy history sigma held M f r,
    gate_end i origin first own close policy history sigma held k K M f r /\
    NativeKernelLinear.level_at M a fuel /\
    (r = Normal (accepted VUnit) \/ exists err, r = Thrown err) /\ post M.

Lemma released_exit : forall i origin first own close k K a fuel post,
  division_released i origin first own close k K a fuel post ->
  division_exit i origin first own close k K a fuel.
Proof.
  intros * (u & es & sigma & h & M & f & r & Done & Level & Case & _).
  exists u,es,sigma,h,M,f,r. exact (conj Done (conj Level Case)).
Qed.

Definition refunded a fuel original final :=
  match fuel with
  | 0 => final = original
  | S r => exists body, took_level a original (S r) body /\
       assign false body (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some final
  end.

(* The two copy failures, the map failure and the successful duplicate
   all release the same scope before returning to the selector. *)
Lemma leave_guard_at : forall i origin first own close k K a fuel M policy history
    sigma held c F L f old answer stamp,
  let entry := (sigma,ends c F (State L f) old) in
  let node := response_point (actual i) sigma own held c F old 0 in
  NativeKernelLinear.level_at M a fuel -> (Z.of_nat (S fuel) < 4294967296)%Z ->
  following first history node -> through_call i origin (table_reply i policy) history entry ->
  client_at i node entry -> resumes i origin stamp close -> anchored stamp K ->
  (answer = Normal (accepted VUnit) \/ exists err, answer = Thrown err) ->
  (forall N, assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel fuel) = Some N ->
    passage (actual i) [] (snd entry) (ends k K (State N f) answer)) ->
  exists plan' history' saved N,
    gate_end i origin first own close plan' history' sigma saved k K N f answer /\
    NativeKernelLinear.level_at N a (S fuel) /\
    assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel fuel) = Some N.
Proof.
  intros * Level Small Prior Run At Finish Slot Case Exit.
  destruct (level_raise _ _ _ Level) as (N & Raise).
  destruct (response_progress i origin history policy sigma own held c F L f old k K
    (State N f) answer [] Run At (Exit N Raise))
    as (es & events & saved & Cost & Paid & Walk & Full & Back).
  pose proof Raise as Refund.
  rewrite (fuel_restored _ Small) in Raise.
  exists policy,(history ++ es),saved,N.
  split; [|exact (conj (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Raise)) Refund)].
  split; [eapply extend_part; [exact Prior|exact (physical_client _ _ _ Walk)|now rewrite Cost]|].
  split; [exact Full|]. split; [exact Back|].
  apply (Finish _ _ _ Full). destruct answer; exact Slot.
Qed.

Lemma leave_guard_record : forall i origin first own close k K a fuel M policy history
    sigma held c F L f old answer stamp,
  let entry := (sigma,ends c F (State L f) old) in
  let node := response_point (actual i) sigma own held c F old 0 in
  NativeKernelLinear.level_at M a fuel -> (Z.of_nat (S fuel) < 4294967296)%Z ->
  following first history node -> through_call i origin (table_reply i policy) history entry ->
  client_at i node entry -> resumes i origin stamp close -> anchored stamp K ->
  (answer = Normal (accepted VUnit) \/ exists err, answer = Thrown err) ->
  (forall N, assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel fuel) = Some N ->
    passage (actual i) [] (snd entry) (ends k K (State N f) answer)) ->
  division_released i origin first own close k K a (S fuel)
    (fun N => assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel fuel) = Some N).
Proof.
  intros * Level Small Prior Run At Finish Slot Case Exit.
  destruct (leave_guard_at i origin first own close k K a fuel M policy history sigma held c F L f old
    answer stamp Level Small Prior Run At Finish Slot Case Exit) as (u & es & saved & N & Ready & Live).
  exists u,es,sigma,saved,N,f,answer. exact (conj Ready (conj (proj1 Live) (conj Case (proj2 Live)))).
Qed.

Corollary leave_guard : forall i origin first own close k K a fuel M policy history
    sigma held c F L f old answer stamp,
  let entry := (sigma,ends c F (State L f) old) in
  let node := response_point (actual i) sigma own held c F old 0 in
  NativeKernelLinear.level_at M a fuel -> (Z.of_nat (S fuel) < 4294967296)%Z ->
  following first history node -> through_call i origin (table_reply i policy) history entry ->
  client_at i node entry -> resumes i origin stamp close -> anchored stamp K ->
  (answer = Normal (accepted VUnit) \/ exists err, answer = Thrown err) ->
  (forall N, assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel fuel) = Some N ->
    passage (actual i) [] (snd entry) (ends k K (State N f) answer)) ->
  division_exit i origin first own close k K a (S fuel).
Proof.
  intros * Level Small Prior Run At Finish Slot Case Exit.
  eapply released_exit. exact (leave_guard_record i origin first own close k K a fuel M policy history
    sigma held c F L f old answer stamp Level Small Prior Run At Finish Slot Case Exit).
Qed.

(* The lookup selected by the actual comparison script proves both
   absence and rank. This is the write that inserts the quotient. *)
Definition division_model ds limits G St a w s x y r N :=
  let u := quotient w s x y in
  Linear.mem_div (Linear.sdivs St) w s u = false /\
  NativeKernelLinear.builder_at N a ds limits G r (Linear.with_div St w s u).

Lemma division_at_rank : forall M N a ds limits G r St t w s x y ks ms ix,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows t)) ->
  Keys.key_fits (quotient_key w s x y) ->
  descent ks (eq (Some (Keys.enc_key (quotient_key w s x y)))) t ms ix None ->
  Forall typed_mark ms ->
  assign true M (divisions_field a) (map_value T_divisions
    (insert_at ix (division_row (quotient_key w s x y)) (rows t))) = Some N ->
  division_model ds limits G St a w s x y r N.
Proof.
  intros * Builder Read Good Empty Marks Put.
  destruct (Keys.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & At & Parts & Keep).
  assert (Rows : rows t = map division_row dt).
  { unfold fetch in Read. change (root (divisions_field a)) with a in Read. rewrite At in Read.
    change (Some (map_value T_divisions (map division_row dt)) =
            Some (map_value T_divisions (rows t))) in Read.
    injection Read as Eq. exact (eq_sym Eq). }
  pose proof Parts as (_ & _ & _ & Order & _ & _ & Tables & _).
  assert (KeysOf : map fst (rows t) = map Keys.enc_key dt)
    by (rewrite Rows; apply Keys.division_rows_keys).
  pose proof (Keys.division_keys_fit _ _ _ _ Tables) as Fit.
  pose proof (Keys.division_rows_sorted _ (proj1 Order)) as Sorted.
  pose proof (typed_rank ks (quotient_key w s x y) t ms ix dt Empty Marks KeysOf Good Fit Sorted) as Rank.
  assert (Missing : Linear.mem_div (Linear.sdivs St) w s (quotient w s x y) = false).
  { pose proof (sorted_keys dt Fit Sorted) as Ascending. rewrite <- KeysOf in Ascending.
    pose proof (typed_position _ _ _ _ _ _ Empty Marks Ascending) as Absent.
    destruct (Linear.mem_div (Linear.sdivs St) w s (quotient w s x y)) eqn:Found; [|reflexivity].
    exfalso. apply Absent. rewrite KeysOf. apply in_map.
    exact (proj2 (proj2 Order _ _ _) Found). }
  split; [exact Missing|].
  pose proof (Keys.parts_div _ _ _ _ _ _ _ w s (quotient w s x y) Parts Missing (proj1 Good) (proj2 Good))
    as Added.
  pose proof (Keep (S g) _ _ _ _ _ _ _ Added) as After.
  unfold quotient_key in Rank. rewrite Rank in After.
  unfold assign in Put. change (root (divisions_field a)) with a in Put. rewrite At,Rows in Put.
  unfold enc_builder in After. rewrite NativeCxxMaps.map_insert_at in After.
  injection Put as <-. exact After.
Qed.

Lemma fresh_search : forall E A B op j cq t key M c p g res ns h r d t' N g' b f ix,
  registration_search E A B op j cq t key M c p g res ns h r ->
  division_change E t (division_row key) p M g res d ns t' N g' b f
    (Normal (put_answer (stamped g' p) ix true)) ->
  exists ks ms, descent ks (eq (Some (Keys.enc_key key))) t ms ix None /\ Forall typed_mark ms.
Proof.
  intros E A B op j cq t key M c p g [[pos [|]]|err] ns h r d t' N g' b f ix
    (labels & Search & Walk) Change.
  - destruct Change as (_ & _ & _ & Bad & _). discriminate.
  - destruct Change as (_ & _ & End).
    destruct (serve E d 0 [Row (i_key T_divisions) (i_value T_divisions)]).
    { destruct End as (_ & Bad & _). discriminate. }
    destruct End as (_ & Same & _). injection Same as _ ->.
    exists (Auto (at_cell (next A))),labels. split; [exact Search|].
    pose proof (walk_marks _ _ _ _ _ _ _ _ _ _ _ Walk) as Marks.
    apply Forall_app in Marks. exact (proj1 Marks).
  - destruct Change as (_ & _ & _ & Bad & _). discriminate.
Qed.

(* Only the Builder cell and older cells enter builder_at. Every
   automatic added here is younger, even after a nested call. *)
Lemma builder_above : forall N a ds limits G r St n c,
  NativeKernelLinear.builder_at N a ds limits G r St -> a < n ->
  NativeKernelLinear.builder_at ((n,c) :: N) a ds limits G r St.
Proof. exact NativeUnrTableBuildPrefix.builder_above. Qed.

Lemma builder_scope : forall M a ds limits G r St n N,
  NativeKernelLinear.builder_at M a ds limits G r St -> a < S n ->
  took_level a M r N ->
  NativeKernelLinear.builder_at (memory (frame_at a N n (has_level r))) a ds limits G (Nat.pred r) St.
Proof. exact NativeUnrTableBuildPrefix.builder_scope. Qed.

Definition insertion_model M a w s x y r N :=
  forall ds limits G St, NativeKernelLinear.builder_at M a ds limits G (S r) St ->
    Keys.key_fits (quotient_key w s x y) -> division_model ds limits G St a w s x y r N.

(* The automatic holding the singleton already owns its storage. The
   binding step is silent. Its scope then reaches either a diagnostic
   or the real call to render, still carrying both live maps. *)
Definition opening i origin first own (close : closing) plan history sigma k K M n p
    a pending D m slot_id root_id vt cq gq tree dt g A B method j w s x y r :=
  exists rest es entry N fs held cmd,
    let start := S (S n) in let q := S n in
    let P := singleton_heap M n w s x y in
    let body := body_at_cell a p q rest in let F := singleton_stack n k K in
    let stack := short_stack start F in let u := frame_at a N start (has_level r) in
    let prefix := (history ++ es) ++ fs in
    let target := (sigma,Running cmd stack u) in
    kernel_function 443 = Some (variable_method rest) /\
    requests es = [] /\ requests fs = [] /\
    following first (history ++ es) (at_host i sigma own entry body F) /\
    carrying i origin plan (history ++ es) sigma own entry body F P start
      a pending D m slot_id root_id vt cq gq tree dt g A B method j /\
    own q = false /\ took_level a P r N /\
    following first ((history ++ es) ++ fs) (at_host i sigma own held cmd stack) /\
    carrying i origin plan prefix sigma own held cmd stack (memory u) (next u)
      a pending D m slot_id root_id vt cq gq tree dt g A B method j /\
    close plan prefix target /\
    (forall ds limits G St, NativeKernelLinear.builder_at M a ds limits G r St ->
      NativeKernelLinear.builder_at P a ds limits G r St /\
      NativeKernelLinear.builder_at (memory u) a ds limits G (Nat.pred r) St) /\
    match r with
    | 0 => exists fail, cmd = report_limit fail /\ at_limit i origin first own close
    | S _ => exists ret fields,
        cmd = render_call (NativeCxxValue.member p F_type) q ret /\
        key_code a p q start rest = cmd /\
        fetch (memory u) (at_cell a) = Some (VObj C_Builder fields) /\
        fetch (memory u) (NativeCxxValue.member p F_type) = Some (type_value w s) /\
        lookup q (memory u) = Some (Cell 0 (singleton w s x y)) /\
        fetch (memory u) (fuel_place a) = Some (enc_fuel (Nat.pred r))
    end.

Lemma open_temporary : forall i origin first own close plan history sigma h k K M n p
    a pending D m slot_id root_id vt cq gq tree dt g A B method j w s x y r fields mark,
  let c := Invoke 443 (prepared_args a p w s x y) k in
  following first history (at_host i sigma own h c K) ->
  carrying i origin plan history sigma own h c K M (S n)
    a pending D m slot_id root_id vt cq gq tree dt g A B method j ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a ->
  copying (quotient_value w s x y) = CopyOk ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  resumes i origin mark close -> anchored mark (singleton_stack n k K) ->
  opening i origin first own close plan history sigma k K M n p
    a pending D m slot_id root_id vt cq gq tree dt g A B method j w s x y r.
Proof.
  intros * Route Before Builder Ty Away Copy Read Bound Finish Slot.
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Before))) as Low.
  assert (Here : root p < S n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Ty Low).
  assert (Earlier : a < S n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Builder Low).
  destruct variable_method_site as [rest Site].
  destruct (singleton_client i origin plan history sigma own h p w s x y k K M n
    a pending D m slot_id root_id vt cq gq tree dt g A B method j rest true Before Ty Copy Site)
    as (es & saved & entry & Free & Same & Walk & Ready & Clean & Seen).
  pose proof (extend_part _ _ _ _ _ _ Route (physical_client _ _ _ Walk) Same) as Prepared.
  set (P := singleton_heap M n w s x y).
  assert (F : fetch P (fuel_place a) = Some (enc_fuel r)).
  { unfold P, singleton_heap. rewrite NativeCxxLogic.fetch_there; [exact Read|change (a <> S n); lia]. }
  destruct (variable_client i origin plan (history ++ es) sigma own entry p (S n) rest
    (singleton_stack n k K) P (S (S n)) a pending D m slot_id root_id vt cq gq tree dt g A B method j
    r Ready F Bound) as (N & fs & held & cmd & Put & Quiet & Body & Active & Case).
  pose proof (extend_client _ _ _ _ _ Prepared Body) as Open.
  assert (Mark : anchored mark (short_stack (S (S n)) (singleton_stack n k K)))
    by exact (or_intror Slot).
  exists rest,es,entry,N,fs,held,cmd.
  split; [exact Site|]. split; [exact Free|]. split; [exact Quiet|].
  split; [exact Prepared|]. split; [exact Ready|]. split; [exact Clean|].
  split; [exact Put|]. split; [exact Open|]. split; [exact Active|].
  split; [exact (Finish _ _ _ (proj1 Active) Mark)|].
  split.
  { intros ds limits G St Model.
    assert (Fresh : NativeKernelLinear.builder_at P a ds limits G r St)
      by (apply builder_above; [exact Model|exact Earlier]).
    split; [exact Fresh|]. eapply builder_scope; [exact Fresh|lia|exact Put]. }
  destruct r as [|r].
  { destruct Case as [fail ->]. exists fail. split; [reflexivity|].
    eapply limit_path; [exact Open|exact (proj1 Active)|exact (proj1 (proj2 Active))|
      exact Finish|exact Mark]. }
  subst cmd. destruct (begin_key a p (S n) (S (S n)) rest) as [ret Call].
  assert (Old : fetch P (at_cell a) = Some (VObj C_Builder fields)).
  { unfold P, singleton_heap. rewrite NativeCxxLogic.fetch_there; [exact Builder|change (a <> S n); lia]. }
  pose proof (level_read _ _ _ _ F Put) as Left.
  change (assign false P (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some N) in Put.
  destruct (builder_write P N a fields (NativeKernelLinearRanges.fuel_place a) _ _
    F_fuel_ [PField F_remaining_] Old eq_refl eq_refl Put) as (fields' & New).
  exists ret,fields'. split; [exact Call|]. split; [reflexivity|].
  unfold frame_at. cbn [born memory next].
  split.
  { rewrite NativeCxxLogic.fetch_there; [exact New|change (a <> S (S (S n))); lia]. }
  split.
  { rewrite NativeCxxLogic.fetch_there.
    - unfold fetch. change (root (NativeCxxValue.member p F_type)) with (root p).
      rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Away). exact Seen.
    - change (root p <> S (S (S n))). lia. }
  split.
  { rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
    rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put)
      by (change (S n <> a); lia).
    unfold P, singleton_heap. cbn [lookup]. now rewrite Nat.eqb_refl. }
  rewrite NativeCxxLogic.fetch_there; [exact Left|change (a <> S (S (S n))); lia].
Qed.

Lemma open_prepared : forall i origin first own close plan history sigma h k K M n p
    a pending D m slot_id root_id vt cq gq tree dt g A B method j w s x y r fields mark,
  let c := Invoke 443 (prepared_args a p w s x y) k in
  following first history (at_host i sigma own h c K) ->
  carrying i origin plan history sigma own h c K M (S n)
    a pending D m slot_id root_id vt cq gq tree dt g A B method j ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a ->
  copying (quotient_value w s x y) = CopyOk ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  resumes i origin mark close -> anchored mark K ->
  opening i origin first own close plan history sigma k K M n p
    a pending D m slot_id root_id vt cq gq tree dt g A B method j w s x y r.
Proof.
  intros * Route Before Builder Ty Away Copy Read Bound Finish Slot.
  exact (open_temporary i origin first own close plan history sigma h k K M n p
    a pending D m slot_id root_id vt cq gq tree dt g A B method j w s x y r fields mark
    Route Before Builder Ty Away Copy Read Bound Finish (or_intror Slot)).
Qed.

Lemma leave_copy_at : forall i origin first own close k K a r M plan history
    sigma held n f err stamp w s x y,
  let c := S (S n) in let L := quotient_in (frame_heap a M n) c w s x y in
  let F := Automatic (quotient_cell c) :: division_stack n k K in
  let result := @Thrown rv err in
  let dst := (sigma,ends Return F (State L f) result) in
  let node := response_point (actual i) sigma own held Return F result 0 in
  a < n -> NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  following first history node -> through_call i origin (table_reply i plan) history dst ->
  client_at i node dst -> resumes i origin stamp close -> anchored stamp K ->
  exists plan' history' saved N,
    gate_end i origin first own close plan' history' sigma saved k K N f result /\
    NativeKernelLinear.level_at N a (S r) /\
    assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N.
Proof.
  intros * Low Read Small Prior Run At Finish Slot.
  eapply leave_guard_at with (old := result) (c := Return) (F := F) (L := L) (f := f) (answer := Thrown err);
    [exact Read|exact Small|exact Prior|exact Run|exact At|exact Finish|exact Slot|
     now right; exists err|].
  intros N Raise. unfold dst, result, L, F. cbn [ends snd].
  apply pass_drop. exact (release_raised _ _ _ _ _ _ _ _ _ _ Low Read Raise).
Qed.

Lemma leave_copy_record : forall i origin first own close k K a r M plan history
    sigma held n f err stamp w s x y,
  let c := S (S n) in let L := quotient_in (frame_heap a M n) c w s x y in
  let F := Automatic (quotient_cell c) :: division_stack n k K in
  let result := @Thrown rv err in
  let dst := (sigma,ends Return F (State L f) result) in
  let node := response_point (actual i) sigma own held Return F result 0 in
  a < n -> NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  following first history node -> through_call i origin (table_reply i plan) history dst ->
  client_at i node dst -> resumes i origin stamp close -> anchored stamp K ->
  division_released i origin first own close k K a (S r)
    (fun N => assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N).
Proof.
  intros * Low Read Small Prior Run At Finish Slot.
  destruct (leave_copy_at i origin first own close k K a r M plan history sigma held n f err stamp w s x y
    Low Read Small Prior Run At Finish Slot) as (u & es & saved & N & Ready & Level & Back).
  exists u,es,sigma,saved,N,f,result. split; [exact Ready|]. split; [exact Level|].
  split; [now right;exists err|exact Back].
Qed.

Corollary leave_copy : forall i origin first own close k K a r M plan history
    sigma held n f err stamp w s x y,
  let c := S (S n) in let L := quotient_in (frame_heap a M n) c w s x y in
  let F := Automatic (quotient_cell c) :: division_stack n k K in
  let result := @Thrown rv err in
  let dst := (sigma,ends Return F (State L f) result) in
  let node := response_point (actual i) sigma own held Return F result 0 in
  a < n -> NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  following first history node -> through_call i origin (table_reply i plan) history dst ->
  client_at i node dst -> resumes i origin stamp close -> anchored stamp K ->
  division_exit i origin first own close k K a (S r).
Proof.
  intros * Low Read Small Prior Run At Finish Slot.
  eapply released_exit. exact (leave_copy_record i origin first own close k K a r M plan history
    sigma held n f err stamp w s x y Low Read Small Prior Run At Finish Slot).
Qed.

Definition quotient_callback a p n ret :=
  exists tail,
    kernel_function 449 = Some (division_method
      (guard_stmt (SBlock (SReturnList [])) SSkip (SSeq variable_declaration tail))) /\
    ret = quotient_continuation a p (at_cell (S n)) (RClass 9%positive)
      (at_cell (quotient_cell (S (S n)))) tail (exit_scope n).

Definition first_recursive i origin first own (close : closing) k K a p n fuel
    w s x y cq gq tree pending D m slot_id root_id vt (post : nat -> NativeCxxLogic.heap -> Prop) :=
  let q := at_cell (quotient_cell (S (S n))) in
  let F := Automatic (root q) :: division_stack n k K in
  exists r M, fuel = S r /\ post r M /\
  exists plan history sigma h f t dt g A B method j ix ret fields,
    let call := Invoke 443 (prepared_args a p w s x y) ret in
    let dst := (sigma,Running call F (State M (S (S (S f))))) in
    rows t = insert_at ix (division_row (quotient_key w s x y)) (rows tree) /\
    serve (actual i) (S f) 0 (quotient_copy w s x y) = None /\
    serve (actual i) (S (S f)) 0 (vector_payment w s x y) = None /\
    following first history (at_host i sigma own h call F) /\
    carrying i origin plan history sigma own h call F M (S (S (S f)))
      a pending D m slot_id root_id vt cq gq t dt g A B method j /\
    close plan history dst /\
    fetch M (at_cell a) = Some (VObj C_Builder fields) /\
    fetch M q = Some (quotient_value w s x y) /\
    fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) /\
    fetch M (fuel_place a) = Some (enc_fuel r) /\
    copying (quotient_value w s x y) = CopyOk /\ root p <> a /\ a < S (S f) /\
    (exists mark, resumes i origin mark close /\ anchored mark F) /\
    quotient_callback a p n ret /\
    opening i origin first own close plan history sigma ret F M (S (S f)) p
      a pending D m slot_id root_id vt cq gq t dt g A B method j w s x y r.

Definition guard_progress i origin first own (close : closing) k K a p n fuel
    w s x y cq gq tree pending D m slot_id root_id vt (post : nat -> NativeCxxLogic.heap -> Prop) :=
  (fuel = 0 /\ at_limit i origin first own close) \/
  division_exit i origin first own close k K a fuel \/
  first_recursive i origin first own close k K a p n fuel
    w s x y cq gq tree pending D m slot_id root_id vt post.

Lemma guard_model : forall i origin first own close k K a p n fuel
    w s x y cq gq tree pending D m slot_id root_id vt M ds limits G St,
  NativeKernelLinear.builder_at M a ds limits G fuel St -> Keys.key_fits (quotient_key w s x y) ->
  guard_progress i origin first own close k K a p n fuel
    w s x y cq gq tree pending D m slot_id root_id vt (insertion_model M a w s x y) ->
  guard_progress i origin first own close k K a p n fuel
    w s x y cq gq tree pending D m slot_id root_id vt (division_model ds limits G St a w s x y).
Proof.
  intros * Model Good [Limit|[Done|(r & H & -> & Knows & Ready)]].
  - now left.
  - now right; left.
  - right. right. exists r,H. exact (conj eq_refl (conj (Knows _ _ _ _ Model Good) Ready)).
Qed.

Lemma guard_matched : forall i origin close pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending D m slot_id root_id vt fields mark,
  variable_link a M D m slot_id root_id vt -> a < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  root p <> a -> root p < n ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  division_use i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending ->
  resumes i origin mark close -> anchored mark K ->
  let start := (at_host i sigma own h (division_entry a p k) K,pre) in
  (r = 0 /\ at_limit i origin start own close) \/
  (division_released i origin start own close k K a r (refunded a r M) \/
   (exists L, insertion_model M a w s x y (Nat.pred r) L /\
     exists u es rho saved Z clock err,
       gate_end i origin start own close u es rho saved k K Z clock (Thrown err) /\
       NativeKernelLinear.level_at Z a r)) \/
  first_recursive i origin start own close k K a p n r
    w s x y cq gq tree pending D m slot_id root_id vt
    (fun u L => insertion_model M a w s x y u L /\ fetch L p = fetch M p /\
      exists H, L = quotient_in (frame_heap a H n) (S (S n)) w s x y).
Proof.
  intros * (Table & Low & Vars) Bound Builder TypeRead Away Prior Fuel Small
    (N & cmd & es & saved & Put & _ & Walk & Steps & At & AtScope & _ & Tail) Finish Slot start.
  pose proof (extend_client _ _ _ _ _ (follow_here _ pre) Walk) as Head.
  destruct r as [|r].
  { destruct Tail as [fail ->]. left. split; [reflexivity|].
    eapply limit_path; [exact Head|exact Steps|exact At|exact Finish|exact (or_intror Slot)]. }
  right.
  pose proof (projected_view i sigma (fun _ => cmd) (division_stack n k K)
    own saved _ _ (Normal (RVal VUnit)) At) as View.
  assert (Clean : NativeUnrBufferHost.tidy (actual i) own saved)
    by (destruct At as ([_ Seen] & _); inversion Seen; assumption).
  pose proof (map_fetch _ _ _ _ _ (linked_view _ _ _ _ _ _ _ _ _ AtScope Clean View)) as Map.
  destruct Tail as (yes & no & rest & Decl & -> & Use).
  destruct (recursive_site _ _ _ Decl) as (-> & -> & tail & ->).
  change (assign false M (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some N) in Put.
  pose proof (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)) as Level.
  assert (KeptExit : division_released i origin start own close k K a (S r)
      (fun L => assign false N (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some L) ->
      division_released i origin start own close k K a (S r) (refunded a (S r) M)).
  { intros (u & history & rho & held & L & f & z & Ready & AtLevel & Case & Back).
    exists u,history,rho,held,L,f,z. split; [exact Ready|]. split; [exact AtLevel|].
    split; [exact Case|]. exists N. exact (conj Put Back). }
  set (after := frame_at a N n (has_level (S r))).
  change (frame_at a N n (has_level (S r))) with after in Use.
  unfold division_after in Use. cbv zeta in Use.
  destruct (serve (actual i) (S (next after)) 0 (vector_copy x y)) as [err|].
  { destruct Use as (events & entry & _ & Path & Run & Seen & _). left.
    left. apply KeptExit. eapply leave_guard_record with (old := Thrown err) (c := Return) (F := division_stack n k K)
      (L := memory after) (f := S (S (next after))) (answer := Thrown err);
      [exact Level|exact Small|exact (extend_client _ _ _ _ _ Head Path)|exact Run|
       exact Seen|exact Finish|exact Slot|now right; exists err|].
    intros H Raise. exact (release_raised _ _ _ _ _ _ _ _ _ _ Bound Level Raise). }
  destruct (serve (actual i) (key_clock (next after)) 0 (quotient_copy w s x y)).
  { destruct Use as (events & entry & _ & Path & Run & Seen & _). left.
    left. apply KeptExit. eapply leave_copy_record with (w := w) (s := s) (x := x) (y := y);
      [exact Bound|exact Level|exact Small|exact (extend_client _ _ _ _ _ Head Path)|
       exact Run|exact Seen|exact Finish|exact Slot]. }
  destruct Use as (before & entry & ns & res & d & result & reply & t' & dt' & L & g' &
    f & r' & u & tau & fs & trace & returned & Prefix & _ & Segment & Wait & Run & _ & _ & Paid & _ &
    Change & Client & Link & Count & _ & Consult).
  pose proof (physical_join _ _ _ _ _ (physical_member _ _ _ _ _ Segment)
    (physical_client _ _ _ Wait)) as Ended.
  rewrite <- app_assoc in Ended.
  pose proof (extend_part _ _ _ _ _ _ (extend_client _ _ _ _ _ Head Prefix) Ended Paid) as After.
  rewrite <- app_assoc in After.
  destruct r' as [v|err].
  2: { pose proof (refused_map _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as ->. left.
       left. apply KeptExit. eapply leave_copy_record with (w := w) (s := s) (x := x) (y := y);
         [exact Bound|exact Level|exact Small|exact After|exact Run|exact Client|exact Finish|exact Slot]. }
  set (q := at_cell (quotient_cell (S (S n)))).
  set (args := quotient_in (memory after) (next after) w s x y).
  destruct (successful_row _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change) as (ix & [|] & -> & Update).
  2: { destruct Update as [-> ->]. left.
       left. apply KeptExit. eapply leave_guard_record with (answer := Normal (accepted VUnit));
         [exact Level|exact Small|exact After|exact Run|exact Client|exact Finish|exact Slot|now left|].
       intros H Raise.
       exact (passed_guard _ a N n H r f p tail k K (quotient_value w s x y) Bound Level Raise). }
  destruct Update as [Rows Write].
  assert (Kept : variable_link a L D m slot_id root_id vt).
  { split; [exact Table|]. split; [exact Low|].
    rewrite (variable_sibling a (divisions_field a) _ _ _ _ eq_refl eq_refl Write).
    unfold quotient_in, after, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there.
    - now rewrite (variable_sibling a (NativeKernelLinearRanges.fuel_place a) _ _ _ _ eq_refl eq_refl Put).
    - change (a <> S n). lia.
    - change (root (vars a)) with a. unfold quotient_cell, arg_cell. lia. }
  destruct (builder_write M N a fields (NativeKernelLinearRanges.fuel_place a) _ _
    F_fuel_ [PField F_remaining_] Builder eq_refl eq_refl Put) as (fs0 & Obj).
  assert (Current : fetch args (at_cell a) = Some (VObj C_Builder fs0)).
  { unfold args, quotient_in, after, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there; [exact Obj| |].
    all: change (root (at_cell a)) with a; unfold quotient_cell, arg_cell; lia. }
  assert (Read : fetch args (NativeCxxValue.member p F_type) = Some (type_value w s)).
  { unfold args, quotient_in, after, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there.
    - unfold fetch. change (root (NativeCxxValue.member p F_type)) with (root p).
      now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Away).
    - change (root p <> S n). lia.
    - change (root (NativeCxxValue.member p F_type)) with (root p).
      unfold quotient_cell, arg_cell. lia. }
  assert (Get : fetch args q = Some (quotient_value w s x y)).
  { unfold args, quotient_in. apply NativeCxxLogic.fetch_here. }
  destruct (builder_write args L a fs0 (divisions_field a) _ _ F_divisions_ []
    Current eq_refl eq_refl Write) as (fields' & New).
  assert (Loaded : fetch L q = Some (quotient_value w s x y)).
  { unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ (root q) Write).
    - exact Get.
    - change (quotient_cell (S (S n)) <> a). unfold quotient_cell, arg_cell. lia. }
  assert (Type' : fetch L (NativeCxxValue.member p F_type) = Some (type_value w s)).
  { unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _
      (root (NativeCxxValue.member p F_type)) Write Away). exact Read. }
  set (stack := Automatic (root q) :: division_stack n k K).
  set (c := recursive_code a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n)).
  pose proof (inserted_copy _ _ _ _ _ _ _ _ _ _ _ _ Link Rows) as Fit.
  set (ret := quotient_continuation a p (at_cell (S n)) (RClass 9%positive) q tail (exit_scope n)).
  pose proof (recurse_exact (actual i) a p (at_cell (S n)) (RClass 9%positive)
    q tail (exit_scope n) L f stack w s x y fields' Loaded New Fit) as Text.
  set (call := Invoke 443 (prepared_args a p w s x y) ret).
  destruct (recursive_client i origin _ u tau own (at_clock returned f) c stack L f
    (fun _ => call) w s x y Run Client Text) as (ev & paid & final & Price & Cost1 & Route & Through & End).
  pose proof (extend_part _ _ _ _ _ _ After (physical_client _ _ _ Route)
    (eq_trans Cost1 (eq_sym Price))) as Full.
  assert (Inserted : insertion_model M a w s x y r L).
  { intros ds limits G St Model Good.
    destruct (fresh_search _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Consult Change)
      as (ks & ms & Search & Marks).
    assert (Inside : NativeKernelLinear.builder_at (memory after) a ds limits G r St).
    { exact (builder_scope M a ds limits G (S r) St n N Model ltac:(lia) Put). }
    assert (CurrentModel : NativeKernelLinear.builder_at args a ds limits G r St).
    { apply builder_above; [exact Inside|]. change (a < quotient_cell (S (S n))).
      unfold quotient_cell, arg_cell. lia. }
    eapply division_at_rank; [exact CurrentModel| |exact Good|exact Search|exact Marks|].
    - unfold args, quotient_in. rewrite NativeCxxLogic.fetch_there; [exact Map|].
      change (a <> quotient_cell (S (S n))). unfold quotient_cell, arg_cell. lia.
    - rewrite <- Rows. exact Write. }
  unfold recursive_exit, recursive_clock in Through, End, Full.
  destruct (serve (actual i) (S f) 0 (quotient_copy w s x y)) as [err|] eqn:Cost.
  2: destruct (serve (actual i) (S (S f)) 0 (vector_payment w s x y)) as [err|] eqn:Vector.
  1,2: assert (Other : a <> root q) by (unfold q,at_cell,quotient_cell,arg_cell; cbn [root]; lia).
  1,2: destruct (inserted_frame a N n r (root q) (quotient_value w s x y) _ _ Bound Other Level Write)
      as (H & -> & NewLevel); left; right; eexists; split; [exact Inserted|].
  1,2: destruct (leave_copy_at i origin start own close k K a r H u _ tau _ n _ err mark w s x y
      Bound NewLevel Small Full Through End Finish Slot) as (plan' & es' & saved' & Z & Ready & AtZ & _);
    exists plan',es',tau,saved',Z; eexists; exists err; exact (conj Ready AtZ).
  destruct (registration_link i tau own (at_clock returned f) L f c stack a final L (S (S (S f)))
    (fun _ => call) (Normal (RVal VUnit)) cq (autos result) (blocks result) (operation result)
    (asked result) gq t' dt' g' Client End (or_introl eq_refl) Link) as (gen & There).
  assert (Mark : anchored mark stack) by exact (or_intror (or_intror Slot)).
  assert (ReadFuel : fetch L (fuel_place a) = Some (enc_fuel r)).
  { rewrite (fuel_sibling a (divisions_field a) _ _ _ _ eq_refl eq_refl Write).
    unfold quotient_in, after, frame_at. cbn [born memory next].
    rewrite !NativeCxxLogic.fetch_there; [exact (level_read _ _ (S r) _ Fuel Put)| |].
    all: change (root (fuel_place a)) with a; unfold quotient_cell, arg_cell; lia. }
  assert (Ready : carrying i origin u (((pre ++ es) ++ before ++ fs) ++ ev) tau own final call
    stack L (S (S (S f))) a pending D m slot_id root_id vt cq gq t' dt' gen
      (autos result) (blocks result) (operation result) (asked result))
    by exact (conj Through (conj End (conj There (conj Count Kept)))).
  right. exists r,L. split; [reflexivity|]. split.
  { split.
    2: { split.
         2: { destruct (inserted_frame a N n r (root q) (quotient_value w s x y) _ _ Bound
                ltac:(unfold q,at_cell,quotient_cell,arg_cell; cbn [root]; lia) Level Write)
                as (H & Shape & _). exists H. exact Shape. }
         unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Write Away).
         change (fetch args p = fetch M p).
         unfold args,quotient_in,after,frame_at. cbn [born memory next].
         rewrite !NativeCxxLogic.fetch_there.
         - unfold fetch. now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Away).
         - lia.
         - unfold quotient_cell,arg_cell. lia. }
    exact Inserted. }
  exists u,(((pre ++ es) ++ before ++ fs) ++ ev).
  exists tau,final,f,t',dt',gen,(autos result),(blocks result),(operation result),(asked result),ix,ret,fields'.
  split; [exact Rows|]. split; [exact Cost|]. split; [exact Vector|].
  split; [exact Full|]. split; [exact Ready|].
  split; [exact (Finish _ _ _ Through Mark)|].
  split; [exact New|]. split; [exact Loaded|]. split; [exact Type'|].
  split; [exact ReadFuel|]. split; [exact Fit|].
  split; [exact Away|]. split.
  { pose proof (running_below _ _ _ _ _ _ _ _ Client) as Below.
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ New Below) as Earlier.
    change (a < f) in Earlier. lia. }
  split; [exists mark; exact (conj Finish Mark)|].
  split; [exists tail; exact (conj Decl eq_refl)|].
  eapply open_prepared; [exact Full|exact Ready|exact New|exact Type'|exact Away|exact Fit|
    exact ReadFuel|lia|exact Finish|exact Mark].
Qed.

Lemma guard_record : forall i origin close pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending D m slot_id root_id vt fields mark,
  variable_link a M D m slot_id root_id vt -> a < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  root p <> a -> root p < n ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  division_use i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending ->
  resumes i origin mark close -> anchored mark K ->
  let start := (at_host i sigma own h (division_entry a p k) K,pre) in
  (r = 0 /\ at_limit i origin start own close) \/
  division_released i origin start own close k K a r (fun H =>
    refunded a r M H \/ exists L, insertion_model M a w s x y (Nat.pred r) L) \/
  first_recursive i origin start own close k K a p n r
    w s x y cq gq tree pending D m slot_id root_id vt
    (fun u L => insertion_model M a w s x y u L /\ fetch L p = fetch M p /\
      exists H, L = quotient_in (frame_heap a H n) (S (S n)) w s x y).
Proof.
  intros * Vars Bound Builder Read Away Prior Fuel Small Use Finish Slot start.
  destruct (guard_matched i origin close pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending D m slot_id root_id vt fields mark
    Vars Bound Builder Read Away Prior Fuel Small Use Finish Slot)
    as [Bad|[[(u & es & rho & held & Z & clock & z & Ready & Live & Case & Refund)|
      (L & Insert & u & es & rho & held & Z & clock & err & Ready & Live)]|New]].
  - now left.
  - right; left. exists u,es,rho,held,Z,clock,z.
    exact (conj Ready (conj Live (conj Case (or_introl Refund)))).
  - right; left. exists u,es,rho,held,Z,clock,(Thrown err).
    split; [exact Ready|]. split; [exact Live|].
    split; [now right;exists err|right;now exists L].
  - now right; right.
Qed.

Corollary guard_kept : forall i origin close pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending D m slot_id root_id vt fields mark,
  variable_link a M D m slot_id root_id vt -> a < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  root p <> a -> root p < n ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  division_use i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending ->
  resumes i origin mark close -> anchored mark K ->
  guard_progress i origin (at_host i sigma own h (division_entry a p k) K,pre) own close k K a p n r
    w s x y cq gq tree pending D m slot_id root_id vt
    (fun u L => insertion_model M a w s x y u L /\ fetch L p = fetch M p /\
      exists H, L = quotient_in (frame_heap a H n) (S (S n)) w s x y).
Proof.
  intros * Vars Bound Builder Read Away Prior Fuel Small Use Finish Slot.
  destruct (guard_record i origin close pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending D m slot_id root_id vt fields mark
    Vars Bound Builder Read Away Prior Fuel Small Use Finish Slot) as [Bad|[Done|New]].
  - now left.
  - right. left. exact (released_exit _ _ _ _ _ _ _ _ _ _ Done).
  - now right; right.
Qed.

Lemma guard_walk : forall i origin close pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending D m slot_id root_id vt fields mark,
  variable_link a M D m slot_id root_id vt -> a < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  root p <> a -> root p < n ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  division_use i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending ->
  resumes i origin mark close -> anchored mark K ->
  guard_progress i origin (at_host i sigma own h (division_entry a p k) K,pre) own close k K a p n r
    w s x y cq gq tree pending D m slot_id root_id vt (insertion_model M a w s x y).
Proof.
  intros * Vars Bound Builder Read Away Prior Fuel Small Use Finish Slot.
  destruct (guard_kept i origin close pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending D m slot_id root_id vt fields mark
    Vars Bound Builder Read Away Prior Fuel Small Use Finish Slot)
    as [Bad|[Done|(u & L & -> & (Model & _) & New)]].
  - now left.
  - now right; left.
  - right. right. exists u,L. exact (conj eq_refl (conj Model New)).
Qed.
