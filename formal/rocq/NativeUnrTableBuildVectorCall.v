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
From CppL Require Import NativeUnrTableRangeSteps NativeUnrTableBuildVectorInsert
  NativeUnrTablePathRank NativeUnrTablePathPrepared NativeUnrTableVariableRender NativeUnrTableBuildPrefix.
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

Lemma vector_lookup : forall i sigma own h k K M n a p ds limits G r St w s op lhs rhs
    D m slot gen vt cq gq tree dt g A B method j X mx xc xg xt C mc rc rg ct
    plan history picks entry L f tail,
  let t := Syntax.Prim op w s [lhs;rhs] in
  let c := Invoke 443 (temp_args a p t) k in
  let site := (sigma,Running c K (State M (S n))) in let first := at_host i sigma own h c K in
  let ty := NativeCxxValue.member p F_type in let q := at_cell (S n) in
  let arg := temporary p (S n) in let start := S (S n) in
  let V := vector_heap M n t in
  let N := (f,Cell 0 (enc_typed w s t)) :: frame_heap a L start in
  let F := Automatic f :: short_stack start (singleton_stack n k K) in
  let after := found_after a arg start tail w s t f in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M ty = Some (type_value w s) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinearValues.key_fits (w,s,t) ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  Linear.mem_div (Linear.sdivs St) w s (quotient w s lhs rhs) = true ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  builder_links a M slot gen cq gq xc xg rc rg ->
  a < S n -> start < f -> took_level a V (S r) L ->
  kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) ->
  NativeKernelLinear.builder_at N a ds limits G r St ->
  fetch N ty = Some (type_value w s) -> root p <> f ->
  fetch N q = Some (factor_vector [t]) -> NativeUnrBufferHost.whole own q = false ->
  followed first history (at_host i picks own entry (find_call a f after) F) ->
  carrying i site plan history picks own entry (find_call a f after) F N (S f)
    a 0 D m slot gen vt cq gq tree dt g A B method j ->
  vector_result i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Well At Builder Ty Away OK Fit Ops Recorded Cache Ranges Links Low High Take
    Site Still TypeAt Previous Factors Proper Prior Before.
  pose proof (proj2 (proj2 (proj2 (proj2 Before)))) as (Table & _ & Vars).
  destruct (builder_budget _ _ _ _ _ _ _ _ Still Vars) as (keys & Rows & Fitted & _).
  assert (Listed : lookup_keys vt).
  { exists (map key_of keys). split; [rewrite Rows; apply NativeKernelLinearValues.var_rows_keys|exact Fitted]. }
  destruct (variable_find i site history plan picks own entry after F N (S f)
    a 0 D m slot gen vt cq gq tree dt g A B method j w s t f [] method j TReturn []
    Before (NativeCxxLogic.fetch_here _ _ _ [] _) Listed Fit)
    as (vg & ms & full & physical & res & policy & qs & last & es & rho &
        Map & Result & Walk & Blocks & Autos & Found & Match & Out & Earlier & Script & Charge &
        Paid & Path & (fs & clock & Run & Safe & Costs) & Back).
  pose proof (lookup_segment i T_variables (rows vt) D m method j slot gen vt (vars a) f vg N (S f)
    picks own entry after F full physical res fs rho clock eq_refl eq_refl (NativeUnrTableInsert.rows_cells vt)
    Map Table (proj1 (proj2 Before)) Blocks Match Run A) as Segment.
  set (d := next (client full)).
  pose proof (follow_part _ _ _ es _ _ Prior (physical_member _ _ _ _ _ Segment)
    (eq_trans (exit_requests fs physical 0) Costs)) as Looked.
  unfold found_at in Looked,Back.
  destruct (location vt res) as [z|e] eqn:Loc.
  2: { exact (vector_throw i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg
        (history ++ es) policy rho [f] e (State N d) (at_clock entry d)
        Ow Well At Builder Ty Away OK (proj2 Fit) Looked (proj1 Back) (proj1 (proj2 Back))). }
  pose proof (variable_position _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Still Vars Fit Found Loc
    (walk_marks _ _ _ _ _ _ _ _ _ _ _ Walk)) as Correct.
  pose proof (map_clock _ _ _ _ _ d Map) as MapAt.
  pose proof (dispatch_path i site policy (history ++ es) rho own (at_clock entry d) F N d
    a 0 D m slot gen vt cq gq tree dt g A B method j z vg arg start f tail w s t
    MapAt Back) as Route.
  unfold chosen_path in Route. destruct (Nat.eqb z (List.length (rows vt))) eqn:Test.
  - destruct Route as (steps & final & saved & (more & events & -> & Move & Price) & Live).
    exact (vector_insert i sigma own h k K M n a p ds limits G r St w s op lhs rhs
      D m slot gen vt cq gq tree dt g A B method j X mx xc xg xt C mc rc rg ct
      policy ((history ++ es) ++ more) final saved L f (S (S d)) tail
      Ow Well At Builder Ty Away OK Fit Ops Recorded Cache Ranges Links Low High ltac:(unfold d in *;lia)
      Take Site Still TypeAt Previous Factors Proper Correct (follow_part _ _ _ _ _ _ Looked Move Price) Live).
  - destruct Route as (steps & final & saved & resume & (more & events & -> & Move & Price) & Next & Live).
    destruct Correct as (ix & node & Known & Row & Here).
    assert (Apart : a <> d) by (unfold d in *;lia).
    set (hist := (history ++ es) ++ more).
    destruct (variable_arrow i site hist policy final own saved resume F N d z vg a 0
      D m slot gen vt cq gq tree dt g A B method j node MapAt Apart Here Live A method j)
      as (evs & ns & Arrow & _ & Cost & Free & (Through & Seen & _ & _ & Active) & Latest).
    pose proof (follow_part _ _ _ ns _ _ (follow_part _ _ _ _ _ _ Looked Move Price)
      (physical_member _ _ _ _ _ Arrow) (eq_trans Cost (eq_sym Free))) as Read.
    destruct Active as ((_ & Nodes & _) & _ & _).
    destruct (handed_reads T_variables D vt vg (State N d) (vars a) z node Nodes MapAt Here)
      as (key & value & Picked & Physical & Source).
    rewrite Row in Picked. injection Picked as <- <-.
    set (selected := row_at (stamped vg (vars a)) z).
    assert (AtRow : fetch (holding N d z vg a) (NativeCxxValue.member selected F_second) = Some (V_index ix)).
    { unfold holding. rewrite NativeCxxLogic.fetch_there by exact Apart.
      exact (NativeCxxLogic.fetch_member _ _ F_second _ (V_index ix) Source eq_refl). }
    refine (vector_release i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg
      (hist ++ ns) policy final (at_clock saved (S (S d))) L (S (S d)) (as_index ix)
      (resume (RLoc selected)) (Automatic d :: F) (holding N d z vg a)
      Ow Well At Builder Ty Away OK (proj2 Fit) Links Low Take Read Through Seen _).
    cbn [snd]. destruct (Next selected) as (load & Head & Tail). rewrite Head.
    eapply pass_inside_load; [exact AtRow|reflexivity|discriminate|]. rewrite Tail.
    unfold holding,N,F. apply pass_leave,pass_leave. apply resting.
Qed.

(* Both calls use the same charged division entry. For the first one
   the new division can still be absent from the variables table. *)
Theorem vector_invoked : forall i sigma own h k K M n a p ds limits G budget St w s op lhs rhs
    D m slot gen vt cq gq tree dt g A B method j X mx xc xg xt C mc rc rg ct,
  let t := Syntax.Prim op w s [lhs;rhs] in
  let c := Invoke 443 (temp_args a p t) k in
  let site := (sigma,Running c K (State M (S n))) in let first := at_host i sigma own h c K in
  let ty := NativeCxxValue.member p F_type in let q := at_cell (S n) in
  let arg := temporary p (S n) in let start := S (S n) in
  let V := vector_heap M n t in let plan := turn (actual i) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M ty = Some (type_value w s) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinearValues.key_fits (w,s,t) ->
  (op = Syntax.OQuot \/ op = Syntax.ORem) ->
  Linear.mem_div (Linear.sdivs St) w s (quotient w s lhs rhs) = true ->
  NativeUnrTableProjection.linked (Site (divisions_field a) cq A B method j) h gq tree dt g ->
  registered a tree M 0 -> variable_link a M D m slot gen vt ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  vector_result i sigma own h k K M n a p ds limits G budget St w s t slot gen cq gq xc xg rc rg.
Proof.
  intros * q arg start V plan Ow Well At Builder Ty Away OK Fit Ops Recorded Link Count Vars Cache Ranges.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (Value & _ & Bound).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Low : a < S n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Value Below).
  assert (Small : (Z.of_nat budget < 4294967296)%Z) by (change (budget <= 4096) in Bound; lia).
  pose proof (projected_view i sigma (fun _ => c) K own h M (S n) (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h) by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
  assert (Links : builder_links a M slot gen cq gq xc xg rc rg).
  { exists D,m,vt,B,tree,X,mx,xt,C,mc,ct.
    split; [exact Vars|]. split; [exact (proj1 Link)|]. split; [exact (proj1 (proj2 Link))|].
    split; [exact (map_fetch _ _ _ _ _ (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View))|].
    exact (conj Cache Ranges). }
  assert (Proper : NativeUnrBufferHost.whole own q = false).
  { unfold NativeUnrBufferHost.whole,q. cbn [root at_cell NativeCxxValue.path].
    destruct (own (S n)) eqn:Owned; [|reflexivity].
    pose proof (proj2 Tidy _ Owned) as Old.
    change (S n < next (view NativeUnrBufferSource.kernel_anatomy own h)) in Old.
    rewrite View in Old. cbn [next] in Old. lia. }
  destruct variable_method_site as [body Site]. destruct (find_stmt_site _ Site) as (tail & ->).
  set (rest := SSeq find_stmt tail). set (cmd := variable_body a arg rest).
  set (stack := singleton_stack n k K).
  assert (Begin : passage (actual i) [] (snd site) (Running cmd stack (State V start))).
  { eapply pass_invoke; [reflexivity|].
    exact (passage_stack _ _ _ _ k K (vector_entry (actual i) a p t w s M n rest Site Ty)). }
  assert (Initially : through_call i site (table_reply i plan) [] site).
  { apply keep_course; [constructor|intros [Lost|Lost];discriminate]. }
  destruct (client_progress i site [] plan sigma own h c K M (S n) (fun _ => cmd) stack
    (State V start) (Normal (RVal VUnit)) [] Initially At Begin)
    as (pre & events & saved & Cost & Free & Walk & Through & Ready).
  assert (Prior : followed first pre (at_host i sigma own saved cmd stack)).
  { exists events. split; [exact (physical_client _ _ _ Walk)|now rewrite Free]. }
  assert (Fuel : fetch V (NativeCxxValue.member (at_cell a) F_fuel_) = Some (enc_fuel budget)).
  { unfold V. rewrite NativeCxxLogic.fetch_there; [exact Value|change (a <> S n);lia]. }
  set (F := short_stack start stack).
  destruct budget as [|r].
  { set (fail := variable_fail a arg start rest).
    destruct (variable_exhaustion a V start arg rest stack ltac:(lia) Fuel i sigma own saved Ready)
      as (es & held & _ & Path & Steps & End).
    refine (vector_report i sigma own h k K M n a p ds limits G 0 St w s t slot gen cq gq xc xg rc rg
      (pre ++ es) plan sigma held V (S (S start)) [] (memory (frame_at a V start false)) exhausted fail
      (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false (NativeKernelSubtractDiagnostic.malformed exhausted)))
      Ow Well At Builder Ty Away OK (proj2 Fit) Links Low eq_refl (follow_client _ _ _ _ _ Prior Path) _ End _).
    - apply keep_course; [|intros [Bad|Bad];discriminate].
      eapply course_app; [exact (proj1 Through)|exact (Steps _)].
    - unfold fail,variable_fail. apply resting. }
  pose proof (fresh_client i site plan [] sigma own h K M (S n) c a 0 D m slot gen vt
    cq gq tree dt g A B method j pre sigma saved cmd stack (S n) (factor_vector [t])
    At Link Count Vars (le_n _) Through Ready) as Live.
  destruct (client_scope_at i site plan pre sigma own saved arg rest stack V start
    a 0 D m slot gen vt cq gq tree dt g A B method j (S r) Live Fuel Small)
    as (L & fs & entry & act & Take & _ & Scope & Current & ->).
  set (H := frame_heap a L start).
  pose proof (builder_scope _ _ _ _ _ _ _ start _
    (builder_above _ _ _ _ _ _ _ _ (Cell 0 (factor_vector [t])) Builder Low) ltac:(lia) Take) as Model.
  assert (Keep : forall loc v, root loc <> a -> fetch V loc = Some v -> fetch H loc = Some v).
  { intros * Other Read. unfold H. cbn [frame_at born memory next]. rewrite NativeCxxLogic.fetch_there.
    - unfold fetch. now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Take Other).
    - pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read (running_below _ _ _ _ _ _ _ _ Ready)). lia. }
  assert (TypeAt : fetch H ty = Some (type_value w s)).
  { apply Keep; [exact Away|]. unfold V. rewrite NativeCxxLogic.fetch_there; [exact Ty|].
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Below). unfold ty in *. lia. }
  assert (Factors : fetch H q = Some (factor_vector [t])).
  { apply Keep; [change (S n <> a);lia|exact (NativeCxxLogic.fetch_here _ _ _ [] _)]. }
  destruct (begin_variable a arg start rest) as [ret Call].
  rewrite Call in Scope,Current.
  set (d := S (S start)). set (history := pre ++ fs).
  pose proof (follow_client _ _ _ _ _ Prior Scope) as Prefix.
  destruct (render_branch i site plan history sigma own entry ret F H d ty q w s op lhs rhs
    a 0 D m slot gen vt cq gq tree dt g A B method j Current TypeAt Factors Proper
    (NativeKernelTrees.tree_copies _ (proj2 Fit)))
    as [(es & evs & held & err & _ & Paid & Client & Run & Seen)|
        (es & evs & held & _ & Paid & Client & Run & Seen & Linked & Charge & Active)].
  { pose proof (follow_part _ _ _ es _ _ Prefix (physical_client _ _ _ Client) Paid) as Reached.
    destruct (response_progress i site (history ++ es) plan sigma own held ret (Caller ret :: F)
      H (S d) (Thrown err) ret F (State H (S d)) (Thrown err) [] Run Seen
      ltac:(refine (crossing _ _ (Action Unwind) _ _ [] _ _ _); [exact I|intros;reflexivity|apply resting]))
      as (us & acts & last & Quiet & Silent & Leave & End & Here).
    refine (vector_throw i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg
      ((history ++ es) ++ us) plan sigma [] err (State H (S d)) last Ow Well At Builder Ty Away OK (proj2 Fit)
      _ End Here).
    eapply follow_part; [exact Reached|exact (physical_client _ _ _ Leave)|now rewrite Quiet]. }
  set (f := S (S (S (S d)))).
  pose proof (follow_part _ _ _ es _ _ Prefix (physical_client _ _ _ Client) Paid) as Rendered.
  destruct (resolve_key a arg start tail w s t f ret Call) as [search Resume].
  pose proof (found_with _ _ _ _ _ _ _ _ _ _ Call Resume) as ->.
  destruct (install_key _ _ _ _ _ _ _ _ _ F Resume TypeAt i sigma own held Seen)
    as (ns & final & _ & Steps & Source & Reach).
  set (key := enc_typed w s t).
  set (lookup := find_call a f (found_after a arg start tail w s t f)).
  assert (Kept : forall loc v, fetch H loc = Some v -> fetch ((f,Cell 0 key) :: H) loc = Some v).
  { intros * Get. rewrite NativeCxxLogic.fetch_there; [exact Get|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Get (running_below _ _ _ _ _ _ _ _ Seen))). }
  refine (vector_lookup i sigma own h k K M n a p ds limits G r St w s op lhs rhs
    D m slot gen vt cq gq tree dt g A B method j X mx xc xg xt C mc rc rg ct
    plan ((history ++ es) ++ ns) sigma final L f tail Ow Well At Builder Ty Away OK Fit Ops Recorded Cache Ranges
    Links Low ltac:(lia) Take Site (builder_above _ _ _ _ _ _ _ f (Cell 0 key) Model ltac:(lia))
    (Kept _ _ TypeAt) _ (Kept _ _ Factors) Proper (follow_client _ _ _ _ _ Rendered Steps) _).
  - exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ TypeAt (running_below _ _ _ _ _ _ _ _ Seen))).
  - refine (fresh_client i site plan (history ++ es) sigma own held F H f
      (ret (RVal (enc_of_term t))) a 0 D m slot gen vt cq gq tree dt g A B method j
      ns sigma final lookup (Automatic f :: F) f key Seen Linked Charge Active (le_n _) _ Reach).
    apply keep_course; [|intros [Lost|Lost];discriminate].
    eapply course_app; [exact (proj1 Run)|exact (Source _)].
Qed.
