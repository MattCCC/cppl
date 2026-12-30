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
From CppL Require Linear.
From CppL Require NativeUnrBufferReview.
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.

(* The failed comparison recorded by a physical variables_.find
   has the exception of a typed callback. *)
Lemma variable_refusal : forall E ks t M p q g c start ms out X e,
  picked_walk E ks t M p q g c start ms out ->
  refused ks X t ms e -> NativeCxxLogic.only_allocation e.
Proof.
  intros * Walk Bad.
  destruct (refused_walks _ _ _ _ _ Bad) as (xs & a & b & qs & z & bs & Last & _).
  assert (Member : In (Refused a b e) ms) by
    (rewrite Last; apply in_or_app; right; now left).
  clear Bad Last. induction Walk.
  - unfold noting in Member. apply in_map_iff in Member as (n & Eq & _). discriminate.
  - destruct Member as [Head|Inside]; [|now apply IHWalk].
    destruct r as [bit|ex]; [discriminate|]. injection Head as _ _ ->.
    match goal with H : typed_reply _ _ _ _ |- _ =>
      destruct H as (left_key & right_key & _ & _ & _ & _ & Alloc); exact Alloc end.
Qed.

Lemma key_refused : forall i origin first plan es sigma own h k K M n a ds limits G r St
    L f kv d ret e,
  let N := (f,Cell 0 kv) :: frame_heap a L n in let F := Automatic f :: division_stack n k K in
  let response := response_point (actual i) sigma own h ret F (Thrown e) 0 in
  let target := (sigma,ends ret F (State N d) (Thrown e)) in
  a < n -> n <= d -> NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) L -> NativeKernelLinear.level_at L a r ->
  followed first es response -> through_call i origin (table_reply i plan) es target ->
  client_at i response target -> NativeCxxLogic.only_allocation e ->
  charged (actual i) (Thrown e : ending rv) (requests es) ->
  variable_failure i origin first own M n k K.
Proof.
  intros * Low Later Builder Put Level Prior Run Seen Err Charge.
  pose proof (undo_level _ _ _ _ _ _ _ _ Builder Put) as Undo.
  assert (Release : passage (actual i) [] (snd target)
    (ends k K (State M d) (Thrown e))).
  { unfold target,N,F. cbn [snd ends]. apply pass_drop.
    exact (release_raised _ _ _ _ _ _ _ _ _ _ Low Level Undo). }
  destruct (response_progress i origin es plan sigma own h ret F N d (Thrown e) k K (State M d)
    (Thrown e) [] Run Seen Release)
    as (more & events & final & Cost & Paid & Walk & Done & Back).
  exists plan,(es ++ more),sigma,final,d,(Thrown e).
  split; [eapply follow_part; [exact Prior|exact (physical_client _ _ _ Walk)|now rewrite Cost]|].
  split; [exact Done|]. split; [exact Back|]. split; [exact Later|]. split; [|exact Err].
  unfold requests in Cost |- *. now rewrite flat_map_app,Cost,app_nil_r.
Qed.

(* The hit path runs the actual iterator arrow before reading the
   index. The destructor and all locals restore the incoming heap. *)
Lemma variable_hit : forall i origin first own M n k K a ds limits G r St
    D m slot gen vt cq gq t dt g A B method j
    plan history sigma h L f key d z vg resume node ix,
  let N := (f,Cell 0 key) :: frame_heap a L n in
  let F := Automatic f :: division_stack n k K in
  let H := holding N d z vg a in let c := S (S d) in
  let here := at_host i sigma own h (found_key d resume) (Automatic d :: F) in
  a < n -> n < f -> f < d ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) L -> NativeKernelLinear.level_at L a r ->
  map_at T_divisions (rows t) g (State M n) (divisions_field a) ->
  registered a t M 0 -> variable_link a M D m slot gen vt ->
  map_at T_variables (rows vt) vg (State N d) (vars a) ->
  nth_error (rows vt) z = Some (key,V_index ix) -> nth_error (cells vt) z = Some node ->
  hit_index Return n resume ->
  followed first history here ->
  carrying i origin plan history sigma own h (found_key d resume) (Automatic d :: F)
    H c a 0 D m slot gen vt cq gq t dt g A B method j ->
  exists es held,
    followed first es (at_host i sigma own held (k (as_index ix)) K) /\
    carrying i origin plan es sigma own held (k (as_index ix)) K M c
      a 0 D (S m) slot gen vt cq gq t dt g A B method j.
Proof.
  intros * Low Higher Earlier Builder Take Level Div Count (Table & Below & Vars) Map Row Here Next Prior Active.
  assert (Apart : a <> d) by lia.
  destruct (variable_arrow i origin history plan sigma own h resume F N d z vg a 0
    D m slot gen vt cq gq t dt g A B method j node Map Apart Here Active A method j)
    as (steps & qs & Arrow & Clear & Empty & Price & (Run & At & Link & _) & _).
  set (selected := row_at (stamped vg (vars a)) z).
  assert (Source : fetch H (NativeCxxValue.member selected F_second) = Some (V_index ix)).
  { unfold H,holding,selected. rewrite NativeCxxLogic.fetch_there by exact Apart.
    exact (NativeCxxLogic.fetch_member _ _ F_second _ (V_index ix)
      (map_row _ _ _ _ _ _ _ _ Map Row) eq_refl). }
  pose proof (undo_level _ _ _ _ _ _ _ _ Builder Take) as Undo.
  pose proof (return_reference (actual i) a n L r M f key d z vg k K resume selected ix
    Low Level Undo Next Source ltac:(discriminate)) as Text.
  destruct (response_progress i origin (history ++ qs) plan sigma own (at_clock h c) resume
    (Automatic d :: F) H c (Normal (RLoc selected)) k K (State M c) (Normal (as_index ix)) []
    Run At Text)
    as (es & events & final & Free & Quiet & Walk & Path & Seen).
  exists ((history ++ qs) ++ es),final. split.
  - eapply follow_part; [|exact (physical_client _ _ _ Walk)|now rewrite Free].
    eapply follow_part; [exact Prior|exact (physical_member _ _ _ _ _ Arrow)|now rewrite Price].
  - split; [exact Path|]. split; [exact Seen|]. split.
    + exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link Seen (map_clock _ _ _ _ _ c Div)).
    + exact (conj Count (conj Table (conj (NativeCxxLogic.below_later _ _ _ Below
        (Nat.le_succ_diag_r _)) Vars))).
Qed.

Definition variable_absent i origin first own k K M n a D m slot gen vt cq gq t dt g A B method j
    ty q w s parts ds limits G fuel St :=
  exists plan history sigma h L r f tail c,
    let u := Normalize.rfactors w s parts in
    let N := (f,Cell 0 (enc_typed w s u)) :: frame_heap a L n in
    let F := Automatic f :: division_stack n k K in
    let cmd := on_miss a (borrowed ty q) n f tail in
    kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
    fuel = S r /\ a < n /\ S (S n) <= f /\ S (S (S f)) <= c /\
    took_level a M (S r) L /\ NativeKernelLinear.level_at L a r /\
    NativeKernelLinear.builder_at N a ds limits G r St /\
    NativeKernelLinearValues.key_fits (w,s,u) /\
    Linear.find_var (Linear.svarmap St) w s u = None /\
    fetch N ty = Some (type_value w s) /\ root ty <> f /\
    fetch N q = Some (factor_vector parts) /\ root q <> f /\
    followed first history (at_host i sigma own h cmd F) /\
    carrying i origin plan history sigma own h cmd F N c
      a 0 D m slot gen vt cq gq t dt g A B method j.

Theorem variable_search : forall i sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G fuel St,
  let c := borrow_call a ty q k in let origin := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let plan := turn (actual i) in
  owed i -> fit (environment i) ->
  carrying i origin plan [] sigma own h c K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M q = Some (factor_vector parts) -> root q <> a -> NativeCxxValue.path q <> [] ->
  Syntax.int_ty_ok w s = true -> parts <> [] -> fits_size (List.length parts) ->
  every NativeKernelTrees.term_fits parts ->
  variable_failure i origin first own M n k K \/
  (exists policy es tau held d ix,
    n <= d /\ Linear.find_var (Linear.svarmap St) w s (Normalize.rfactors w s parts) = Some ix /\
    followed first es (at_host i tau own held (k (as_index ix)) K) /\
    carrying i origin policy es tau own held (k (as_index ix)) K M d
      a 0 D (S m) slot gen vt cq gq t dt g A B method j) \/
  variable_absent i origin first own k K M n a D m slot gen vt cq gq t dt g A B method j
    ty q w s parts ds limits G fuel St.
Proof.
  intros * Ow Well Input Builder Ty Apart Get Away Field OK Nonempty Size Fit.
  destruct (variable_key_lookup i sigma own h k K M n a D m slot gen vt cq gq t dt g A B method j
    ty q w s parts ds limits G fuel St Ow Well Input Builder Ty Apart Get Away Field OK Nonempty Size Fit)
    as [[Early _]|(pre & tau & held & L & r & f & tail & Site & -> & Low & Later & Take & Level &
       Still & Good & TyN & Other & GetN & New & Prior & _ & Before)].
  { now left. }
  set (arg := borrowed ty q). set (u := Normalize.rfactors w s parts).
  set (N := (f,Cell 0 (enc_typed w s u)) :: frame_heap a L n).
  set (F := Automatic f :: division_stack n k K). set (after := found_after a arg n tail w s u f).
  pose proof (proj2 (proj2 (proj2 (proj2 Before)))) as (Table & _ & Vars).
  destruct (builder_budget _ _ _ _ _ _ _ _ Still Vars) as (keys & Rows & Fitted & _).
  assert (Listed : lookup_keys vt).
  { exists (map key_of keys). split; [rewrite Rows; apply NativeKernelLinearValues.var_rows_keys|exact Fitted]. }
  destruct (variable_find i origin pre plan tau own held after F N (S f)
    a 0 D m slot gen vt cq gq t dt g A B method j w s u f [] method j TReturn []
    Before (NativeCxxLogic.fetch_here _ _ _ [] _) Listed Good)
    as (vg & ms & full & physical & res & policy & qs & last & es & rho &
        Map & Result & Walk & Blocks & Autos & Found & Match & Out & Earlier & Script & Charge &
        Paid & Path & (fs & clock & Run & Safe & Costs) & Back).
  pose proof (lookup_segment i T_variables (rows vt) D m method j slot gen vt (vars a) f vg N (S f)
    tau own held after F full physical res fs rho clock eq_refl eq_refl (NativeUnrTableInsert.rows_cells vt)
    Map Table (proj1 (proj2 Before)) Blocks Match Run A) as Segment.
  set (d := next (client full)).
  pose proof (follow_part _ _ _ es _ _ Prior (physical_member _ _ _ _ _ Segment)
    (eq_trans (exit_requests fs physical 0) Costs)) as Looked.
  unfold found_at in Looked,Back,Paid.
  destruct (location vt res) as [z|e] eqn:Loc.
  2: { left. destruct Back as (Done & At & _).
       assert (Refusal : NativeCxxLogic.only_allocation e).
       { destruct res as [[ix [|]]|ex]; [discriminate Loc|discriminate Loc|].
         injection Loc as <-. exact (variable_refusal _ _ _ _ _ _ _ _ _ _ _ _ _ Walk Found). }
       eapply key_refused with (L:=L) (f:=f) (kv:=enc_typed w s u) (d:=d) (ret:=after) (e:=e);
       [exact Low|lia|exact Builder|exact Take|exact Level|exact Looked|exact Done|exact At|exact Refusal|].
       exact (paid_tail _ _ _ _ _ Paid). }
  pose proof (variable_position _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Still Vars Good Found Loc
    (walk_marks _ _ _ _ _ _ _ _ _ _ _ Walk)) as Correct.
  pose proof (dispatch_path i origin policy (pre ++ es) rho own (at_clock held d) F N d
    a 0 D m slot gen vt cq gq t dt g A B method j z vg arg n f tail w s u
    (map_clock _ _ _ _ _ d Map) Back) as Route.
  right. unfold chosen_path in Route. destruct (Nat.eqb z (List.length (rows vt))) eqn:Test.
  - right. destruct Route as (steps & final & saved & (more & events & -> & Move & Price) & Live).
    exists policy,((pre ++ es) ++ more),final,saved,L,r,f,tail,(S (S d)).
    split; [exact Site|]. split; [reflexivity|]. split; [exact Low|]. split; [exact Later|]. split; [lia|].
    split; [exact Take|]. split; [exact Level|]. split; [exact Still|]. split; [exact Good|]. split; [exact Correct|].
    split; [exact TyN|]. split; [exact Other|]. split; [exact GetN|]. split; [exact New|].
    exact (conj (follow_part _ _ _ _ _ _ Looked Move Price) Live).
  - left. destruct Route as (steps & final & saved & resume & (more & events & -> & Move & Price) & Next & Live).
    destruct Correct as (ix & node & Known & Row & Here).
    destruct Input as (_ & At & Link & Count & Active).
    pose proof (projected_view i sigma (fun _ => c) K own h M n (Normal (RVal VUnit)) At) as View.
    assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
      by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
    pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Div.
    destruct (variable_hit i origin first own M n k K a ds limits G r St D m slot gen vt cq gq t dt g A B method j
      policy ((pre ++ es) ++ more) final saved L f (enc_typed w s u) d z vg resume node ix
      Low ltac:(lia) Earlier Builder Take Level Div Count Active (map_clock _ _ _ _ _ d Map)
      Row Here Next (follow_part _ _ _ _ _ _ Looked Move Price) Live)
      as (all & out & Reached & Done).
    exists policy,all,final,out,(S (S d)),ix. split; [lia|exact (conj Known (conj Reached Done))].
Qed.
