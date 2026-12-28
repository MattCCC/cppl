(* Follow the first variable call after a fresh division guard. The lookup
   uses the stored quotient and returns through its own vector temporary. *)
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

Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation anchor n K := (In (S n) (NativeUnrBufferStack.automatics K)).

Definition returned_quotient L i origin first own k K a D m slot gen vt cq gq t w s x y r ix :=
  exists plan history sigma h z node N f dt g A B method j,
    nth_error (rows vt) z = Some (enc_typed w s (quotient w s x y),V_index ix) /\
    nth_error (cells vt) z = Some node /\
    reads_index (actual i) D m node ix /\
    NativeKernelLinear.level_at N a (S r) /\
    assign false L (NativeKernelLinearRanges.fuel_place a) (V_index (S r)) = Some N /\
    following first history (at_host i sigma own h (k (as_index ix)) K) /\
    carrying i origin plan history sigma own h (k (as_index ix)) K N f
      a 0 D (S m) slot gen vt cq gq t dt g A B method j.

(* The exact returned row gives the index in both stores. Releasing
   the iterator, key, scope and by-value vector leaves the caller's
   original stack with the private clock advanced once by operator->. *)
Lemma quotient_hit : forall i origin first plan history sigma own h k K a n w s x y
    D m slot gen vt cq gq t dt g A B method j L r f d z vg resume node ix,
  let start := S (S n) in let kv := enc_typed w s (quotient w s x y) in
  let M := (f,Cell 0 kv) :: frame_heap a (singleton_heap L n w s x y) start in
  let F := Automatic f :: short_stack start (singleton_stack n k K) in
  let c := S (S d) in let call := found_key d resume in
  a < n -> n < f -> f < d -> NativeKernelLinear.level_at L a r ->
  (Z.of_nat (S r) < 4294967296)%Z -> index_result start resume ->
  map_at T_variables (rows vt) vg (State M d) (vars a) ->
  nth_error (rows vt) z = Some (kv,V_index ix) ->
  nth_error (cells vt) z = Some node ->
  following first history (at_host i sigma own h call (Automatic d :: F)) ->
  carrying i origin plan history sigma own h call (Automatic d :: F) (holding M d z vg a) c
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  returned_quotient L i origin first own k K a D m slot gen vt cq gq t w s x y r ix.
Proof.
  intros * Low Fresh Late Level Small Next Map Row Here Route Before.
  assert (Apart : a <> d) by lia.
  destruct (variable_arrow i origin history plan sigma own h resume F M d z vg a 0
    D m slot gen vt cq gq t dt g A B method j node Map Apart Here Before A method j)
    as (events & ns & Arrow & _ & Cost & Paid & (Run & At & Link & Count & Live) & Latest).
  pose proof (extend_part _ _ _ ns _ _ Route (physical_member _ _ _ _ _ Arrow)
    (eq_trans Cost (eq_sym Paid))) as Read.
  destruct Live as ((Slot & Nodes & Balanced) & Below & Vars).
  destruct (handed_reads T_variables D vt vg (State M d) (vars a) z node Nodes Map Here)
    as (key & value & Picked & Physical & Source).
  rewrite Row in Picked. injection Picked as <- <-.
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_index ix) Physical eq_refl) as Stored.
  set (selected := row_at (stamped vg (vars a)) z).
  set (q := NativeCxxValue.member selected F_second).
  assert (AtRow : fetch (holding M d z vg a) q = Some (V_index ix)).
  { unfold holding. rewrite NativeCxxLogic.fetch_there by exact Apart.
    exact (NativeCxxLogic.fetch_member _ _ F_second _ (V_index ix) Source eq_refl). }
  destruct (level_raise _ _ _ Level) as (N & Put).
  pose proof (index_passage (actual i) a n w s x y L r N f kv d z vg k K resume selected ix
    Low Level Put Next AtRow ltac:(discriminate)) as Text.
  rewrite (fuel_restored _ Small) in Put.
  set (cmd := resume (RLoc selected)).
  destruct (client_progress i origin (history ++ ns) plan sigma own (at_clock h c) cmd (Automatic d :: F)
    (holding M d z vg a) c k K (State N c) (Normal (as_index ix)) [] Run At Text)
    as (es & paths & final & Free & Quiet & Walk & Through & End).
  exists plan,((history ++ ns) ++ es),sigma,final,z,node,N,c,dt,g,A,B,method,j.
  split; [exact Row|]. split; [exact Here|]. split; [exact (index_reads _ _ _ _ _ Below Stored)|].
  split; [exact (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put))|].
  split; [exact Put|].
  split; [eapply extend_part; [exact Read|exact (physical_client _ _ _ Walk)|now rewrite Free]|].
  split; [exact Through|]. split; [exact End|].
  pose proof (projected_view i sigma (fun _ => cmd) (Automatic d :: F) own (at_clock h c)
    (holding M d z vg a) c (Normal (RVal VUnit)) At) as View.
  assert (Tidy : NativeUnrBufferHost.tidy (actual i) own (at_clock h c))
    by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
  pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Tidy View) as Active.
  destruct (pop_builder a t g M c 0 D (S m) slot gen vt d _ Apart Active Count Latest)
    as (View1 & Count1 & Live1).
  unfold M in View1,Count1,Live1.
  destruct (pop_builder a t g (frame_heap a (singleton_heap L n w s x y) start) c 0 D (S m) slot gen vt f _
    ltac:(lia) View1 Count1 Live1)
    as (View2 & Count2 & Live2).
  unfold frame_at in View2,Count2,Live2. cbn [born memory next] in View2,Count2,Live2.
  destruct (pop_builder a t g (singleton_heap L n w s x y) c 0 D (S m) slot gen vt (S start) _
    ltac:(unfold start; lia) View2 Count2 Live2) as (View3 & Count3 & Live3).
  destruct (pop_builder a t g L c 0 D (S m) slot gen vt (S n) _
    ltac:(lia) View3 Count3 Live3) as (View4 & Count4 & Live4).
  destruct (restore_builder _ _ _ _ _ _ _ _ _ _ _ _ _ _ Low Put View4 Count4 Live4)
    as (Loaded & Now & Variables).
  split; [|exact (conj Now Variables)].
  exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link End Loaded).
Qed.

Definition stopped_quotient i origin first own close :=
  exists plan history sigma held K M c err,
    gate_end i origin first own close plan history sigma held Return K M c (Thrown err).

Definition registered_quotient i origin first own close k K a p n
    D m slot gen vt cq gq tree w s x y ds limits G budget St :=
  exists plan history sigma held M c f dt g A B method j tail,
    let start := S (S n) in let q := S n in
    let cmd := on_miss a (temporary p q) start f tail in
    let F := Automatic f :: short_stack start (singleton_stack n k K) in
    following first history (at_host i sigma own held cmd F) /\
    close plan history (sigma,Running cmd F (State M c)) /\
    site_allocation (fun v => Leave (Return v)) i origin plan history sigma own held F M c
      (NativeCxxValue.member p F_type) (at_cell q) start f a D m slot gen vt cq gq tree dt g A B method j
      w s [quotient w s x y] ds limits G budget St tail close.

Definition quotient_lookup L i origin first own close k K a p n
    D m slot gen vt cq gq t w s x y ds limits G r St :=
  stopped_quotient i origin first own close \/
  match Linear.find_var (Linear.svarmap St) w s (quotient w s x y) with
  | Some ix => returned_quotient L i origin first own k K a D m slot gen vt cq gq t w s x y r ix
  | None =>
      (exists policy history sigma held F M c fail,
        let answer := diagnostic_result (actual i) c full_message in
        let tick := diagnostic_clock (actual i) c full_message in
        gate_end i origin first own close policy history sigma held fail F M tick answer) \/
      registered_quotient i origin first own close k K a p n
        D m slot gen vt cq gq t w s x y ds limits G r St
  end.

Lemma lookup_quotient : forall i origin first plan history sigma own h k K a p n w s x y
    D m slot gen vt cq gq t dt g A B method j L r f tail ds limits G St close,
  let start := S (S n) in let q := S n in let u := quotient w s x y in
  let M := (f,Cell 0 (enc_typed w s u)) :: frame_heap a (singleton_heap L n w s x y) start in
  let F := Automatic f :: short_stack start (singleton_stack n k K) in
  let arg := temporary p q in let ret := found_after a arg start tail w s u f in
  let cmd := find_call a f ret in
  a < n -> q < f -> NativeKernelLinear.level_at L a r ->
  (Z.of_nat (S r) < 4294967296)%Z -> kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a -> root p <> f ->
  own q = false -> Syntax.int_ty_ok w s = true -> NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  following first history (at_host i sigma own h cmd F) ->
  carrying i origin plan history sigma own h cmd F M (S f)
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  resumes i origin n close ->
  quotient_lookup L i origin first own close k K a p n D m slot gen vt cq gq t w s x y ds limits G r St.
Proof.
  intros * Low Fresh Level Small Site Model Ty Apart Previous Empty OK Fit Prior Current Finish.
  pose proof Current as (_ & At & _ & _ & Table & _ & Vars).
  destruct (builder_budget _ _ _ _ _ _ _ _ Model Vars) as (keys & Rows & Fitted & _).
  assert (Listed : lookup_keys vt).
  { exists (map key_of keys). split; [rewrite Rows; apply NativeKernelLinearValues.var_rows_keys|exact Fitted]. }
  assert (Key : fetch M (at_cell f) = Some (enc_typed w s u))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  destruct (variable_find i origin history plan sigma own h ret F M (S f)
    a 0 D m slot gen vt cq gq t dt g A B method j w s u f [] method j TReturn []
    Current Key Listed Fit)
    as (vg & ms & full & physical & res & policy & qs & last & es & tau &
        Map & Result & Walk & Blocks & Autos & Found & Match & Out & Earlier & Script & Charge &
        Paid & Path & (fs & clock & Run & Safe & Costs) & Back).
  pose proof (lookup_segment i T_variables (rows vt) D m method j slot gen vt (vars a) f vg M (S f)
    sigma own h ret F full physical res fs tau clock eq_refl eq_refl (NativeUnrTableInsert.rows_cells vt)
    Map Table At Blocks Match Run A) as Segment.
  assert (Price : requests (fs ++ [exit_event physical]) = requests es).
  { rewrite (exit_requests fs physical 0 : requests (fs ++ [exit_event physical]) = requests fs).
    exact Costs. }
  pose proof (extend_part _ _ _ es _ _ Prior (physical_member _ _ _ _ _ Segment) Price) as After.
  set (d := next (client full)).
  assert (Anchor : anchor n F) by exact (or_intror (or_intror (or_introl eq_refl))).
  unfold found_at in Back,After. destruct (location vt res) as [z|err] eqn:Loc.
  2: { left. exists policy,(history ++ es),tau,(at_clock h d),F,M,d,err.
       split; [exact After|]. split; [exact (proj1 Back)|].
       split; [exact (proj1 (proj2 Back))|]. exact (Finish _ _ _ (proj1 Back) Anchor). }
  right.
  pose proof (variable_position _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Model Vars Fit Found Loc
    (walk_marks _ _ _ _ _ _ _ _ _ _ _ Walk)) as Correct.
  pose proof (dispatch_path i origin policy (history ++ es) tau own (at_clock h d) F M d
    a 0 D m slot gen vt cq gq t dt g A B method j z vg arg start f tail w s u
    (map_clock _ _ _ _ _ d Map) Back) as Route.
  unfold chosen_path in Route. destruct (Nat.eqb z (List.length (rows vt))).
  - rewrite Correct.
    destruct Route as (before & rho & held & (ns & events & -> & Part & Equal) & Live).
    pose proof (extend_part _ _ _ _ _ _ After Part Equal) as Miss.
    set (past := (history ++ es) ++ ns).
    assert (Factors : fetch M (at_cell q) = Some (factor_vector [u])).
    { unfold M,frame_at. cbn [born memory next].
      rewrite NativeCxxLogic.fetch_there,NativeCxxLogic.fetch_there; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)| |].
      all: change (root (at_cell q)) with q; unfold q,start in *; lia. }
    assert (Whole : NativeUnrBufferHost.whole own (at_cell q) = false).
    { unfold NativeUnrBufferHost.whole. cbn [root at_cell NativeCxxValue.path]. now rewrite Empty. }
    destruct (allocate_site i origin policy past rho own held F M (S (S d)) a D m slot gen vt cq gq t
      dt g A B method j (NativeCxxValue.member p F_type) (at_cell q) start f tail w s [u] ds limits G r St
      (fun v => Leave (Return v)) n close Live Site Model Key Ty Apart Previous Factors
      ltac:(change (q <> a); unfold q; lia) (Nat.lt_neq _ _ Fresh) Whole OK Fit Correct
      ltac:(unfold q in *; lia) Finish Anchor)
      as [(silent & text & saved & fail & Free & Quiet & Prefix & Through & Seen)|Allocation].
    + left. pose proof (extend_part _ _ _ silent _ _ Miss (physical_client _ _ _ Prefix)
        (eq_trans Quiet (eq_sym Free))) as Near.
      set (b := S (S (S d))). set (answer := diagnostic_result (actual i) b full_message).
      set (f' := diagnostic_clock (actual i) b full_message).
      destruct (client_progress i origin (past ++ silent) policy rho own saved (report_full fail) F M b
        fail F (State M f') answer _ Through Seen (report_passage _ _ _ _ _ _))
        as (steps & observed & final & Cost & Paid' & Done & Last & End).
      exists policy,((past ++ silent) ++ steps),rho,final,F,M,b,fail.
      split; [eapply extend_part; [exact Near|exact (physical_client _ _ _ Done)|now rewrite Cost]|].
      split; [exact Last|]. split; [exact End|]. apply (Finish _ _ _ Last). destruct answer; exact Anchor.
    + right. exists policy,past,rho,held,M,(S (S d)),f,dt,g,A,B,method,j,tail.
      split; [exact Miss|]. split; [exact (Finish _ _ _ (proj1 Live) Anchor)|exact Allocation].
  - destruct Correct as (ix & node & Known & Row & Here). rewrite Known.
    destruct Route as (before & rho & held & resume & (ns & events & -> & Part & Equal) & Next & Live).
    exact (quotient_hit i origin first policy ((history ++ es) ++ ns) rho own held k K a n w s x y
      D m slot gen vt cq gq t dt g A B method j L r f d z vg resume node ix Low
      ltac:(unfold q in *; lia) Earlier Level Small Next (map_clock _ _ _ _ _ d Map) Row Here
      (extend_part _ _ _ _ _ _ After Part Equal) Live).
Qed.

Lemma render_quotient : forall i origin first plan history sigma own h k K a p n w s x y
    D m slot gen vt cq gq t dt g A B method j L r rest ret ds limits G St close,
  let start := S (S n) in let q := S n in let c := S (S start) in
  let M := frame_heap a (singleton_heap L n w s x y) start in
  let F := short_stack start (singleton_stack n k K) in
  let ty := NativeCxxValue.member p F_type in let cmd := render_call ty q ret in
  a < n -> NativeKernelLinear.level_at L a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  kernel_function 443 = Some (variable_method rest) -> key_code a p q start rest = cmd ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> root p <> a ->
  lookup q M = Some (Cell 0 (singleton w s x y)) -> own q = false ->
  copying (quotient_value w s x y) = CopyOk -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  following first history (at_host i sigma own h cmd F) ->
  carrying i origin plan history sigma own h cmd F M c
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  resumes i origin n close ->
  quotient_lookup L i origin first own close k K a p n D m slot gen vt cq gq t w s x y ds limits G r St.
Proof.
  intros * Low Level Small Site Call Model TypeAt Away Get Empty Copy OK Fit Prior Current Finish.
  destruct (find_stmt_site _ Site) as (tail & ->).
  assert (Clean : NativeUnrBufferHost.whole own (at_cell q) = false).
  { unfold NativeUnrBufferHost.whole. cbn [root at_cell NativeCxxValue.path]. now rewrite Empty. }
  destruct (render_branch i origin plan history sigma own h ret F M c ty (at_cell q) w s Syntax.OQuot x y
    a 0 D m slot gen vt cq gq t dt g A B method j Current TypeAt
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get) Clean Copy)
    as [(es & events & held & err & _ & Paid & Walk & Run & Seen)|
        (es & events & held & _ & Paid & Walk & Through & At & Link & Count & Live)].
  { left. exists plan,(history ++ es),sigma,held,(Caller ret :: F),M,(S c),err.
    split; [eapply extend_part; [exact Prior|exact (physical_client _ _ _ Walk)|exact Paid]|].
    split; [exact Run|]. split; [exact Seen|].
    exact (Finish _ _ _ Run (or_intror (or_introl eq_refl))). }
  set (f := S (S (S (S c)))).
  pose proof (extend_part _ _ _ es _ _ Prior (physical_client _ _ _ Walk) Paid) as Rendered.
  destruct (typed_key a p q start tail w s x y f ret Call) as [search Resume].
  pose proof (exact_find _ _ _ _ _ _ _ _ _ _ _ _ Call Resume) as ->.
  destruct (fill_typed_key _ _ _ _ _ _ _ _ _ _ F Resume TypeAt i sigma own held At)
    as (ns & final & _ & Steps & Path & Seen).
  set (key := enc_typed w s (quotient w s x y)).
  set (lookup := find_call a f (search_after a p q start tail w s x y f)).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Previous : root p < f) by exact (NativeCxxLogic.fetch_root _ _ _ _ TypeAt Below).
  assert (Bound : q < f) by exact (Below _ _ Get).
  assert (Input : a < f) by (unfold q in *; lia).
  assert (Kept : fetch ((f,Cell 0 key) :: M) ty = Some (type_value w s)).
  { rewrite NativeCxxLogic.fetch_there; [exact TypeAt|exact (Nat.lt_neq _ _ Previous)]. }
  refine (lookup_quotient i origin first plan ((history ++ es) ++ ns) sigma own final k K a p n w s x y
    D m slot gen vt cq gq t dt g A B method j L r f tail ds limits G St close
    Low Bound Level Small Site (builder_above _ _ _ _ _ _ _ _ _ Model Input)
    Kept Away (Nat.lt_neq _ _ Previous) Empty OK Fit (extend_client _ _ _ _ _ Rendered Steps) _ Finish).
  refine (fresh_client i origin plan (history ++ es) sigma own held F M f
    (ret (RVal (quotient_value w s x y))) a 0 D m slot gen vt cq gq t dt g A B method j
    ns sigma final lookup (Automatic f :: F) f key At Link Count Live (le_n _) _ Seen).
  apply keep_course; [|intros [Lost|Lost]; discriminate].
  eapply course_app; [exact (proj1 Through)|exact (Path _)].
Qed.

Definition prepared_progress M i origin first own close k K a p n
    D m slot gen vt cq gq t w s x y ds limits G budget St :=
  match budget with
  | 0 => at_limit i origin first own close
  | S r => exists L,
      assign false M (NativeKernelLinearRanges.fuel_place a) (V_index r) = Some L /\
      quotient_lookup L i origin first own close k K a p n D m slot gen vt cq gq t w s x y ds limits G r St
  end.

Lemma temporary_registration : forall i origin first own close plan history sigma k K M n p a
    D m slot gen vt cq gq t dt g A B method j w s x y budget ds limits G St,
  opening i origin first own close plan history sigma k K M n p
    a 0 D m slot gen vt cq gq t dt g A B method j w s x y budget ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  a < n -> root p <> a -> copying (quotient_value w s x y) = CopyOk ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  resumes i origin n close ->
  prepared_progress M i origin first own close k K a p n D m slot gen vt cq gq t w s x y ds limits G budget St.
Proof.
  intros * (rest & es & entry & N & fs & held & cmd & Site & _ & _ & _ & _ & Empty & Put & Route &
    Active & _ & Model & Case) Builder Low Away Copy OK Fit Finish.
  pose proof (proj2 (Model _ _ _ _ Builder)) as Live.
  pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder))) as Small.
  change (budget <= 4096) in Small.
  destruct budget as [|r].
  { destruct Case as (_ & _ & Limit). exact Limit. }
  destruct Case as (ret & fields & -> & Call & Obj & Ty & Get & _).
  change (assign false (singleton_heap M n w s x y) (NativeKernelLinearRanges.fuel_place a)
    (V_index r) = Some N) in Put.
  destruct (NativeKernelLinearRanges.assign_below _ (S n) _ _ (NativeKernelLinearRanges.fuel_place a)
    _ _ ltac:(change (a <> S n); lia) Put) as (L & Updated & ->).
  exists L. split; [exact Updated|].
  exact (render_quotient i origin first plan ((history ++ es) ++ fs) sigma own held k K a p n w s x y
    D m slot gen vt cq gq t dt g A B method j L r rest ret ds limits G St close Low
    (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Updated)) ltac:(lia)
    Site Call Live Ty Away Get Empty Copy OK Fit Route Active Finish).
Qed.

Definition entered_with (kept : NativeCxxLogic.heap -> Prop) i origin first own (close : closing) k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St :=
  let q := at_cell (quotient_cell (S (S n))) in
  let F := Automatic (root q) :: division_stack n k K in
  let initial := Linear.with_div St w s (quotient w s x y) in
  exists r M plan history sigma h f t dt g A B method j ix ret,
    let start := S (S f) in
    let cmd := Invoke 443 (prepared_args a p w s x y) ret in
    let site := (sigma,Running cmd F (State M (S start))) in
    let node := at_host i sigma own h cmd F in
    let done := quotient_completed i origin history plan site own h ret F a M start
      ds limits G r initial w s x y close in
    fuel = S r /\ division_model ds limits G St a w s x y r M /\
    quotient_callback a p n ret /\ kept M /\
    rows t = insert_at ix (division_row (quotient_key w s x y)) (rows tree) /\
    following first history node /\
    carrying i origin plan history sigma own h cmd F M (S start)
      a 0 D m slot gen vt cq gq t dt g A B method j /\
    close plan history site /\
    (exists mark, resumes i origin mark close /\ anchor mark F) /\
    resumes i site start done /\
    prepared_progress M i site (node,[]) own done ret F a p start
      D m slot gen vt cq gq t w s x y ds limits G r initial.

Definition entered_quotient := entered_with (fun _ => True).

Theorem register_kept : forall (kept : NativeCxxLogic.heap -> Prop) i origin first own close k K a p n fuel w s x y
    cq gq tree D m slot gen vt ds limits G St,
  owed i -> Syntax.int_ty_ok w s = true -> NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  first_recursive i origin first own close k K a p n fuel
    w s x y cq gq tree 0 D m slot gen vt
    (fun r M => division_model ds limits G St a w s x y r M /\ kept M) ->
  entered_with kept i origin first own close k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St.
Proof.
  intros * Ow OK Fit (r & M & -> & (Model & Retained) & plan & history & sigma & h & f & t & dt & g & A & B &
    method & j & ix & ret & fields & Added & _ & _ & Route & Current & Closed & Object & _ & Ty &
    Read & Copy & Away & Low & (mark & Finish & Slot) & Callback & _).
  set (q := at_cell (quotient_cell (S (S n)))).
  set (F := Automatic (root q) :: division_stack n k K).
  set (initial := Linear.with_div St w s (quotient w s x y)).
  set (start := S (S f)).
  set (cmd := Invoke 443 (prepared_args a p w s x y) ret).
  set (site := (sigma,Running cmd F (State M (S start)))).
  set (node := at_host i sigma own h cmd F).
  set (done := quotient_completed i origin history plan site own h ret F a M start
    ds limits G r initial w s x y close).
  pose proof (prepared_resume i origin history plan sigma own h ret F M start a p ds limits G r initial
    w s x y mark close Ow (proj1 Current) (proj1 (proj2 Current)) (proj2 Model) Ty Away OK
    (proj2 Fit) Finish Slot) as Resume.
  exists r,M,plan,history,sigma,h,f,t,dt,g,A,B,method,j,ix,ret.
  split; [reflexivity|]. split; [exact Model|].
  split; [exact Callback|]. split; [exact Retained|]. split; [exact Added|]. split; [exact Route|].
  split; [exact Current|]. split; [exact Closed|].
  split; [exists mark; exact (conj Finish Slot)|]. split; [exact Resume|].
  assert (Begin : carrying i site plan [] sigma own h cmd F M (S start)
    a 0 D m slot gen vt cq gq t dt g A B method j).
  { split; [apply keep_course; [constructor|intros [Lost|Lost]; discriminate]|exact (proj2 Current)]. }
  pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ (proj2 Model)))) as Small.
  change (r <= 4096) in Small.
  pose proof (open_temporary i site (node,[]) own done plan [] sigma h ret F M start p
    a 0 D m slot gen vt cq gq t dt g A B method j w s x y r fields start (follow_here node [])
    Begin Object Ty Away Copy Read ltac:(lia) Resume (or_introl eq_refl)) as Body.
  exact (temporary_registration i site (node,[]) own done plan [] sigma ret F M start p a
    D m slot gen vt cq gq t dt g A B method j w s x y r ds limits G initial
    Body (proj2 Model) Low Away Copy OK Fit Resume).
Qed.

Theorem register_quotient : forall i origin first own close k K a p n fuel w s x y
    cq gq tree D m slot gen vt ds limits G St,
  owed i -> Syntax.int_ty_ok w s = true -> NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  first_recursive i origin first own close k K a p n fuel
    w s x y cq gq tree 0 D m slot gen vt (division_model ds limits G St a w s x y) ->
  entered_quotient i origin first own close k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St.
Proof.
  intros * Ow OK Fit (r & M & -> & Model & New).
  eapply register_kept; [exact Ow|exact OK|exact Fit|].
  exists r,M. exact (conj eq_refl (conj (conj Model I) New)).
Qed.

Definition division_visit i origin first own close k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St :=
  (fuel = 0 /\ at_limit i origin first own close) \/
  division_exit i origin first own close k K a fuel \/
  (Linear.mem_div (Linear.sdivs St) w s (quotient w s x y) = false /\
    entered_quotient i origin first own close k K a p n fuel
      w s x y cq gq tree D m slot gen vt ds limits G St).

(* A successful insertion consumes the registration already carried by
   this invocation. No caller supplies a replacement table or policy. *)
Theorem division_walk : forall i origin pre base sigma own h H d K a b c
    op w s x y fuel cq A B method j gq tree dt D m slot gen vt ds limits G St first past close,
  owed i ->
  division_returned i origin pre base sigma own h H d K a b c
    op w s x y fuel cq A B method j gq tree dt 0 D m slot gen vt ds limits G St first past close ->
  exists cl k es saved,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (d,Cell 0 (VPtr (Some p))) :: H in
    let n := selector_clock d op in let L := Automatic d :: K in
    let call := division_entry a p k in let node := at_host i sigma own saved call L in
    lookup b H = Some cl /\ requests es = [] /\
    host_walk (at_host i sigma own h c K) es node /\ followed first (past ++ es) node /\
    through_call i origin (table_reply i base) (pre ++ es) (sigma,Running call L (State N n)) /\
    division_visit i origin (node,pre ++ es) own close k L a p n fuel w s x y cq gq tree
      D m slot gen vt ds limits G St.
Proof.
  intros * Ow (cl & k & es & saved & now & Look & Quiet & Walk & Run & _ & _ & _ & _ & Full &
    _ & OK & Fit & Branch & _).
  exists cl,k,es,saved. split; [exact Look|]. split; [exact Quiet|].
  split; [exact Walk|]. split; [exact Full|]. split; [exact Run|].
  destruct Branch as [Limit|[Done|New]].
  - now left.
  - now right; left.
  - right. right. split.
    + destruct New as (r & M & _ & (Fresh & _) & _). exact Fresh.
    + eapply register_quotient; [exact Ow|exact OK|exact Fit|exact New].
Qed.

Definition after_quotient St w s x y :=
  let u := quotient w s x y in
  NativeKernelLinearVariable.variable_registered (Linear.with_div St w s u) w s u.

(* The scope charges and both constrain calls preserve divisions_.
   Consequently repeating define_division on the registered quotient
   cannot open another recursive variable. *)
Lemma recorded_quotient : forall St w s x y,
  Linear.mem_div (Linear.sdivs (after_quotient St w s x y)) w s (quotient w s x y) = true.
Proof.
  intros *.
  set (u := quotient w s x y).
  assert (Kept : Linear.sdivs (after_quotient St w s x y) = Linear.sdivs St ++ [(w,s,u)])
    by (destruct w; reflexivity).
  rewrite Kept,NativeKernelLinearValues.mem_div_app.
  cbn [Linear.mem_div]. rewrite (proj2 (NativeKernelLinearValues.key_eqb_same w s u w s u) eq_refl).
  apply orb_true_r.
Qed.

Lemma repeated_guard : forall i origin first own close k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St,
  division_visit i origin first own close k K a p n fuel w s x y cq gq tree D m slot gen vt
    ds limits G (after_quotient St w s x y) ->
  (fuel = 0 /\ at_limit i origin first own close) \/ division_exit i origin first own close k K a fuel.
Proof.
  intros * [Limit|[Done|[Missing _]]]; [now left|now right|].
  rewrite recorded_quotient in Missing. discriminate Missing.
Qed.
