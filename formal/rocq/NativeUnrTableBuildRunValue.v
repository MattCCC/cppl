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
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeCxxFrames Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableBuildPrefixFlow NativeUnrTableCache.
From CppL Require NativeUnrTablePathConvertScope NativeUnrTablePathValue NativeKernelPolynomial NativeKernelLinearValue NativeKernelLinearSteps.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableBuildWrapTail NativeUnrTableBuildWrapRange.
From CppL Require Import NativeUnrTableSubtractCopy NativeUnrTableBuildBounded.
From CppL Require LinearConsistency NativeUnrTableValueLookup
  NativeUnrTablePathCoverage NativeUnrTableCombination NativeUnrTableSubtractRelease.
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableBuildTogether
  NativeUnrTableValuesReceipt NativeUnrTableValuesClient NativeUnrTableSave
  NativeUnrTableBuildCacheModel NativeUnrTablePathFind.
From CppL Require Import NativeUnrTableBuildCached NativeUnrTableBuildWrapBound
  NativeUnrTableBuildWrapEnd NativeUnrTableBuildPush NativeUnrTableBuildWrapInsert.
From CppL Require NativeUnrTableBuildMonomials NativeUnrTablePathMove Semantics.
From CppL Require Import NativeUnrTableBuildCacheTail.
From CppL Require Import NativeUnrTableBuildReturn NativeUnrTableBuildCacheFinite.
From CppL Require Import NativeUnrTableBuildCacheRead.
From CppL Require Import NativeUnrTableBuildCacheScalar NativeUnrTableBuildCacheExact.
From CppL Require Import NativeUnrTableBuildCacheFinish.
From CppL Require Import NativeUnrTableValueLookup NativeUnrTableRegistrationNext
  NativeUnrTableRegistrationFlow NativeUnrTableDepth NativeUnrTablePathRanges NativeUnrTableBuilder.
From CppL Require NativeKernelProjectionApart.
From CppL Require Import NativeUnrTableBuildCacheRestore NativeUnrTableBuildCacheMiss
  NativeUnrTableStaticProductLookup.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.

Local Abbreviation index St := (List.length (Linear.svars St)).

Local Abbreviation fuel_place a := (NativeKernelLinearRanges.fuel_place a).
Local Abbreviation local_heap a M n f w s v :=
  (prepared_memory (memory (frame_at a M n true)) f w s v).
Local Abbreviation local_stack n f v k K :=
  (prepared_stack f (key_cell v f) (division_stack n k K)).

From CppL Require Import NativeUnrTableBuildRunFinish NativeUnrTableBuildRunLoop
  NativeUnrTableBuildRunFactor NativeUnrTableBuildCacheOpen NativeUnrTablePathState NativeUnrTableBuildMonomials
  NativeUnrTableBuildFactorResult NativeUnrTableBuildFactorResponse
  NativeUnrTableVariableInvocation NativeUnrTableVariableResult NativeUnrTablePathBorrow
  NativeUnrTablePathCoverage NativeUnrTablePathReturn NativeUnrTablePathGuard.
From CppL Require NativeKernelLinearValueModel NativeUnrTablePathValue NativeKernelLinearVariable.
Module P := NativeUnrTablePathValue.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).


(* Both the original branch and a resumed conversion store the
   singleton via the same cache entry and return to the same caller. *)
Lemma finish_single : forall i own origin first k K M n a ds limits G budget St x slot gen cq gq xc xg rc rg
    f N w s v term ty d poly tag extra plan rho Q U D' m' vt' B' tree' X' mx' xt' C' mc' ct' full tc t
    fs ix,
  let key := key_cell v f in let L := local_heap a N n f w s v in
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let F := local_stack n f v k K in
  a < n -> S (S n) <= f -> n <= count origin ->
  NativeKernelLinear.builder_at M a ds limits G (S budget) St ->
  took_level a M (S budget) N ->
  NativeKernelLinearMembers.moved a L Q -> NativeCxxLogic.below d Q ->
  NativeKernelLinear.builder_at Q a ds limits G budget U ->
  accounted St -> accounted U -> value_growth 0 St U ->
  Syntax.int_ty_ok w s = true ->
  cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  NativeKernelTrees.term_fits v -> fetch Q (at_cell key) = Some (enc_typed w s v) ->
  v = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x ->
  Linear.find_value (Linear.svalues St) w s v = None ->
  poly = Normalize.read w s v -> poly = ([(fs,1%Z)],0%Z) ->
  NativeKernelLinear.eventually (fun fuel =>
    Linear.variable (signature_of ds) (body_of ds) G (S (max_term_depth limits)) fuel St w s fs) (U,ix) ->
  natural_table T_terms full tc 0 t [ix] -> holds_terms (memory (blocks full)) t [(ix,1%Z)] ->
  variable_link a Q D' m' slot gen vt' -> table_in (memory B') cq gq tree' ->
  NativeCxxLogic.below (next B') (memory B') ->
  fetch Q (divisions_field a) = Some (map_value T_divisions (rows tree')) ->
  cache_link a Q X' mx' xc xg xt' -> range_link a Q C' mc' rc rg ct' ->
  bound_path i plan rho own (after_case env ret d) (expression_stack d F)
    origin first (expression_cells Q d w s poly tag [(ix,1%Z)] 0) (Normal CNext) ->
  value_result_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
    i own origin first k K M n a ds limits G (S budget) St slot gen cq gq xc xg rc rg.
Proof.
  intros * Early Later Earlier Start Took Moved Bound New Account Good Growth OK Room Max VFit Key' Norm
    Missing Read Polynomial Event Natural Held Var Table' Low' Div' Cache' Range Exit.
  pose proof (cache_after _ _ _ _ Room Growth) as Space. rewrite Nat.add_0_r in Space.
  destruct (single_saved i plan rho own (local_stack n f v k K) Q a term ty n f key ret d
    w s v poly tag ix ds limits G budget U extra (memory (blocks full)) (next (blocks full)) t
    X' mx' 0 0 xc xg xt' origin first Exit Bound New Space Max OK VFit Key' Held
    (proj2 (proj2 (proj2 (proj2 Natural)))) Cache')
    as (stored & policy & final & R & c & answer & treeX & Time & Path & Record & Store).
  destruct Event as [l Invoke].
  destruct (proj1 (proj2 (LinearConsistency.translation_keeps (signature_of ds) (body_of ds)
    G (S (max_term_depth limits)) l)) St w s fs U ix (Invoke l (le_n l)) (proj1 Account))
    as (Valid & _ & Found).
  assert (Desc : LinearConsistency.described U w s v (Linear.evar ix)).
  { split; [apply LinearConsistency.evar_bounded; eapply LinearConsistency.variable_bound; eassumption|].
    rewrite <- Read. rewrite Polynomial. exists ix. exact (conj Found eq_refl). }
  refine (stored_value_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
    i own origin first k K M n a ds limits G budget St slot gen cq gq xc xg rc rg
    f N w s v policy final Q R c [(ix,1%Z)] 0 U D' m' vt' B' tree' C' mc' ct' treeX stored
    (term_image mx' t) answer (Linear.evar ix) Early Later (Nat.le_trans _ _ _ Earlier Time) Start Took
    ltac:(destruct (proj1 (proj1 Record)) as [cl ->];now apply NativeKernelLinearMembers.moved_step)
    New Good Growth ltac:(unfold fits_wide;lia) Desc Var Table' Low' Div' Range Path Record
    (fun y Eq => Store y Eq Desc) _).
  intro RowFit. split; [exact OK|]. exists [(ix,1%Z)],0%Z,(Linear.evar ix).
  split; [reflexivity|]. split; [exact (NativeKernelLinearVariable.evar_same ix)|].
  split; [exact RowFit|]. split; [unfold fits_wide;lia|].
  rewrite Polynomial in Read.
  exists (S l). intros [|l'] Enough; [lia|].
  exact (NativeKernelLinearValueModel.value_single_model _ _ _ _ _ _ _ _ _ Norm Missing l'
    fs U ix (eq_sym Read) (Invoke l' ltac:(lia))).
Qed.

Definition factor_position d (poly : Normalize.poly) (St : Linear.state) j rs route U :=
  match Linear.single (fst poly) (snd poly) with
  | Some _ => j = 0 /\ rs = ([] : list (nat * Z)) /\ route = None /\ U = St
  | None => 0 <= j /\ exists remaining, List.length (fst poly) = S j + remaining /\
      route = Some (term_locations d (S j) remaining)
  end.

Definition value_waiting i origin first own k K M n a term ty ds limits G r St x w s
    slot gen cq gq A method part xc xg rc rg :=
  exists budget N f v poly d,
    let key := key_cell v f in let L := local_heap a N n f w s v in
    let F := expression_stack d (local_stack n f v k K) in
    r = S budget /\ took_level a M r N /\ a < n /\ S (S n) <= f /\ S key < d /\
    NativeKernelTrees.term_fits v /\
    v = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x /\
    Linear.find_value (Linear.svalues St) w s v = None /\ Syntax.int_ty_ok w s = true /\
    poly = Normalize.read w s v /\ fst poly <> [] /\ NativeKernelLinear.polynomial_fits w s poly /\
    NativeKernelLinear.builder_at L a ds limits G budget St /\
    fetch L (at_cell key) = Some (enc_typed w s v) /\ fetch L (at_cell f) = Some (norm_value v) /\
    recursive_factor i origin first own F n a term ty f key d (prepared_exit n) w s poly
      ds limits G budget St slot gen cq gq A method part xc xg rc rg L (factor_position d poly St).

(* An invocation either returns to its caller, including unwind, or reaches
   the selection of a conversion or a first division in a nested variable. *)
Theorem value_progress_width : forall i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra,
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St -> accounted St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  variable_link a M D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  value_result_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
    i own origin first k K M n a ds limits G r St slot gen cq gq xc xg rc rg \/
  value_waiting i origin first own k K M n a term ty ds limits G r St x w s
    slot gen cq gq A method part xc xg rc rg.
Proof.
  intros * Ow Fit At Start Account Input Apart Size TypeAt Away Width Vars Table Low Div Cache Ranges Room Max.
  destruct (value_open_width i sigma own h k K M n a term ty ds limits G r St x w s
    X mx 0 0 xc xg xt extra Ow Fit At Start Input Apart Size TypeAt Away Width Cache Room Max)
    as [Done|Waiting].
  { left. destruct Done as (policy & tau & R & c & result & Exit & Later & Moved & Level & Outcome).
    exists policy,tau,R,c,result. split; [exact Exit|]. split; [exact Later|]. split; [exact Moved|].
    split; [exact Level|]. destruct Outcome as [Bad|[Raised|Good]]; [now left|now right;left|right;right].
    destruct Good as (rs & z & full & dc & fresh & U & X' & mx' & xt' & Eq & Natural & Rows & Sizes &
      Wide & Value & Model & Now & Growth & Link & Var & Range & Same).
    exists rs,z,full,dc,fresh,U,D,m,vt,B,tree,X',mx',xt',C,mc,ct.
    split; [exact Eq|]. split; [exact Natural|]. split; [exact Rows|]. split; [exact Sizes|].
    split; [exact Wide|]. split; [exact Value|]. split; [exact Model|]. split; [exact (Now Account)|]. split; [exact Growth|].
    split; [exact (Var _ _ _ _ _ Vars)|]. split; [exact Table|]. split; [exact Low|].
    split; [exact (eq_trans Same Div)|]. exact (conj Link (Range _ _ _ _ _ Ranges)). }
  destruct Waiting as (budget & N & f & v & poly & d & base & tau & es & events & last &
    -> & Took & Early & Later & KeyBound & VFit & Norm & Missing & OK & Read & Nonempty & Poly & Below &
    (_ & RangeL & VarL & _ & DivL) & Current & Link & Key & Saved & Ty & Walk & Price & Through & Here).
  destruct poly as [[|[fs cf] ms] z]; [now destruct Nonempty|].
  set (poly := (((fs,cf)::ms,z) : Normalize.poly)) in *.
  set (key := key_cell v f) in *.
  set (L := local_heap a N n f w s v) in *.
  set (ret := prepared_exit n) in *.
  set (env := prepared_env a term ty n f key) in *.
  set (body := expression_body env ret d) in *.
  set (F := expression_stack d (local_stack n f v k K)) in *.
  set (temp := header_storage (S (S d))).
  assert (Empty : holds_terms (memory (blocks temp)) Leaf []) by repeat constructor.
  pose proof (local_header temp Leaf [] Empty ltac:(constructor) (NativeCxxLogic.below_nil 0)) as Header.
  destruct (expression_builder L a d ds limits G budget St ty w s poly 0 [] 0 Below Current Ty)
    as [Model TypeNow].
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Get].
  pose proof (first_factor_call (actual i) L n a term ty f key d F w s fs cf ms z (S (S d)) ret fields
    Get TypeNow OK Poly) as Text.
  assert (Initial : progress_at ds limits G St w s (fst poly) 0 St [] [])
    by apply NativeKernelLinearValueModel.gathered_none.
  assert (First : followed first es (at_host i tau own last body F)) by (now exists events).
  lazymatch goal with |- _ \/ ?rest =>
    assert (Resume : recursive_factor i origin first own F n a term ty f key d ret w s poly
      ds limits G budget St slot gen cq gq A method part xc xg rc rg L (factor_position d poly St) -> rest)
  end.
  { intros Pending. exists budget,N,f,v,poly,d.
    split; [reflexivity|]. split; [exact Took|]. split; [exact Early|]. split; [exact Later|].
    split; [exact KeyBound|]. split; [exact VFit|]. split; [exact Norm|].
    split; [exact Missing|]. split; [exact OK|]. split; [exact Read|].
    split; [exact Nonempty|]. split; [exact Poly|]. split; [exact Current|].
    exact (conj Key (conj Saved Pending)). }
  destruct (NativeKernelLinearMembers.builder_cell ds limits G L a budget St Current) as [old Look].
  assert (Last : f < key) by (unfold key,key_cell,after;destruct (owns_storage _);lia).
  assert (Preserve : forall Q, NativeKernelLinearMembers.moved a L Q ->
      fetch Q (at_cell key) = Some (enc_typed w s v) /\
      fetch Q (at_cell f) = Some (norm_value v) /\ fetch Q ty = Some (type_value w s)).
  { intros Q [cl ->]. pose proof (NativeKernelLinearMembers.away_update a cl old L Look) as Keep.
    split; [exact (Keep (at_cell key) _ ltac:(change (key <> a);lia) Key)|].
    split; [exact (Keep (at_cell f) _ ltac:(change (f <> a);lia) Saved)|exact (Keep _ _ Away Ty)]. }
  cbv zeta in Text. fold poly in Text.
  destruct (Linear.single (fst poly) (snd poly)) as [parts|] eqn:One.
  - replace (first_route poly d) with (@None (list place)) in Text
      by (unfold first_route;cbn [poly fst snd] in One |- *;now rewrite One).
    destruct (run_factor i origin first own F n a term ty f key d ret w s poly
      ds limits G budget St slot gen cq gq A method part xc xg rc rg
      base es tau last L (S (S d)) body 0 0 [] None St fs cf [] v
      D m vt B tree X mx xt C mc ct (placed (table_object Leaf) temp) 0 Leaf
      Ow Fit Below Current Account Initial Read Poly eq_refl Ty Away OK
      (VarL _ _ _ _ _ Vars) Table Low (eq_trans DivL Div) Link (RangeL _ _ _ _ _ Ranges)
      Header Empty First Through Here Text)
      as [Pending|(Q & Moved & Bound & Level & plan & rho & tag & ys & status & Exit & Failure & Done)].
    { right. apply Resume. unfold factor_position. rewrite One. exact Pending. }
    left.
    assert (Case : status = Normal CNext \/ status <> Normal CNext)
      by (destruct status as [u|e]; [destruct u|];first [now left|right;discriminate]).
    destruct Case as [->|Fail].
    2: { destruct (Failure Fail) as (answer & Eq & Why).
         assert (End : bound_path i plan rho own (after_range env ret d) F
           origin first (expression_cells Q d w s poly tag ys 0) status).
         { destruct status as [out|error]; [destruct out|];first [contradiction|exact Exit]. }
         destruct (no_store i plan rho own ret (local_stack n f v k K) origin first Q d w s poly
           tag ys 0 env status End Fail) as [c Path].
         rewrite Eq in Path.
         exact (failed_value_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
           i own origin first k K M n a ds limits G budget St slot gen cq gq xc xg rc rg
           f N w s v plan rho Q c answer Early Later (cache_time _ _ _ _ _ _ _ _ _ _ _ Path)
           Start Took Moved Level Path Why). }
    destruct (Done eq_refl) as (ix & U & full & t & D' & m' & vt' & B' & tree' & X' & mx' & xt' &
      C' & mc' & ct' & New & Good & Growth & Small & Event & Rows & Natural & Held & _ &
      Var & Table' & Low' & Div' & Cache' & Range).
    change (ys = [(ix,1%Z)]) in Rows. subst ys.
    destruct (Preserve Q Moved) as (Key' & _).
    destruct (NativeKernelLinearValueModel.single_shape _ _ _ One) as [Shape Zero].
    change ((fs,cf)::ms = [(parts,1%Z)]) in Shape. change (z = 0%Z) in Zero.
    injection Shape as E1 E2 E3. subst parts cf ms z.
    exact (finish_single i own origin first k K M n a ds limits G budget St x slot gen cq gq xc xg rc rg
      f N w s v term ty d poly tag extra plan rho Q U D' m' vt' B' tree' X' mx' xt' C' mc' ct' full 0 t fs ix
      Early Later (le_n _) Start Took Moved Bound New Account Good Growth OK Room Max VFit Key' Norm
      Missing Read eq_refl Event Natural Held Var Table' Low' Div' Cache' Range Exit).
  - replace (first_route poly d) with (Some (term_locations d 1 (List.length ms))) in Text
      by (unfold first_route;cbn [poly fst snd] in One |- *;now rewrite One).
    destruct (run_loop i origin first own F n a term ty f key d ret w s poly
      ds limits G budget St slot gen cq gq A method part xc xg rc rg
      (List.length ms) base es tau last L (S (S d)) body 0 0 [] St fs cf [] v
      D m vt B tree X mx xt C mc ct (placed (table_object Leaf) temp) 0 Leaf
      Ow Fit Below Current Account Initial Read Poly eq_refl eq_refl Ty Away OK
      (VarL _ _ _ _ _ Vars) Table Low (eq_trans DivL Div) Link (RangeL _ _ _ _ _ Ranges)
      Header Empty First Through Here Text)
      as [Pending|(Q & Moved & Bound & Level & plan & rho & tag & ys & status & Exit & Failure & Done)].
    { right. apply Resume. unfold factor_position. rewrite One. exact Pending. }
    left.
    assert (Case : status = Normal CNext \/ status <> Normal CNext)
      by (destruct status as [u|e]; [destruct u|];first [now left|right;discriminate]).
    destruct Case as [->|Fail].
    2: { destruct (Failure Fail) as (answer & Eq & Why).
         destruct (failed_terms i plan rho own ret (local_stack n f v k K) origin first Q d w s poly
           tag ys 0 env (Nat.eqb w 0) status Exit Fail) as [c Path].
         rewrite Eq in Path.
         exact (failed_value_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
           i own origin first k K M n a ds limits G budget St slot gen cq gq xc xg rc rg
           f N w s v plan rho Q c answer Early Later (cache_time _ _ _ _ _ _ _ _ _ _ _ Path)
           Start Took Moved Level Path Why). }
    destruct (Done eq_refl) as (U & full & t & ts & D' & m' & vt' & B' & tree' & X' & mx' & xt' &
      C' & mc' & ct' & New & Good & Growth & Natural & Held & Gather & Var & Table' & Low' & Div' &
      Cache' & Range).
    destruct (Preserve Q Moved) as (Key' & Saved' & Ty').
    exact (finish_terms_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
      i own origin first k K M n a ds limits G budget St slot gen cq gq xc xg rc rg
      f N w s v term ty d poly tag ys extra plan rho Q U D' m' vt' B' tree' X' mx' xt' C' mc' ct'
      full 0 t ts Ow Fit Early Later (le_n _) Start Took Moved Bound New Account Good Growth
      Ty' Away OK Room Max VFit Key' Saved' Read Nonempty Poly One Natural Held Gather Var Table'
      Low' Div' Cache' Range Exit (fun _ _ Use => Use x Norm Missing)).
Qed.

Corollary value_progress : forall i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra,
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St -> accounted St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  variable_link a M D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  value_result_with (NativeKernelLinearMembers.value_good ds limits G St x w s)
    i own origin first k K M n a ds limits G r St slot gen cq gq xc xg rc rg \/
  value_waiting i origin first own k K M n a term ty ds limits G r St x w s
    slot gen cq gq A method part xc xg rc rg.
Proof.
  intros * Ow Fit At Start Account Input Apart Size TypeAt Away OK Vars Table Low Div Cache Ranges Room Max.
  exact (value_progress_width i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra
    Ow Fit At Start Account Input Apart Size TypeAt Away (NativeKernelLinearValues.int_ty_ok_width w s OK)
    Vars Table Low Div Cache Ranges Room Max).
Qed.
