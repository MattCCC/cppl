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

From CppL Require Import NativeUnrTableBuildRunFactor NativeUnrTableBuildCacheOpen NativeUnrTablePathState NativeUnrTableBuildMonomials
  NativeUnrTableBuildFactorResult NativeUnrTableBuildFactorResponse
  NativeUnrTableVariableInvocation NativeUnrTableVariableResult NativeUnrTablePathBorrow
  NativeUnrTablePathCoverage NativeUnrTablePathReturn NativeUnrTablePathGuard.
From CppL Require NativeKernelLinearValueModel NativeUnrTablePathValue.
Module P := NativeUnrTablePathValue.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).

(* The induction counts the unvisited monomials. Each iteration starts
   from the previous callback, with its table roots and its actual picks. *)
Theorem run_loop : forall i origin first own K n a term ty f key d ret w s poly
    ds limits G budget prior slot gen cq gq A method part xc xg rc rg
    remaining base prefix sigma h M c cmd j g rs St fs cf ts v
    D m vt B tree X mx xt C mc ct R tc donor,
  let route := Some (term_locations d (S j) remaining) in
  let N := expression_cells M d w s poly g rs 0 in
  let env := prepared_env a term ty n f key in
  let p := P.item_at d 0 j in let k := factor_callback env ret d w j route in
  let b := P.entry_clock route c in let call := borrow_call a ty (factor_slot p) k in
  let site := (sigma,Running cmd K (State N c)) in let point := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G budget St -> accounted prior ->
  progress_at ds limits G prior w s (fst poly) j St ts rs ->
  poly = Normalize.read w s v -> NativeKernelLinear.polynomial_fits w s poly ->
  List.length (fst poly) = S j + remaining -> nth_error (fst poly) j = Some (fs,cf) ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  variable_link a M D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  natural_table T_terms R tc 0 donor (map fst rs) -> holds_terms (memory (blocks R)) donor rs ->
  followed first prefix point -> through_call i origin (table_reply i base) prefix site ->
  client_at i point site ->
  passage (actual i) [] (Running cmd K (State N c)) (Running call K (State N b)) ->
  recursive_factor i origin first own K n a term ty f key d ret w s poly ds limits G budget prior
    slot gen cq gq A method part xc xg rc rg M
    (fun pos _ turn _ => j <= pos /\ exists left,
       List.length (fst poly) = S pos + left /\ turn = Some (term_locations d (S pos) left)) \/
  (exists Q, NativeKernelLinearMembers.moved a M Q /\ NativeCxxLogic.below d Q /\
    NativeKernelLinear.level_at Q a budget /\
    exists policy tau tag ys status,
      bound_path i policy tau own (after_terms env ret d (Nat.eqb w 0)) K
        origin first (expression_cells Q d w s poly tag ys 0) status /\
      (status <> Normal CNext -> exists answer, status = cache_answer answer /\
        (early_value answer \/ exists e, answer = Thrown e)) /\
      (status = Normal CNext ->
        exists U full t ts' D' m' vt' B' tree' X' mx' xt' C' mc' ct',
          NativeKernelLinear.builder_at Q a ds limits G budget U /\
          accounted U /\ value_growth 0 prior U /\
          natural_table T_terms full tc 0 t (map fst ys) /\ holds_terms (memory (blocks full)) t ys /\
          progress_at ds limits G prior w s (fst poly) (List.length (fst poly)) U ts' ys /\
          variable_link a Q D' m' slot gen vt' /\ table_in (memory B') cq gq tree' /\
          NativeCxxLogic.below (next B') (memory B') /\
          fetch Q (divisions_field a) = Some (map_value T_divisions (rows tree')) /\
          cache_link a Q X' mx' xc xg xt' /\ range_link a Q C' mc' rc rg ct')).
Proof.
  intros i origin first own K n a term ty f key d ret w s poly
    ds limits G budget prior slot gen cq gq A method part xc xg rc rg.
  fix IH 1.
  intros remaining base prefix sigma h M c cmd j g rs St fs cf ts v
    D m vt B tree X mx xt C mc ct R tc donor route N env p k b call site point
    Ow Fit Below Builder Account Past Read Poly Count Pos Ty Away OK Vars Table Low Div
    Cache Ranges Natural Held Prior Run At Text.
  destruct (run_factor i origin first own K n a term ty f key d ret w s poly
    ds limits G budget prior slot gen cq gq A method part xc xg rc rg
    base prefix sigma h M c cmd j g rs route St fs cf ts v
    D m vt B tree X mx xt C mc ct R tc donor
    Ow Fit Below Builder Account Past Read Poly Pos Ty Away OK Vars Table Low Div Cache Ranges
    Natural Held Prior Run At Text)
    as [Pending|(Q & Moved & Bound & Level & policy & tau & tag & ys & status & Exit & Bad & Done)].
  { left. destruct Pending as (u & pre & rho & last & L & b' & pos & tag & ys & turn' & V &
      parts & coef & terms & C' & t & dt & Change & (-> & _ & -> & _) & Rest).
    exists u,pre,rho,last,L,b',j,tag,ys,route,V,parts,coef,terms,C',t,dt.
    split; [exact Change|]. split; [split; [lia|exists remaining;now split]|exact Rest]. }
  assert (Case : status = Normal CNext \/ status <> Normal CNext)
    by (destruct status as [u|e]; [destruct u|];first [now left|right;discriminate]).
  destruct Case as [->|Fail].
  2: { right. exists Q. split; [exact Moved|]. split; [exact Bound|]. split; [exact Level|].
       exists policy,tau,tag,ys,status. split; [|exact (conj Bad (fun Eq => False_rect _ (Fail Eq)))].
       destruct status as [u|e]; [destruct u|];first [contradiction|exact Exit]. }
  destruct (Done eq_refl) as (ix & U & full & t & D' & m' & vt' & B' & tree' & X' & mx' & xt' &
    C' & mc' & ct' & New & Good & Total & Small & Event & Rows & Header & Kept & Progress & More).
  set (ts' := ts ++ [(ix,Linear.centered w cf)]) in *.
  change (ys = insert_at (NativeKernelLinear.below_count ix rs) (ix,Linear.centered w cf) rs) in Rows.
  rewrite <- Rows in Progress.
  destruct remaining as [|rest].
  - right. exists Q. split; [exact Moved|]. split; [exact Bound|]. split; [exact Level|].
    exists policy,tau,tag,ys,(Normal CNext). split; [exact Exit|]. split; [exact Bad|].
    intros _. exists U,full,t,ts',D',m',vt',B',tree',X',mx',xt',C',mc',ct'.
    split; [exact New|]. split; [exact Good|]. split; [exact Total|].
    split; [exact Header|]. split; [exact Kept|]. split; [now rewrite Count,Nat.add_0_r|exact More].
  - destruct More as (Vars' & Table' & Low' & Div' & Cache' & Ranges').
    destruct (nth_error (fst poly) (S j)) as [[fs' cf']|] eqn:Pos'.
    2: { apply nth_error_None in Pos'. lia. }
    assert (Ty' : fetch Q ty = Some (type_value w s)).
    { destruct (NativeKernelLinearMembers.builder_cell ds limits G M a budget St Builder) as [old Look].
      destruct Moved as [cl ->]. exact (NativeKernelLinearMembers.away_update a cl old M Look ty _ Away Ty). }
    set (L := expression_cells Q d w s poly tag ys 0).
    destruct (expression_builder Q a d ds limits G budget U ty w s poly tag ys 0 Bound New Ty') as [Obj _].
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Obj) as [fields Get].
    assert (Item : lookup d L = Some (Cell 0 (P.read_object w s poly))).
    { unfold L,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
      apply NativeCxxHeapLogic.lookup_cons_eq. }
    destruct Exit as (clock & es & events & last & Walk & Price & Through & End & _).
    set (nextcmd := term_loop env ret d (Nat.eqb w 0) (S j) rest).
    pose proof (P.loop_variable_call (actual i) a ty term (at_cell (S n)) (at_cell f) (at_cell key)
      (at_cell d) (at_cell (S d)) (RClass 9%positive) (normalized_type (frame_env a term ty n))
      (polynomial_type env) subtract_kind None (term_step (Nat.eqb w 0)) (P.item_at d 0 (S j))
      (term_locations d (S (S j)) rest) (after_terms env ret d (Nat.eqb w 0)) K L clock fs' cf' fields
      Get (P.read_item _ _ _ _ _ _ _ _ Item Pos')) as Next.
    destruct (IH rest policy es tau last Q clock nextcmd (S j) tag ys U fs' cf' ts' v
      D' m' vt' B' tree' X' mx' xt' C' mc' ct' full tc t
      Ow Fit Bound New Account Progress Read Poly ltac:(lia) Pos' Ty' Away OK Vars' Table' Low' Div'
      Cache' Ranges' Header Kept (ex_intro _ events (conj Walk Price)) Through End Next)
      as [Pending|(Z & [cl Eq] & Rest)].
    + left. destruct Pending as (u & pre & rho & entry & V & b' & pos & ver & out & turn' & W &
        parts & coef & terms & C0 & t0 & dt & [cl ->] & [Order Place] & More).
      exists u,pre,rho,entry,(update a cl Q),b',pos,ver,out,turn',W,parts,coef,terms,C0,t0,dt.
      split; [now apply NativeKernelLinearMembers.moved_step|]. split; [split; [lia|exact Place]|exact More].
    + right. exists Z. split; [rewrite Eq;now apply NativeKernelLinearMembers.moved_step|exact Rest].
Qed.
