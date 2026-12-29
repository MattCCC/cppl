(* The same value call and table decision drive lookup, scalar publication,
   and the first actual monomial in a nonempty polynomial. *)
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

From CppL Require NativeKernelLinearValueModel.

Definition waiting_terms i own origin first k K M n a term ty ds limits G r St x w s B m cq gq t :=
  exists budget N f v poly d policy tau es events last,
    let key := key_cell v f in let L := local_heap a N n f w s v in
    let cmd := expression_body (prepared_env a term ty n f key) (prepared_exit n) d in
    let F := expression_stack d (local_stack n f v k K) in
    let target := (tau,Running cmd F (State (expression_cells L d w s poly 0 [] 0) (S (S d)))) in
    let dest := at_host i tau own last cmd F in
    r = S budget /\ took_level a M r N /\ a < n /\ S (S n) <= f /\ S key < d /\
    NativeKernelTrees.term_fits v /\ v = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x /\
    Linear.find_value (Linear.svalues St) w s v = None /\
    Syntax.int_ty_ok w s = true /\ poly = Normalize.read w s v /\ fst poly <> [] /\
    NativeKernelLinear.polynomial_fits w s poly /\ NativeCxxLogic.below d L /\
    retained a M L /\ NativeKernelLinear.builder_at L a ds limits G budget St /\
    cache_link a L B m cq gq t /\ fetch L (at_cell key) = Some (enc_typed w s v) /\
    fetch L (at_cell f) = Some (norm_value v) /\ fetch L ty = Some (type_value w s) /\
    physical_path first events dest /\ requests events = requests es /\
    through_call i origin (table_reply i policy) es target /\ client_at i dest target.

(* A return exposes the expression's own ordered table. Its cache entry
   and the copy in the caller can have different physical locations. *)
Definition value_closed i own origin first k K M n a ds limits G r St x w s cq gq :=
  exists policy tau R c result,
    value_replied i policy own origin first tau k K R c result /\
    n <= c /\ NativeKernelLinearMembers.moved a M R /\ NativeKernelLinear.level_at R a r /\
    (early_value result \/ (exists e, result = Thrown e) \/
      exists rs z full dc fresh U X mx xt,
        result = Normal (successful rs z) /\ natural_table T_terms full dc 0 fresh (map fst rs) /\
        rows fresh = enc_terms rs /\ rows_fit rs /\ fits_wide z /\
        NativeKernelLinearMembers.value_good ds limits G St x w s (enc_expression rs z) U /\
        NativeKernelLinear.builder_at R a ds limits G r U /\
        (NativeUnrTablePathCoverage.accounted St -> NativeUnrTablePathCoverage.accounted U) /\
        NativeUnrTablePathCoverage.value_growth 1 St U /\ cache_link a R X mx cq gq xt /\
        (forall B m slot gen t, variable_link a M B m slot gen t -> variable_link a R B m slot gen t) /\
        (forall B m slot gen t, range_link a M B m slot gen t -> range_link a R B m slot gen t) /\
        fetch R (divisions_field a) = fetch M (divisions_field a)).

Theorem value_open_width : forall i sigma own h k K M n a term ty ds limits G r St x w s
    B m (op part : nat) cq gq t extra,
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  cache_link a M B m cq gq t ->
  NativeUnrTablePathCoverage.cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  value_closed i own origin first k K M n a ds limits G r St x w s cq gq \/
  waiting_terms i own origin first k K M n a term ty ds limits G r St x w s B m cq gq t.
Proof.
  intros i sigma own h k K M n a term ty ds limits G r St x w s B m op part cq gq t extra
    cmd origin first Ow Fit At Builder Read Apart Size TypeAt Other Width Link Room Bound.
  destruct (lookup_operand_width i (turn (actual i)) sigma own h k K M n a term ty ds limits G r St x w s
    (State [] 0) B m op part cq gq t At Builder Read Apart Size TypeAt Other Width Link)
    as [Hit|Miss].
  - destruct Hit as (policy & es & tau & d & result & last & Later & Run & End & Price &
      (prefix & tail & site & point & fs & -> & _ & _ & _ & Cost & before & Paid & Physical) & Done).
    assert (Same : requests (before ++ fs) = requests (prefix ++ tail))
      by (unfold requests in *;now rewrite !flat_map_app,Paid,Cost).
    left. exists policy,tau,M,d,result. split.
    + exists (prefix ++ tail),(before ++ fs),last.
      split; [exact (Physical Ow Fit eq_refl)|]. split; [exact (same_cost _ _ _ Same)|].
      split; [exact (causes_transfer _ _ Same _)|].
      split; [exact Price|]. split; [now rewrite Same|exact (conj Run End)].
    + split; [exact Later|]. split; [exact (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder)|].
      split; [exact (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Builder)|].
      destruct Done as [Fail|[Raised|(rs & z & full & dc & fresh & Eq & Table & Rows & Sizes & Wide & Value)]].
      * now left.
      * now right;left.
      * right;right. exists rs,z,full,dc,fresh,St,B,m,t.
        split; [exact Eq|]. split; [exact Table|]. split; [exact Rows|]. split; [exact Sizes|].
        split; [exact Wide|]. split; [exact Value|]. split; [exact Builder|]. split; [auto|].
        split; [exact (proj2 (NativeUnrTablePathCoverage.growth_same 1 St))|].
        split; [exact Link|]. split; [auto|]. split; [auto|reflexivity].
  - destruct Miss as (budget & N & f & v & d & plan & tau & point & fs & es & last & prefix & site &
      -> & Took & Later & KeyBound & VFit & Norm & Missing & _ & _ & _ & Cost & (before & Paid & Physical) &
      Run & End & Current & Linked & Key & Normalized).
    set (key := key_cell v f) in *.
    set (L := local_heap a N n f w s v) in *.
    set (F := local_stack n f v k K) in *.
    pose proof (Physical Ow Fit eq_refl) as Walk.
    assert (Price : requests (before ++ fs) = requests (prefix ++ es))
      by (unfold requests in *;now rewrite !flat_map_app,Paid,Cost).
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
    pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) as Early.
    change (a < n) in Early.
    assert (Last : f < key) by (unfold key,key_cell,after;destruct (owns_storage _);lia).
    assert (TyNow : fetch L ty = Some (type_value w s)).
    { pose proof (NativeCxxLogic.fetch_root _ _ _ _ TypeAt Below) as Low.
      unfold L,prepared_memory,norm_memory,frame_at;cbn [born memory next].
      rewrite !NativeCxxLogic.fetch_there by (fold key;lia).
      unfold fetch. cbn [took_level] in Took.
      rewrite (NativeCxxHeapLogic.assign_other _ _ _ _ _ Took Other). exact TypeAt. }
    pose proof (retain_next a M N L (retain_fuel a M N (V_index budget) Took)
      (proj2 (close_local a n f w s v N Early Later))) as Keep.
    destruct (miss_branches i tau own last L d a term ty n f key F v w s ds limits G budget St
      extra B m op part cq gq t Ow Fit Current Normalized VFit TyNow
      Width Room Bound Key Linked End)
      as [Bad|(OK & Items & Branches)].
    + destruct Bad as (final & c & answer & Time & Fail & Cache).
      destruct (join_cache i plan tau own last (value_miss a term ty n f key) F L d
        (turn (actual i)) origin first final (prepared_exit n) F L c (cache_answer answer)
        (prefix ++ es) (before ++ fs) Walk Price Run Cache) as [policy Path].
      destruct (cache_to_caller i policy own origin first final k K a M n N L budget f c w s v
        answer ds limits G St Early Later Builder Took
        (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Current)
        (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Current) Path)
        as (R & Replied & Moved & Level & _).
      left. exists policy,final,R,c,answer. split; [exact Replied|].
      split; [lia|]. exact (conj Moved (conj Level (or_introl Fail))).
    + destruct (Normalize.read w s v) as [[|mono ms] z] eqn:Poly.
      2: { destruct Branches as (b & next_policy & ns & events & final & Time & Low & Rest & Same & Through & Here).
           destruct (NativeUnrTablePathRepeat.join_choices _ _ _ _ _ _ _ _ Run Through
             ltac:(intros [Lost|Lost];discriminate)) as [policy Joined].
           right. exists budget,N,f,v,(mono::ms,z),b,policy,next_policy,((prefix ++ es) ++ ns),
             ((before ++ fs) ++ events),final.
           split; [reflexivity|]. split; [exact Took|]. split; [exact Early|]. split; [exact Later|].
           split; [lia|]. split; [exact VFit|]. split; [exact Norm|]. split; [exact Missing|]. split; [exact OK|].
           split; [symmetry;exact Poly|]. split; [discriminate|]. split; [exact Items|].
           split; [exact Low|]. split; [exact Keep|]. split; [exact Current|]. split; [exact Linked|].
           split; [exact Key|]. split; [exact Normalized|]. split; [exact TyNow|].
           split; [exact (physical_join _ _ _ _ _ Walk Rest)|].
           split; [|exact (conj Joined Here)]. unfold requests in *.
           now rewrite (flat_map_app _ (before ++ fs) events), (flat_map_app _ (prefix ++ es) ns), Price, Same. }
      destruct Branches as (base & final & Q & c & status & Time & Cache & Change & Update).
      destruct (join_cache i plan tau own last (value_miss a term ty n f key) F L d
        base origin first final (prepared_exit n) F Q c status (prefix ++ es) (before ++ fs)
        Walk Price Run Cache) as [policy Path].
      assert (Saved : exists answer, status = cache_answer answer /\
        NativeKernelLinear.level_at Q a budget /\
        (early_value answer \/ (exists e, answer = Thrown e) \/
          exists full fresh,
            answer = Normal (successful [] (Semantics.twrap w s z)) /\
            natural_table T_terms (placed (table_object Leaf) full) (next (blocks full)) 0 Leaf [] /\
            saved_frame a L Q /\
            cache_link a Q (memory (blocks full)) (next (blocks full)) cq gq fresh /\
            NativeKernelLinear.builder_at Q a ds limits G budget
              (Linear.with_value St w s v (Linear.enone (Semantics.twrap w s z))))).
      { destruct Update as [(err & -> & Alloc & ->)|(full & fresh & answer & -> & Record & Store)].
        - exists (Thrown err). split; [reflexivity|].
          split; [exact (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Current)|].
          left. exact Alloc.
        - destruct Record as (Frame & Saved & _ & Return).
          assert (Level : NativeKernelLinear.level_at Q a budget).
          { refine (NativeCxxLogic.fetch_member Q (NativeCxxValue.member (at_cell a) F_fuel_)
              F_remaining_ (enc_fuel budget) _ _ eq_refl).
            rewrite (proj2 Frame F_fuel_ ltac:(now right;right;right;left)).
            exact (proj1 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Current)). }
          destruct answer as [out|err].
          + exists (Normal (successful [] (Semantics.twrap w s z))).
            split; [reflexivity|]. split; [exact Level|]. right;right.
            exists full,fresh. split; [reflexivity|]. split; [exact (proj1 Return)|].
            split; [exact Frame|]. split; [exact Saved|]. apply (Store out eq_refl).
            split; [constructor|]. rewrite Poly. reflexivity.
          + exists (Thrown err). split; [reflexivity|]. split; [exact Level|].
            right;left. now exists err. }
      destruct Saved as (answer & -> & Level & Outcome).
      destruct (cache_to_caller i policy own origin first final k K a M n N Q budget f c w s v
        answer ds limits G St Early Later Builder Took Change Level Path)
        as (R & Replied & Moved & Raised & (CacheR & RangeR & VarR & _ & DivR) & Restore).
      left. exists policy,final,R,c,answer. split; [exact Replied|].
      split; [lia|]. split; [exact Moved|]. split; [exact Raised|].
      destruct Outcome as [Fail|[ThrownAt|(full & fresh & Eq & Table & Frame & SavedLink & Model)]].
      * now left.
      * now right;left.
      * right;right.
        set (z' := Semantics.twrap w s z).
        exists [],z',(placed (table_object Leaf) full),(next (blocks full)),Leaf,
          (Linear.with_value St w s v (Linear.enone z')),(memory (blocks full)),(next (blocks full)),fresh.
        split; [exact Eq|]. split; [exact Table|]. split; [reflexivity|]. split; [constructor|].
        split; [exact (NativeKernelLinearSteps.twrap_wide w s z OK
          (NativeKernelLinearSteps.residue_wide _ _ _ OK (proj1 (proj2 Items))))|].
        split.
        { split; [exact OK|]. exists [],z', (Linear.enone z').
          split; [reflexivity|]. split; [split; [constructor|split; [constructor|reflexivity]]|].
          split; [constructor|]. split.
          - exact (NativeKernelLinearSteps.twrap_wide w s z OK
              (NativeKernelLinearSteps.residue_wide _ _ _ OK (proj1 (proj2 Items)))).
          - exists 1. intros [|l] Depth; [lia|].
            exact (NativeKernelLinearValueModel.value_constant_model _ _ _ _ _ _ _ _ _
              Norm Missing l z Poly). }
        split; [exact (Restore _ Model)|].
        split.
        { intros [Cons Accounts]. split; [apply LinearConsistency.consistent_value; [exact Cons|]|exact Accounts].
          split; [constructor|]. rewrite Poly. reflexivity. }
        split; [exact (proj2 (NativeUnrTablePathCoverage.value_stored St St w s v (Linear.enone z')
          (NativeUnrTablePathCoverage.growth_same 0 St)))|].
        split; [exact (CacheR _ _ _ _ _ SavedLink)|].
        destruct Keep as (_ & RangeL & VarL & _ & DivL).
        split.
        { intros D b slot gen tree Token. apply VarR.
          unfold variable_link,vars. rewrite (proj2 Frame F_variables_ ltac:(now left)).
          exact (VarL _ _ _ _ _ Token). }
        split.
        { intros D b slot gen tree Token. apply RangeR.
          unfold range_link,ranges. rewrite (proj2 Frame F_ranges_ ltac:(now right;left)).
          exact (RangeL _ _ _ _ _ Token). }
        exact (eq_trans DivR (eq_trans (proj2 Frame F_divisions_ ltac:(now right;right;left)) DivL)).
Qed.

Corollary value_open : forall i sigma own h k K M n a term ty ds limits G r St x w s
    B m (op part : nat) cq gq t extra,
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  cache_link a M B m cq gq t ->
  NativeUnrTablePathCoverage.cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  value_closed i own origin first k K M n a ds limits G r St x w s cq gq \/
  waiting_terms i own origin first k K M n a term ty ds limits G r St x w s B m cq gq t.
Proof.
  intros i sigma own h k K M n a term ty ds limits G r St x w s B m op part cq gq t extra
    cmd origin first Ow Fit At Builder Read Apart Size TypeAt Other OK Link Room Bound.
  exact (value_open_width i sigma own h k K M n a term ty ds limits G r St x w s
    B m op part cq gq t extra Ow Fit At Builder Read Apart Size TypeAt Other
    (NativeKernelLinearValues.int_ty_ok_width w s OK) Link Room Bound).
Qed.
