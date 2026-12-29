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
  NativeCxxOrderBridge NativeKernelCheckRefinement Normalize NativeUnrBufferStack.
From CppL Require Import NativeUnrTablePathBorrow NativeUnrTablePathCoverage NativeUnrTablePathState.
From CppL Require Import NativeUnrTablePathProduct NativeUnrTableRegistrationReads NativeUnrTableRegistrationRange.
From CppL Require NativeUnrTablePathValue NativeKernelLinearVariable NativeKernelLinearLevels NativeKernelLinearSteps
  NativeKernelLinearValueModel NativeKernelLinearConversion.
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTablePathOutcome NativeUnrTableBuildPrefixExit
  NativeUnrTablePathSelector NativeUnrTablePathQuotient NativeUnrTablePathConvertReturn.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

From CppL Require Import NativeUnrTableBuildInduction NativeUnrTableBuildOperand NativeUnrTableBuildPrefix
  NativeUnrTableBuildResumeValue NativeUnrTableBuildConvertReturn NativeUnrTableBuildLinks
  NativeUnrTableVariableRejoin NativeUnrTableVariableInvocation NativeUnrTableVariableResult
  NativeUnrTableVariableUnwind NativeUnrTablePathRanges NativeUnrTableValueLookup
  NativeUnrTableBuildCacheRestore NativeUnrTablePathDuplicate NativeUnrTablePathRemainder
  NativeUnrTablePathDivisionReturn NativeUnrTablePathQuotientExit.
Local Abbreviation depth L := (S (max_term_depth L)).
From CppL Require Import NativeUnrTableBuildRemainderInsert NativeUnrTableBuildDividend
  NativeUnrTableBuildRunFinish NativeUnrTableBuildRunValue NativeUnrTableBuildRemainder NativeUnrTableBuildQuotient NativeUnrTablePathConvertScope
  NativeUnrTableBuildDivide NativeUnrTableBuildVectorCall NativeUnrTableBuildVector
  NativeUnrTableVariableReturn NativeUnrTableVariableLayout NativeUnrTablePathConverted
  NativeUnrTablePathConvertText NativeUnrTablePathRemainderText NativeUnrTablePathWrapPush
  NativeUnrTablePathSingleton NativeUnrBufferReview.
From CppL Require NativeUnrBufferClosures NativeUnrBufferActive LinearConsistency NativeKernelLinearDivisionModel.
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).

Local Abbreviation dividend_heap N d f ix iy :=
  (quotient_store (quotient_store N d (V_index ix)) f (V_index iy)).
Local Abbreviation dividend_stack n d f k K :=
  (Automatic f :: Automatic d :: quotient_stack n k K).
From CppL Require Import NativeUnrTableBuildRead NativeUnrTableBuildReturn NativeUnrTableBuildDivisor.
From CppL Require Import NativeUnrTableBuildLiteral.
From CppL Require Semantics.
From CppL Require Import NativeUnrTableBuildEmpty.
From CppL Require Import NativeUnrTableBuildWrapTools.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.



Local Abbreviation work_heap N d f ix iy b rs z s l ptr :=
  (literal_store (rest_terms b (dividend_heap N d f ix iy) (enc_expression rs z) s iy) l ptr).
Local Abbreviation work_stack n d f b l k K :=
  (Automatic l :: remainder_stack b (dividend_stack n d f k K)).

Lemma retained_links : forall a L N slot gen cq gq xc xg rc rg,
  NativeUnrTableBuildCacheRestore.retained a L N -> builder_links a L slot gen cq gq xc xg rc rg ->
  builder_links a N slot gen cq gq xc xg rc rg.
Proof.
  intros * (CX & CR & CV & _ & CD)
    (D & m & vt & B & tree & X & mx & xt & C & mc & ct & Vars & Table & Low & Read & Cache & Range).
  exists D,m,vt,B,tree,X,mx,xt,C,mc,ct.
  split; [exact (CV _ _ _ _ _ Vars)|]. split; [exact Table|]. split; [exact Low|].
  split; [exact (eq_trans CD Read)|].
  exact (conj (CX _ _ _ _ _ Cache) (CR _ _ _ _ _ Range)).
Qed.

(* On this suffix there are no recursive variable or value calls. The
   two remaining branches use the same local expressions and Builder. *)
Definition finish_bounds i own a ds limits G slot gen cq gq xc xg rc rg :=
  forall r sigma h k K M n p op w s x y St done N d f b ix iy rs z known rest ptr q
    T plan history picks entry,
    let c := division_entry a p k in let site := (sigma,Running c K (State M n)) in
    let first := at_host i sigma own h c K in let l := literal_clock b in
    let W := work_heap N d f ix iy b rs z s l ptr in let F := work_stack n d f b l k K in
    let reached cmd stack state := let final := at_host i picks own entry cmd stack in
      let target := (picks,Running cmd stack state) in
      copy_walk (actual i) first history final /\
      through_call i site (table_reply i plan) history target /\ client_at i final target in
    client_at i first site -> NativeKernelLinear.builder_at M a ds limits G (S r) St ->
    fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
    (op = Syntax.OQuot \/ op = Syntax.ORem) -> resumes i site n done ->
    division_code known rest -> kept_input a p n w s x y N ->
    a <> d -> d < f -> a < f -> f < b -> l < q -> ix <> iy -> fits_index ix -> fits_index iy ->
    received_terms rs z ->
    (exists full tr, natural_table T_terms full 0 0 tr [iy] /\
       rows tr = [(V_index iy,V_wide 1)] /\ cells tr = [1]) ->
    NativeKernelLinear.builder_at W a ds limits G r T -> builder_links a W slot gen cq gq xc xg rc rg ->
    ((exists tail v, known = known_code tail /\ fits_wide v /\ small_value v = false /\
       reached (checked_wide a p n d f b l q rest tail) (Automatic q :: F)
         (State (divisor_store W q v) (S (S q)))) \/
     (exists vs u, received_terms vs u /\
       reached (Begin (operand_box true (enc_expression vs u)) (divisor_tail a p n d f b l rest))
         F (State W q))) ->
    exists head middle, copy_walk (actual i) first head middle /\
      returned_with i site (middle,head) own k K a r
        (division_evidence a M ds limits G St w s x y r slot gen cq gq xc xg rc rg).

Theorem remainder_from_bounds : forall i own a ds limits G slot gen cq gq A method part xc xg rc rg,
  owed i -> fit (environment i) ->
  finish_bounds i own a ds limits G slot gen cq gq xc xg rc rg ->
  finish_remainder i own a ds limits G slot gen cq gq A method part xc xg rc rg.
Proof.
  intros * Ow Fit Finish r sigma h k K M n p op w s x y St extra done c site first
    At Builder Prim Ops Account Spare Max Resume IH
    (Missing & plan & head & picks & entry & N & d & ix & text & U & R & f & iy & b & rs & z &
      Site & Prefix & Run & Seen & Apart & Early & Older & Old & Below & Kept & (tag & Read) &
      Ne & FitX & FitY & Quot & Rem & (orig & Post) & Terms).
  destruct (divisor_site _ Site) as (known & rest & ->).
  change (division_code known rest) in Site.
  set (L := dividend_heap N d f ix iy).
  set (v := enc_expression rs z). set (l := literal_clock b).
  set (F := work_stack n d f b l k K).
  destruct (received_expression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Post)
    as (Dividend & T & Built & Ready & Growth & Links).
  pose proof (divisor_room ds limits G St w s x y U ix R iy T extra Account Spare Quot Rem Growth) as Room.
  pose proof Kept as (Low & (H & Shape) & Away & _ & OK & Key).
  destruct (guard_divisor i site first plan head picks own entry k K a p n d f b L iy v known rest
    ds limits G r T w s tag x y slot gen cq gq xc xg rc rg extra A method part
    Ow Fit Prefix Run Seen Below ltac:(lia) Read Away Key Built Ready Links Room Max IH)
    as [(addr & num & es & held & Eq & Get & Walk & Call & Here)|
        (ptr & ret & clock & policy & es & tau & held & Y & q & result & Different & Before &
          Callback & Walk & Call & Here & StateAt)].
  - set (P := rest_terms b L v s iy). set (W := literal_store P l (Some addr)).
    destruct (known_site _ _ Site) as (tail & ->).
    assert (Wide : fits_wide num).
    { pose proof Key as (_ & _ & _ & _ & Size & _). rewrite Eq in Size. exact (proj2 Size). }
    assert (Model : NativeKernelLinear.builder_at W a ds limits G r T).
    { unfold W,literal_store,P,rest_terms,sign_heap,operand_store,l,literal_clock.
      do 4 (apply builder_above;[|lia]). exact Built. }
    destruct (enter_literal (actual i) a p n d f b l P F addr (S (S l)) tail rest)
      as (ret & Callback & Text).
    destruct (literal_invocation i site first plan es picks own held ret F a p n d f b l P addr (S (S l))
      tail rest ds limits G r T w s num Ow Fit Walk Call Here Model Get OK Wide Text)
      as (chosen & hist & tau & saved & j & result & Later & Good & Path & Through & End).
    pose proof (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Built) as Level.
    unfold NativeKernelLinear.level_at,quotient_store in Level.
    do 2 rewrite NativeCxxLogic.fetch_there in Level by (cbn [root];lia). rewrite Shape in Level.
    destruct result as [out|err].
    2: { exists hist,(response_point (actual i) tau own saved ret F (Thrown err) 0).
         split; [exact Path|].
         refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
           slot gen cq gq xc xg rc rg _ hist chosen tau saved H j (Thrown err) ret F W j (Thrown err) []
           Ow Fit At Builder Prim Away Ops OK Key (follow_here _ _) Through End Low Level _ ltac:(discriminate)).
         unfold W,P,L. rewrite Shape. do 6 apply pass_drop. apply resting. }
    set (val := Semantics.twrap w s num).
    change (out = RVal (V_wide val)) in Good. subst out.
    pose proof (NativeKernelLinearSteps.twrap_wide w s num OK Wide) as Range.
    pose proof (check_literal (actual i) a p n d f b l j rest tail (quotient_stack n k K)
      N ix iy v s addr val Range) as Check.
    destruct (small_value val) eqn:Small.
    + exists hist,(response_point (actual i) tau own saved ret F (Normal (RVal (V_wide val))) 0).
      split; [exact Path|].
      refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
        slot gen cq gq xc xg rc rg _ hist chosen tau saved H (S (S j)) (Normal (accepted VUnit))
        ret F W j (Normal (RVal (V_wide val))) [] Ow Fit At Builder Prim Away Ops OK Key
        (follow_here _ _) Through End Low Level _ _).
      * cbn [snd ends]. rewrite (Callback val Range),<- Shape. exact Check.
      * intro. rewrite <- Shape. eapply retained_links; [|exact Links].
        apply retain_fields. all: unfold quotient_store;
          do 2 rewrite NativeCxxLogic.fetch_there by (change (root _) with a;lia);reflexivity.
    + set (cmd := checked_wide a p n d f b l j rest tail).
      set (next := Begin (V_wide val) (divisor_body a p n d f b l rest (SSeq small_divisor tail))).
      change (copy_walk (actual i) first hist (at_host i tau own saved (ret (RVal (V_wide val))) F)) in Path.
      change (through_call i site (table_reply i chosen) hist
        (tau,Running (ret (RVal (V_wide val))) F (State W j))) in Through.
      change (client_at i (at_host i tau own saved (ret (RVal (V_wide val))) F)
        (tau,Running (ret (RVal (V_wide val))) F (State W j))) in End.
      rewrite (Callback val Range) in Path,Through,End.
      destruct (client_progress i site hist chosen tau own saved next F W j (fun _ => cmd)
        (Automatic j :: F) (State (divisor_store W j val) (S (S j))) (Normal (RVal VUnit)) []
        Through End Check) as (more & events & last & Free & Paid & Step & Course & Final).
      refine (Finish r sigma h k K M n p op w s x y St done N d f b ix iy rs z (known_code tail) rest
        (Some addr) j T chosen (hist ++ more) tau last At Builder Prim Ops Resume Site Kept
        Apart Early Older Old ltac:(lia) Ne FitX FitY Dividend Terms Model _ _).
      * eapply retained_links; [|exact Links].
        unfold literal_store,rest_terms,sign_heap,operand_store,literal_clock. apply retain_fields.
        all: do 4 rewrite NativeCxxLogic.fetch_there by (change (root _) with a;lia);reflexivity.
      * left. exists tail,val. split; [reflexivity|]. split; [exact Range|]. split; [exact Small|].
        split; [|exact (conj Course Final)]. eapply copy_join; [exact Path|].
        apply followed_copy. exists events. exact (conj (physical_client _ _ _ Step) (eq_trans Paid (eq_sym Free))).
  - set (P := rest_terms b L v s iy). set (W := literal_store P l ptr).
    destruct (divisor_checked_site _ _ Site) as (tail & ->).
    pose proof StateAt as (Time & (cl & Changed) & Level & Outcome).
    subst Y.
    set (N' := update a cl N). set (L' := dividend_heap N' d f ix iy).
    set (W' := literal_store (rest_terms b L' v s iy) l ptr).
    assert (Update : update a cl W = W').
    { unfold W,W',literal_store,P,rest_terms,sign_heap,operand_store,L,L',N',quotient_store,l,literal_clock.
      do 6 rewrite NativeUnrTableTree.update_cons_ne by lia. reflexivity. }
    change (NativeKernelLinear.level_at (update a cl W) a r) in Level.
    rewrite Update in Level.
    unfold W,P,l in Update. rewrite Update in StateAt,Call,Here.
    pose proof (repeated_input _ _ _ _ _ _ _ _ _ Kept (ex_intro _ cl eq_refl)) as Input.
    pose proof Input as (_ & (Base & New) & _).
    unfold NativeKernelLinear.level_at,W',literal_store,rest_terms,sign_heap,operand_store,l,literal_clock,
      L',quotient_store,N' in Level.
    do 6 rewrite NativeCxxLogic.fetch_there in Level by (cbn [root];lia).
    rewrite New in Level.
    destruct result as [out|err].
    2: { exists es,(response_point (actual i) tau own held ret F (Thrown err) 0).
         split; [exact Walk|].
         refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
           slot gen cq gq xc xg rc rg _ es policy tau held Base q (Thrown err) ret F W' q (Thrown err) []
           Ow Fit At Builder Prim Away Ops OK Key (follow_here _ _) Call Here Low Level _ ltac:(discriminate)).
         unfold W',L',N'. rewrite New. do 6 apply pass_drop. apply resting. }
    destruct Outcome as [(err & -> & Core)|[(err & Bad)|Good]]; [|discriminate|].
    { set (bad := RVal (operand_box false err)).
      exists es,(response_point (actual i) tau own held ret F (Normal bad) 0).
      split; [exact Walk|].
      refine (guard_response i sigma own h k K M n a p ds limits G r St w s op x y
        slot gen cq gq xc xg rc rg _ es policy tau held Base (rejection_clock q err)
        (rejected_type (actual i) q err) ret F W' q (Normal bad) (rejection_cost q err)
        Ow Fit At Builder Prim Away Ops OK Key (follow_here _ _) Call Here Low Level _
        (fun V => False_rect _ (rejected_guard _ _ _ V))).
      cbn [snd ends]. unfold bad,operand_box,W',L',N'. rewrite (Callback false err),New.
      exact (divisor_rejected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Core). }
    destruct Good as (vs & u & full & dc & fresh & S3 & vars & m' & vt' & B & tr & X & mx' & xt' &
      C' & mc' & ct' & Good & _).
    injection Good as ->.
    destruct (received_expression _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ StateAt)
      as (Value & T' & Model & _ & _ & Live).
    set (e := enc_expression vs u).
    change (copy_walk (actual i) first es (at_host i tau own held (ret (RVal (operand_box true e))) F)) in Walk.
    change (through_call i site (table_reply i policy) es
      (tau,Running (ret (RVal (operand_box true e))) F (State W' q))) in Call.
    change (client_at i (at_host i tau own held (ret (RVal (operand_box true e))) F)
      (tau,Running (ret (RVal (operand_box true e))) F (State W' q))) in Here.
    unfold operand_box in Walk,Call,Here. rewrite (Callback true e) in Walk,Call,Here.
    refine (Finish r sigma h k K M n p op w s x y St done N' d f b ix iy rs z known (SSeq divisor_checked tail)
      ptr q T' policy es tau held At Builder Prim Ops Resume Site Input
      Apart Early Older Old ltac:(unfold literal_clock in *;lia) Ne FitX FitY Dividend Terms Model Live _).
    right. exists vs,u. exact (conj Value (conj Walk (conj Call Here))).
Qed.

Theorem value_to_bounds : forall i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree (A : NativeCxxValue.state) (method part : nat) X mx xc xg xt C mc rc rg ct extra,
  let cmd := builder_value a term ty k in
  let origin := (sigma,Running cmd K (State M n)) in
  let first := at_host i sigma own h cmd K in
  finish_bounds i own a ds limits G slot gen cq gq xc xg rc rg ->
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St -> accounted St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  variable_link a M D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch M (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  complete_value i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg.
Proof.
  intros i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra cmd origin first Finish Ow Fit.
  exact (value_after_dividend i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra
    (remainder_from_bounds i own a ds limits G slot gen cq gq A method part xc xg rc rg Ow Fit Finish)
    Ow Fit).
Qed.
