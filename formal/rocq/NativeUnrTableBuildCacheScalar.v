(* The helper calls for literal and machine-width constants run on
   the same read and expression objects as the following cache store. *)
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
Module Monomial := NativeUnrTableBuildMonomials.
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

Lemma failed_scalar : forall i sigma own h cmd K M c d w s poly tag rs ret k t x,
  let F := expression_stack d K in let L := expression_cells M d w s poly tag rs 0 in
  let origin := (sigma,Running cmd F (State L c)) in
  let first := at_host i sigma own h cmd F in
  helper_reply i sigma own h cmd F L c k t (Thrown x) ->
  exists tau, cache_path i (turn (actual i)) own origin first tau ret K M t (Thrown x).
Proof.
  intros * (tau & last & es & events & Path & Cost & Run & Here & Price).
  exists tau.
  assert (Paid : charged (actual i) (Thrown x : ending control) (requests es))
    by (intros y Eq Bad;injection Eq as <-;exact (Price x eq_refl Bad)).
  refine (cache_retire i (turn (actual i)) own origin first tau ret K M t (Thrown x)
    es events last F ret L Path (same_cost _ _ _ (eq_sym Cost))
    (causes_transfer _ _ (eq_sym Cost) _) Paid _ Run Here _).
  - now rewrite <-Cost.
  - apply pass_drop. apply pass_drop. apply resting.
Qed.

Definition literal_update i a M N ds limits G r St cq gq w s v x result :=
  (exists err, result = Thrown err /\ NativeCxxLogic.only_allocation err /\ N = M) \/
  (exists full t' answer, result = saved_return [] x answer /\
    cache_record i a M N ds limits G r St w s v [] x cq gq t' full Leaf answer /\
    (forall y, answer = Normal y -> LinearConsistency.described St w s v (Linear.enone x) ->
      NativeKernelLinear.builder_at N a ds limits G r
        (Linear.with_value St w s v (Linear.enone x)))).

Theorem literal_saved : forall i sigma own h K M a term ty n f key ret d w s v z c
    ds limits G r St extra B m (op part : nat) cq gq t,
  let env := prepared_env a term ty n f key in let x := Semantics.twrap w s z in
  let code := expression_body env ret d in let F := expression_stack d K in
  let P := expression_cells M d w s ([],z) 0 [] 0 in
  let origin := (sigma,Running code F (State P c)) in
  let first := at_host i sigma own h code F in
  owed i -> fit (environment i) -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> fits_wide z ->
  NativeUnrTablePathCoverage.cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  NativeKernelTrees.term_fits v -> fetch M (at_cell key) = Some (enc_typed w s v) ->
  NativeUnrTableValueLookup.cache_link a M B m cq gq t -> client_at i first origin ->
  exists policy tau N nextc result,
    NativeUnrTableTurns.outside c nextc (turn (actual i)) policy /\ c <= nextc /\
    cache_path i policy own origin first tau ret K N nextc result /\
    NativeKernelLinearMembers.moved a M N /\
    literal_update i a M N ds limits G r St cq gq w s v x result.
Proof.
  intros i sigma own h K M a term ty n f key ret d w s v z c
    ds limits G r St extra B m op part cq gq t env x code F P origin first
    Ow Fit Below Builder Ty OK Wide Room Bound VF Key Link At.
  destruct (literal_invoked i sigma own h M c a term ty n f key d F w s z ret ds limits G r St
    Ow Fit Below Builder Ty OK Wide At) as (nextc & rv & Later & Good & Run).
  destruct rv as [reply|err].
  2: { destruct (failed_scalar i sigma own h code K M c d w s ([],z) 0 [] ret
         (literal_store env ret d) nextc err Run) as [tau Failed].
       exists (turn (actual i)),tau,M,nextc,(Thrown err).
       split; [intros j _;reflexivity|]. split; [lia|]. split; [exact Failed|].
       split; [exact (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder)|].
       left. exists err. exact (conj eq_refl (conj Good eq_refl)). }
  change (reply = RVal (V_wide x)) in Good. subst reply.
  pose proof (NativeKernelLinearSteps.twrap_wide w s z OK Wide) as FitX.
  destruct Run as (tau & held & es & events & Path & Cost & Through & Ready & Paid).
  assert (Terms : holds_terms [] Leaf []) by (repeat constructor).
  assert (Low : NativeCxxLogic.below 0 []) by (intros addr cl Get;discriminate Get).
  set (L := expression_cells M d w s ([],z) 0 [] x).
  destruct (response_progress i origin es (turn (actual i)) tau own held
     (literal_store env ret d) F P nextc (Normal (RVal (V_wide x)))
     (fun _ => after_read env ret d) F (State L nextc) (Normal (RVal VUnit)) []
     Through Ready (literal_stored (actual i) M n a term ty f key d F w s z x nextc ret FitX))
    as (qs & fs & last & No & Free & Walk & Step & Here).
  pose proof (physical_join _ _ _ _ _ Path (physical_client _ _ _ Walk)) as Joined.
  assert (Same : requests (events ++ fs) = requests (es ++ qs))
    by (unfold requests in *;now rewrite !flat_map_app,Cost,No,Free).
  destruct (store_after_read i (turn (actual i)) tau own last K M a term ty n f key ret d w s v
    ([],z) 0 [] x nextc ds limits G r St extra [] 0 Leaf B m op part cq gq t
    Below Builder Room Bound (conj (NativeKernelLinearConstraints.type_width w s OK) VF)
    Key Terms Low Link Here)
    as (full & policy & final & N & endc & answer & t' & Out & Time & Suffix & Update).
  exists policy,final,N,endc,(saved_return [] x answer).
  split; [intros j Gap;apply Out;lia|]. split; [lia|]. split.
  - exact (before_copy i (turn (actual i)) tau own last (after_read env ret d) F L nextc
      policy origin first final ret K N endc (saved_return [] x answer)
      (es ++ qs) (events ++ fs) Joined Same Step Out Suffix).
  - split; [exact (proj1 (proj1 Update))|]. right. exists full,t',answer.
    split; [reflexivity|]. split; [exact Update|].
    intros y -> Desc. destruct Update as (_ & _ & _ & _ & _ & Model).
    apply Model; [repeat constructor|exact Desc|exact OK|exact FitX].
Qed.

Theorem centered_saved : forall i sigma own h K M a term ty n f key d w s poly g rs c ret
    ds limits G r St D cq_terms donor v e extra B m (op part : nat) cq gq t,
  let env := prepared_env a term ty n f key in
  let cont := Monomial.after_range env ret d in let z := Linear.centered w (snd poly) in
  let cmd := Monomial.after_terms env ret d false CNext in let F := expression_stack d K in
  let P := expression_cells M d w s poly g rs 0 in
  let first := at_host i sigma own h cmd F in
  let origin := (sigma,Running cmd F (State P c)) in
  owed i -> fit (environment i) -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ok w = true -> fits_wide (snd poly) ->
  natural_table T_terms D cq_terms 0 donor (map fst rs) -> rows donor = enc_terms rs -> rows_fit rs ->
  every (fun x => fst x < index St) rs -> fetch M (at_cell f) = Some (norm_value v) ->
  NativeKernelTrees.term_fits v -> expr_equiv rs z e ->
  NativeUnrTablePathCoverage.cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  fetch M (at_cell key) = Some (enc_typed w s v) ->
  NativeUnrTableValueLookup.cache_link a M B m cq gq t -> client_at i first origin ->
  exists policy tau N nextc result,
    NativeUnrTableTurns.outside c nextc (turn (actual i)) policy /\ c <= nextc /\
    cache_path i policy own origin first tau ret K N nextc result /\
    NativeKernelLinearMembers.moved a M N /\
    finite_update i a M N ds limits G r St cq gq w s v e rs z cq_terms result.
Proof.
  intros i sigma own h K M a term ty n f key d w s poly g rs c ret
    ds limits G r St D cq_terms donor v e extra B m op part cq gq t
    env cont z cmd F P first origin
    Ow Fit Below Model Ty Other Width Wide Table Rows Size Small Norm VF Expr Room Bound Key Link At.
  assert (OK : Syntax.int_ty_ok w s = true) by (unfold Syntax.int_ty_ok;now rewrite Width).
  assert (Fresh : S d < c).
  { refine (running_below _ _ _ _ _ _ _ _ At (S d) (Cell g (enc_expression rs 0)) _).
    exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _). }
  destruct (centered_invoked i sigma own h M c a term ty n f key d F w s poly g rs cont
    ds limits G r St Ow Fit Below Model Ty OK Wide At) as (nextc & rv & Later & Good & Run).
  destruct rv as [reply|err].
  2: { destruct (failed_scalar i sigma own h cmd K M c d w s poly g rs ret
         (finite_store env d cont) nextc err Run) as [tau Failed].
       exists (turn (actual i)),tau,M,nextc,(Thrown err).
       split; [intros j _;reflexivity|]. split; [lia|]. split; [exact Failed|].
       split; [exact (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Model)|].
       left. split; [discriminate|]. split; [left;exact I|]. split; [now left|].
       pose proof (held_table _ _ _ _ _ _ Table Rows Size) as Held.
       exists D,donor,(map fst rs),rs. split; [exact Table|]. split; [exact Held|].
       intro pending. exact (NativeUnrTableSubtractRelease.release_result _ _ _ _ _ _ _ Table Held). }
  change (reply = RVal (V_wide z)) in Good. subst reply.
  pose proof (NativeKernelLinearSteps.centered_wide w s (snd poly) OK Wide) as FitZ.
  destruct Run as (tau & last & es & events & Path & Cost & Through & Ready & Paid).
  destruct (finite_saved i (turn (actual i)) tau own last K M a term ty n f key d w s poly g rs
    nextc ret z ds limits G r St D cq_terms donor v e extra B m op part cq gq t
    Below ltac:(lia) Model Ty Other Width FitZ Table Rows Size Small Norm VF Expr Room Bound Key Link Ready)
    as (policy & final & N & endc & answer & Out & Time & Suffix & Update).
  exists policy,final,N,endc,answer.
  split; [intros j Gap;apply Out;lia|]. split; [lia|]. split; [|exact Update].
  exact (before_copy i (turn (actual i)) tau own last (finite_store env d cont (RVal (V_wide z)))
    F P nextc policy origin first final ret K N endc answer es events
    Path (eq_sym Cost) Through Out Suffix).
Qed.
