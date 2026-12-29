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

From CppL Require Import NativeUnrTableBuildRunLoop NativeUnrTableBuildRunFactor NativeUnrTableBuildCacheOpen NativeUnrTablePathState NativeUnrTableBuildMonomials
  NativeUnrTableBuildFactorResult NativeUnrTableBuildFactorResponse
  NativeUnrTableVariableInvocation NativeUnrTableVariableResult NativeUnrTablePathBorrow
  NativeUnrTablePathCoverage NativeUnrTablePathReturn NativeUnrTablePathGuard.
From CppL Require NativeKernelLinearValueModel NativeUnrTablePathValue.
Module P := NativeUnrTablePathValue.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).


(* The returned expression has its own nodes. All four Builder tables can
   have changed during the evaluation of a monomial. *)
Definition value_state (post : value -> Linear.state -> Prop) M n a ds limits G r prior slot gen cq gq xc xg rc rg R c result :=
    n <= c /\ NativeKernelLinearMembers.moved a M R /\ NativeKernelLinear.level_at R a r /\
    (early_value result \/ (exists e, result = Thrown e) \/
      exists rs z full dc fresh U D m vt B tree X mx xt C mc ct,
        result = Normal (successful rs z) /\ natural_table T_terms full dc 0 fresh (map fst rs) /\
        rows fresh = enc_terms rs /\ rows_fit rs /\ fits_wide z /\
        post (enc_expression rs z) U /\
        NativeKernelLinear.builder_at R a ds limits G r U /\ accounted U /\ value_growth 1 prior U /\
        variable_link a R D m slot gen vt /\ table_in (memory B) cq gq tree /\
        NativeCxxLogic.below (next B) (memory B) /\
        fetch R (divisions_field a) = Some (map_value T_divisions (rows tree)) /\
        cache_link a R X mx xc xg xt /\ range_link a R C mc rc rg ct).

Definition value_result_with (post : value -> Linear.state -> Prop) i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg :=
  exists policy tau R c result,
    value_replied i policy own origin first tau k K R c result /\
    value_state post M n a ds limits G r prior slot gen cq gq xc xg rc rg R c result.

Definition value_result := value_result_with (fun _ _ => True).

Lemma failed_value_with : forall post i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
    f N w s v policy tau Q c answer,
  a < n -> S (S n) <= f -> n <= c ->
  NativeKernelLinear.builder_at M a ds limits G (S r) prior ->
  took_level a M (S r) N ->
  NativeKernelLinearMembers.moved a (local_heap a N n f w s v) Q ->
  NativeKernelLinear.level_at Q a r ->
  cache_path i policy own origin first tau (prepared_exit n) (local_stack n f v k K)
    Q c (cache_answer answer) ->
  (early_value answer \/ exists e, answer = Thrown e) ->
  value_result_with post i own origin first k K M n a ds limits G (S r) prior slot gen cq gq xc xg rc rg.
Proof.
  intros * Low Later Time Start Took Moved Level Path Failure.
  destruct (cache_to_caller i policy own origin first tau k K a M n N Q r f c w s v
    answer ds limits G prior Low Later Start Took Moved Level Path)
    as (R & Replied & Change & Restored & _).
  exists policy,tau,R,c,answer. split; [exact Replied|]. split; [exact Time|].
  split; [exact Change|]. split; [exact Restored|]. destruct Failure; [now left|now right;left].
Qed.

Lemma failed_value : forall i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
    f N w s v policy tau Q c answer,
  a < n -> S (S n) <= f -> n <= c ->
  NativeKernelLinear.builder_at M a ds limits G (S r) prior ->
  took_level a M (S r) N ->
  NativeKernelLinearMembers.moved a (local_heap a N n f w s v) Q ->
  NativeKernelLinear.level_at Q a r ->
  cache_path i policy own origin first tau (prepared_exit n) (local_stack n f v k K)
    Q c (cache_answer answer) ->
  (early_value answer \/ exists e, answer = Thrown e) ->
  value_result i own origin first k K M n a ds limits G (S r) prior slot gen cq gq xc xg rc rg.
Proof.
  intros * Low Later Time Start Took Moved Level Path Failure.
  exact (failed_value_with (fun _ _ => True) i own origin first k K M n a ds limits G r prior slot gen
    cq gq xc xg rc rg f N w s v policy tau Q c answer Low Later Time Start Took Moved Level Path Failure).
Qed.

Lemma stored_value_with : forall (post : value -> Linear.state -> Prop) i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
    f N w s v policy tau H Q c rs z U D m vt B tree C mc ct xt full fresh answer e,
  a < n -> S (S n) <= f -> n <= c ->
  NativeKernelLinear.builder_at M a ds limits G (S r) prior ->
  took_level a M (S r) N ->
  NativeKernelLinearMembers.moved a (local_heap a N n f w s v) Q ->
  NativeKernelLinear.builder_at H a ds limits G r U ->
  accounted U -> value_growth 0 prior U -> fits_wide z ->
  LinearConsistency.described U w s v e ->
  variable_link a H D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch H (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  range_link a H C mc rc rg ct ->
  cache_path i policy own origin first tau (prepared_exit n) (local_stack n f v k K)
    Q c (saved_return rs z answer) ->
  cache_record i a H Q ds limits G r U w s v rs z xc xg xt full fresh answer ->
  (forall x, answer = Normal x ->
    NativeKernelLinear.builder_at Q a ds limits G r (Linear.with_value U w s v e)) ->
  (rows_fit rs -> post (enc_expression rs z) (Linear.with_value U w s v e)) ->
  value_result_with post i own origin first k K M n a ds limits G (S r) prior slot gen cq gq xc xg rc rg.
Proof.
  intros * Low Later Time Start Took Moved Current [Valid Accounts] Growth Wide Desc
    Vars Table Small Div Ranges Path (Frame & Saved & _ & Return) Built Meaning.
  assert (Level : NativeKernelLinear.level_at Q a r).
  { refine (NativeCxxLogic.fetch_member Q (NativeCxxValue.member (at_cell a) F_fuel_)
      F_remaining_ (enc_fuel r) _ _ eq_refl).
    rewrite (proj2 Frame F_fuel_ ltac:(now right;right;right;left)).
    exact (proj1 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Current)). }
  destruct answer as [out|err].
  2: { exact (failed_value_with post i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
         f N w s v policy tau Q c (Thrown err) Low Later Time Start Took Moved Level Path
         (or_intror (ex_intro _ err eq_refl))). }
  destruct (cache_to_caller i policy own origin first tau k K a M n N Q r f c w s v
    (Normal (successful rs z)) ds limits G prior Low Later Start Took Moved Level Path)
    as (R & Replied & Change & Restored & (CacheR & RangeR & VarR & _ & DivR) & Restore).
  exists policy,tau,R,c,(Normal (successful rs z)). split; [exact Replied|]. split; [exact Time|].
  split; [exact Change|]. split; [exact Restored|]. right;right.
  destruct Return as (Natural & (_ & _ & _ & Rows & Sizes & _) & _).
  exists rs,z,(placed (table_object fresh) full),(next (blocks full)),fresh,
    (Linear.with_value U w s v e),D,m,vt,B,tree,(memory (blocks full)),(next (blocks full)),xt,C,mc,ct.
  split; [reflexivity|]. split; [exact Natural|]. split; [exact Rows|]. split; [exact Sizes|].
  split; [exact Wide|]. split; [exact (Meaning Sizes)|]. split; [exact (Restore _ (Built out eq_refl))|].
  split; [split; [now apply LinearConsistency.consistent_value|exact Accounts]|].
  split.
  { unfold value_growth in *. cbn [Linear.with_value Linear.svalues Linear.svars].
    rewrite app_length. cbn [List.length]. lia. }
  split.
  { apply VarR. unfold variable_link,vars. rewrite (proj2 Frame F_variables_ ltac:(now left)). exact Vars. }
  split; [exact Table|]. split; [exact Small|].
  split; [exact (eq_trans DivR (eq_trans (proj2 Frame F_divisions_ ltac:(now right;right;left)) Div))|].
  split; [exact (CacheR _ _ _ _ _ Saved)|].
  apply RangeR. unfold range_link,ranges. rewrite (proj2 Frame F_ranges_ ltac:(now right;left)).
  exact Ranges.
Qed.

Lemma stored_value : forall i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
    f N w s v policy tau H Q c rs z U D m vt B tree C mc ct xt full fresh answer e,
  a < n -> S (S n) <= f -> n <= c ->
  NativeKernelLinear.builder_at M a ds limits G (S r) prior ->
  took_level a M (S r) N ->
  NativeKernelLinearMembers.moved a (local_heap a N n f w s v) Q ->
  NativeKernelLinear.builder_at H a ds limits G r U ->
  accounted U -> value_growth 0 prior U -> fits_wide z ->
  LinearConsistency.described U w s v e ->
  variable_link a H D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch H (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  range_link a H C mc rc rg ct ->
  cache_path i policy own origin first tau (prepared_exit n) (local_stack n f v k K)
    Q c (saved_return rs z answer) ->
  cache_record i a H Q ds limits G r U w s v rs z xc xg xt full fresh answer ->
  (forall x, answer = Normal x ->
    NativeKernelLinear.builder_at Q a ds limits G r (Linear.with_value U w s v e)) ->
  value_result i own origin first k K M n a ds limits G (S r) prior slot gen cq gq xc xg rc rg.
Proof.
  intros * Low Later Time Start Took Moved Current Account Growth Wide Desc
    Vars Table Small Div Ranges Path Record Built.
  exact (stored_value_with (fun _ _ => True) i own origin first k K M n a ds limits G r prior slot gen
    cq gq xc xg rc rg f N w s v policy tau H Q c rs z U D m vt B tree C mc ct xt full fresh answer e
    Low Later Time Start Took Moved Current Account Growth Wide Desc Vars Table Small Div Ranges
    Path Record Built (fun _ => I)).
Qed.

Lemma wrap_failure : forall result,
  result <> Normal CNext -> wrap_finished result ->
  exists answer, result = cache_answer answer /\ (early_value answer \/ exists e, answer = Thrown e).
Proof.
  assert (Diag : forall msg, early_value (Normal (diagnostic_value msg))).
  { intros msg. exists (NativeKernelSubtractDiagnostic.malformed msg).
    split; [reflexivity|]. exists 6%Z,msg. split; [lia|reflexivity]. }
  intros result Fail [Shape| ->].
  - destruct result as [out|e].
    + destruct out;first [contradiction|destruct Shape as (msg & -> & _)].
      exists (Normal (diagnostic_value msg)). split;[reflexivity|left;apply Diag].
    + exists (Thrown e). split; [reflexivity|right;now exists e].
  - exists (Normal (diagnostic_value NativeUnrTablePathMove.full_message)).
    split; [reflexivity|left;apply Diag].
Qed.

Theorem finish_terms_with : forall (post : value -> Linear.state -> Prop) i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
    f N w s v term ty d poly tag ys extra base sigma H U D m vt B tree X mx xt C mc ct R tc donor ts,
  let key := key_cell v f in let L := local_heap a N n f w s v in
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let F := local_stack n f v k K in
  owed i -> fit (environment i) -> a < n -> S (S n) <= f -> n <= count origin ->
  NativeKernelLinear.builder_at M a ds limits G (S r) prior ->
  took_level a M (S r) N ->
  NativeKernelLinearMembers.moved a L H -> NativeCxxLogic.below d H ->
  NativeKernelLinear.builder_at H a ds limits G r U ->
  accounted prior -> accounted U -> value_growth 0 prior U ->
  fetch H ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  cache_room extra prior -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  NativeKernelTrees.term_fits v -> fetch H (at_cell key) = Some (enc_typed w s v) ->
  fetch H (at_cell f) = Some (norm_value v) ->
  poly = Normalize.read w s v -> fst poly <> [] ->
  NativeKernelLinear.polynomial_fits w s poly -> Linear.single (fst poly) (snd poly) = None ->
  natural_table T_terms R tc 0 donor (map fst ys) -> holds_terms (memory (blocks R)) donor ys ->
  progress_at ds limits G prior w s (fst poly) (List.length (fst poly)) U ts ys ->
  variable_link a H D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch H (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a H X mx xc xg xt -> range_link a H C mc rc rg ct ->
  bound_path i base sigma own (after_terms env ret d (Nat.eqb w 0)) (expression_stack d F)
    origin first (expression_cells H d w s poly tag ys 0) (Normal CNext) ->
  (forall value S', (forall x, v = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x ->
    Linear.find_value (Linear.svalues prior) w s v = None ->
    NativeKernelLinearMembers.value_good ds limits G prior x w s value S') -> post value S') ->
  value_result_with post i own origin first k K M n a ds limits G (S r) prior slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Fit Low Later Time Start Took Moved Below Current Initial Account Growth
    Ty Away OK Room Max VF Key Norm Read Nonempty Poly Many Natural Held Gather
    Vars Table Small Div Cache Ranges Path Use.
  pose proof (NativeKernelLinearSteps.residue_wide _ _ _ OK (proj1 (proj2 Poly))) as Wide.
  pose proof (cache_after _ _ _ _ Room Growth) as Space. rewrite Nat.add_0_r in Space.
  pose proof (NativeKernelLinearValueModel.gathered_bound _ _ _ _ _ _ _ _ (proj1 Initial)
    _ _ _ _ Gather) as Bounded.
  destruct (NativeKernelLinearValueModel.gathered_keeps _ _ _ _ _ _ _ _ (proj1 Initial)
    _ _ _ _ Gather) as (Valid & _ & Found).
  pose proof (LinearConsistency.each_var_bounded _ _ _ _ _ Valid Found) as Indices.
  pose proof Gather as Complete.
  pose proof (eq_trans (eq_sym Read) (surjective_pairing poly)) as Polynomial.
  destruct Gather as (_ & Increasing & Perm & Sizes).
  set (e := Linear.mkE ts (Linear.centered w (snd poly))).
  assert (Same : expr_same ys (Linear.centered w (snd poly)) e)
    by (split; [exact Increasing|now split]).
  destruct Held as (_ & _ & _ & Rows & _).
  destruct (completed_terms i base sigma own F H a term ty n f key ret d w s v poly tag ys
    ds limits G r U R tc donor e extra X mx 0 0 xc xg xt origin first (Normal CNext) Path
    ltac:(intros _; split; [exact Ow|]; split; [exact Fit|];
      split; [exact Below|]; split; [exact Current|];
      split; [exact Ty|]; split; [exact Away|];
      split; [exact OK|]; split; [exact Wide|];
      split; [exact Natural|]; split; [exact Rows|];
      split; [exact Sizes|]; split; [exact Space|];
      split; [exact Max|]; split; [exact VF|];
      split; [exact Key|]; split; [exact Cache|];
      intros _; split; [exact Bounded|]; split; [exact Norm|];
      now apply NativeKernelLinearTranslation.same_equiv))
    as (policy & tau & Q & c & status & Later' & Exit & Step & Saved).
  apply (Nat.le_trans _ _ _ Time) in Later'.
  assert (Change : NativeKernelLinearMembers.moved a L Q).
  { destruct Step as [cell ->]. now apply NativeKernelLinearMembers.moved_step. }
  destruct (Nat.eqb w 0) eqn:Test.
  - destruct Saved as (full & t & fresh & answer & -> & Record).
    assert (Desc : LinearConsistency.described U w s v (Linear.mkE ts (snd poly))).
    { split; [exact Indices|]. rewrite <- Read. destruct (fst poly) as [|p ps]; [contradiction|].
      rewrite Many. left. now apply Nat.eqb_eq. }
    refine (stored_value_with post i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
      f N w s v policy tau H Q c ys (snd poly) U D m vt B tree C mc ct t full fresh answer _
      Low Later Later' Start Took Change Current Account Growth Wide Desc Vars Table Small Div Ranges
      Exit Record _ _).
    + intros x ->. destruct Record as (_ & _ & _ & _ & _ & Model).
      apply Model; [split; [exact Increasing|now split]|exact Desc|exact OK|exact Wide].
    + intros Size. apply Use. intros x Normalized Miss.
      destruct (NativeKernelLinearValueModel.gathered_exact _ _ _ _ _ _ _ _ (proj1 Initial)
        x v (snd poly) Normalized Miss Polynomial Nonempty Many U ts ys (proj1 (Nat.eqb_eq _ _) Test) Complete)
        as (Eq & _ & Event).
      split; [exact OK|]. exists ys,(snd poly),(Linear.mkE ts (snd poly)).
      exact (conj eq_refl (conj Eq (conj Size (conj Wide Event)))).
  - destruct Saved as [(Stop & End & Which & _)|
      (P' & full & fresh & t & answer & -> & Fields & Wrapped & Record & Store)].
    + destruct (wrap_failure status Stop End) as (answer & -> & Failure).
      refine (failed_value_with post i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
        f N w s v policy tau Q c answer Low Later Later' Start Took Change _ Exit Failure).
      destruct Which as [->|Published].
      * exact (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Current).
      * refine (NativeCxxLogic.fetch_member Q (NativeCxxValue.member (at_cell a) F_fuel_)
          F_remaining_ (enc_fuel r) _ _ eq_refl).
        rewrite (published_field a H Q F_fuel_ Published ltac:(now right;right;right;right;left)).
        exact (proj1 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Current)).
    + set (U' := wrapped_state U w s v e) in *.
      set (out := wrapped_expr e (index U) w) in *.
      assert (Tables : LinearConsistency.same_tables (with_wrap U w s v e) U')
        by apply LinearConsistency.bound_tables.
      destruct Tables as (SV & SM & SX & SD & SR).
      assert (Good : accounted U').
      { split.
        - refine (LinearConsistency.consistent_tables _ _
            (conj SV (conj SM (conj SX (conj SD SR)))) _).
          apply LinearConsistency.consistent_var, Valid.
        - unfold accounts_for. rewrite SM,SD. exact (proj2 Account). }
      assert (More : value_growth 0 prior U').
      { unfold value_growth in *. rewrite SX,SV. unfold with_wrap.
        cbn [Linear.svalues Linear.svars Linear.with_var]. rewrite app_length. cbn [List.length]. lia. }
      assert (Desc : LinearConsistency.described U' w s v out).
      { assert (New : nth_error (Linear.svars U') (index U) = Some (Linear.mkV Linear.RWrap w s v e)).
        { rewrite SV. unfold with_wrap. cbn [Linear.svars Linear.with_var].
          rewrite nth_error_app2,Nat.sub_diag by lia. reflexivity. }
        split.
        - unfold Linear.bounded,out,wrapped_expr,Linear.eplus,e. cbn [Linear.eterms].
          apply Forall_app. split.
          + eapply Forall_impl; [|exact Indices]. intros p Hp. rewrite SV. unfold with_wrap.
            cbn [Linear.svars Linear.with_var]. rewrite app_length. exact (Nat.lt_le_trans _ _ _ Hp (Nat.le_add_r _ _)).
          + repeat constructor. cbn [fst]. apply nth_error_Some. rewrite New. discriminate.
        - rewrite <- Read. destruct (fst poly) as [|p ps]; [contradiction|].
          rewrite Many. right. exists (index U),(- Semantics.modulus w)%Z,(Linear.mkV Linear.RWrap w s v e).
          split; [|exact (conj New eq_refl)]. unfold out,wrapped_expr,Linear.eplus. cbn [Linear.eterms].
          apply in_or_app. right. now left. }
      refine (stored_value_with post i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
        f N w s v policy tau P' Q c _ _ U' D m vt B tree C mc ct t full fresh answer out
        Low Later Later' Start Took Change Wrapped Good More
        (NativeKernelLinearSteps.centered_wide _ _ _ OK Wide) Desc _ Table Small _ _ Exit Record
        (fun x Eq => Store x Eq Same Desc) _).
      * unfold variable_link,vars. rewrite (published_field _ _ _ F_variables_ Fields ltac:(now right;left)).
        exact Vars.
      * unfold divisions_field. rewrite (published_field _ _ _ F_divisions_ Fields ltac:(now right;right;right;left)). exact Div.
      * unfold range_link,ranges. rewrite (published_field _ _ _ F_ranges_ Fields ltac:(now right;right;left)).
        exact Ranges.
      * intros Size. apply Use. intros x Normalized Miss.
        destruct (NativeKernelLinearValueModel.gathered_wrapped _ _ _ _ _ _ _ _ (proj1 Initial)
          x v (snd poly) Normalized Miss Polynomial Nonempty Many U ts ys e out U'
          (proj1 (Nat.eqb_neq _ _) Test) Complete eq_refl eq_refl eq_refl)
          as (_ & _ & Eq & _ & Event).
        split; [exact OK|]. exists (finite_rows ys (index U) w),(Linear.centered w (snd poly)),out.
        exact (conj eq_refl (conj Eq (conj Size
          (conj (NativeKernelLinearSteps.centered_wide _ _ _ OK Wide) Event)))).
Qed.

Theorem finish_terms : forall i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
    f N w s v term ty d poly tag ys extra base sigma H U D m vt B tree X mx xt C mc ct R tc donor ts,
  let key := key_cell v f in let L := local_heap a N n f w s v in
  let env := prepared_env a term ty n f key in let ret := prepared_exit n in
  let F := local_stack n f v k K in
  owed i -> fit (environment i) -> a < n -> S (S n) <= f -> count origin = n ->
  NativeKernelLinear.builder_at M a ds limits G (S r) prior ->
  took_level a M (S r) N ->
  NativeKernelLinearMembers.moved a L H -> NativeCxxLogic.below d H ->
  NativeKernelLinear.builder_at H a ds limits G r U ->
  accounted prior -> accounted U -> value_growth 0 prior U ->
  fetch H ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  cache_room extra prior -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  NativeKernelTrees.term_fits v -> fetch H (at_cell key) = Some (enc_typed w s v) ->
  fetch H (at_cell f) = Some (norm_value v) ->
  poly = Normalize.read w s v -> fst poly <> [] ->
  NativeKernelLinear.polynomial_fits w s poly -> Linear.single (fst poly) (snd poly) = None ->
  natural_table T_terms R tc 0 donor (map fst ys) -> holds_terms (memory (blocks R)) donor ys ->
  progress_at ds limits G prior w s (fst poly) (List.length (fst poly)) U ts ys ->
  variable_link a H D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch H (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a H X mx xc xg xt -> range_link a H C mc rc rg ct ->
  bound_path i base sigma own (after_terms env ret d (Nat.eqb w 0)) (expression_stack d F)
    origin first (expression_cells H d w s poly tag ys 0) (Normal CNext) ->
  value_result i own origin first k K M n a ds limits G (S r) prior slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Fit Low Later Time Start Took Moved Below Current Initial Account Growth
    Ty Away OK Room Max VF Key Norm Read Nonempty Poly Many Natural Held Gather
    Vars Table Small Div Cache Ranges Path.
  exact (finish_terms_with (fun _ _ => True) i own origin first k K M n a ds limits G r prior slot gen cq gq xc xg rc rg
    f N w s v term ty d poly tag ys extra base sigma H U D m vt B tree X mx xt C mc ct R tc donor ts
    Ow Fit Low Later ltac:(now rewrite Time) Start Took Moved Below Current Initial Account Growth Ty Away OK Room Max
    VF Key Norm Read Nonempty Poly Many Natural Held Gather Vars Table Small Div Cache Ranges Path
    (fun _ _ _ => I)).
Qed.
