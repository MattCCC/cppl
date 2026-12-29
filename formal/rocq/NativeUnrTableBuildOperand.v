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
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathConvertReturn.
From CppL Require Typing NativeUnrTableBuildReturn.
From CppL Require Import NativeUnrTablePathConvertText.
From CppL Require Import NativeUnrTablePathConvertValue NativeUnrTablePathSingleton.
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTablePathConverted NativeUnrTablePathConvertInsert
  NativeUnrTableSubtractText NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixExit
  NativeUnrTableBuildPrefixFlow NativeUnrTableBuildCacheRestore NativeUnrTableBuildRunFinish
  NativeUnrTableValueLookup NativeUnrTablePathRanges NativeUnrTableVariableResult
  NativeUnrTableVariableConversion NativeUnrTableValuesClient NativeUnrTablePathDuplicate
  NativeUnrTableVariableInvocation NativeUnrTablePathSelector NativeUnrTableBuildPrefixKey
  NativeUnrTableBuildConvertReturn NativeUnrTableVariableRejoin NativeUnrTableBuildRunValue NativeUnrTableBuildPoly NativeUnrTableBuildMonomials.
From CppL Require Import NativeUnrTableBuildLinks NativeUnrTableBuildRunFactor
  NativeUnrTableBuildFactorResult NativeUnrTableBuildFactorResponse.
Import BodySteps.
From CppL Require LinearConsistency NativeUnrTablePathConvertDispatch NativeUnrTablePathConvertEqual
  NativeUnrTablePathConvertTarget NativeUnrTablePathDivisionReturn.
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

Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation operand_complete i origin :=
  (fun plan es z => through_call i origin (table_reply i plan) es z).

(* Nested calls can copy disjoint expressions. Keep the actual order and
   the boundaries of each copy, including a refused request. *)
Definition copy_walk E p es q :=
  exists events, physical_path p events q /\
    (exists xs ys, es = List.concat xs /\ events = List.concat ys /\ Forall2 (copy_cost E) xs ys) /\
    forall e, caused E es e -> caused E events e.

Lemma copied : forall E p es events q,
  physical_path p events q -> copy_cost E es events ->
  (forall e, caused E es e -> caused E events e) ->
  copy_walk E p es q.
Proof.
  intros * Walk Cost Cause. exists events. split; [exact Walk|]. split; [|exact Cause].
  exists [es],[events]. cbn [List.concat]. rewrite !app_nil_r.
  split; [reflexivity|]. split; [reflexivity|]. constructor; [exact Cost|constructor].
Qed.

Lemma followed_copy : forall E p es q, followed p es q -> copy_walk E p es q.
Proof.
  intros * (events & Walk & Same).
  refine (copied _ _ _ _ _ Walk _ (causes_transfer _ _ Same E)).
  exists (requests es),[]. cbn [flat_map]. now rewrite !app_nil_r.
Qed.

Lemma copy_join : forall E p es q fs r,
  copy_walk E p es q -> copy_walk E q fs r -> copy_walk E p (es ++ fs) r.
Proof.
  intros * (left & Walk & (xs & ys & A & B & Before) & C) (right & Run & (us & vs & D & F & After) & G).
  exists (left ++ right). split; [eapply physical_join; eassumption|]. split.
  - exists (xs ++ us),(ys ++ vs). rewrite !concat_app,A,B,D,F.
    split; [reflexivity|]. split; [reflexivity|]. now apply Forall2_app.
  - intros e (c & j & ds & Used & Serve).
    apply in_app_or in Used. destruct Used as [Earlier|Later].
    + destruct (C e (ex_intro _ c (ex_intro _ j (ex_intro _ ds (conj Earlier Serve)))))
        as (l & a & ns & Present & Error).
      exists l,a,ns. split; [apply in_or_app;now left|exact Error].
    + destruct (G e (ex_intro _ c (ex_intro _ j (ex_intro _ ds (conj Later Serve)))))
        as (l & a & ns & Present & Error).
      exists l,a,ns. split; [apply in_or_app;now right|exact Error].
Qed.

Definition complete_value i own origin first k K M n a ds limits G r St x w s slot gen cq gq xc xg rc rg :=
  exists plan history tau held R c result,
    let target := (tau, ends k K (State R c) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    copy_walk (actual i) first history final /\
    through_call i origin (table_reply i plan) history target /\ client_at i final target /\
    charged (actual i) result (requests history) /\
    value_state (NativeKernelLinearMembers.value_good ds limits G St x w s)
      M n a ds limits G r St slot gen cq gq xc xg rc rg R c result.

Definition conversion_evidence a N ds limits G St x ix w sign fw fs r
    slot gen cq gq xc xg rc rg H y :=
  (exists err, y = rejected err /\ core_error err /\ NativeKernelLinearMembers.moved a N H) \/
  (exists v U L,
    NativeKernelLinearMembers.value_good ds limits G St x fw fs v U /\
    NativeKernelLinear.builder_at L a ds limits G r U /\
    builder_links a L slot gen cq gq xc xg rc rg /\
    if conversion_install w sign fw fs then installed_range a ds limits G r U ix fw fs rc rg else True).

(* Keep the callee's own copy requests and its allocator failures.  Only
   the prefix before entering the operand uses identical request lists. *)
Definition converted_answer i origin first own k K a N n ix r f fw fs p ret rest w sign
    ds limits G St x slot gen cq gq xc xg rc rg :=
  let F := reading_stack f (conversion_stack n k K) in
  exists plan history events tau held H d result,
    let R := read_heap a H n ix r f fw fs in
    let final := (tau, ends ret F (State R d) result) in
    let point := response_point (actual i) tau own held ret F result 0 in
    let stop := operand_exit i origin plan history tau own held ret F R d result k K a r in
    physical_path first events point /\ copy_cost (actual i) history events /\
    (forall e, caused (actual i) history e -> caused (actual i) events e) /\
    charged (actual i) result (requests history) /\ charged (actual i) result (requests events) /\
    through_call i origin (table_reply i plan) history final /\ client_at i point final /\
    S (S (S f)) <= d /\ NativeKernelLinearMembers.moved a (read_heap a N n ix r f fw fs) R /\
    NativeKernelLinear.level_at R a r /\
    returned_with i origin (point,history) own k K a r
      (conversion_evidence a N ds limits G St x ix w sign fw fs r slot gen cq gq xc xg rc rg) /\
    match result with
    | Normal y =>
        (exists rs z full dc fresh U D m vt B tree X mx xt C mc ct,
          y = successful rs z /\ natural_table T_terms full dc 0 fresh (map fst rs) /\
          rows fresh = enc_terms rs /\ rows_fit rs /\ fits_wide z /\
          NativeKernelLinearMembers.value_good ds limits G St x fw fs (enc_expression rs z) U /\
          NativeKernelLinear.builder_at R a ds limits G r U /\ accounted U /\ value_growth 1 St U /\
          variable_link a R D m slot gen vt /\ table_in (memory B) cq gq tree /\
          NativeCxxLogic.below (next B) (memory B) /\
          fetch R (divisions_field a) = Some (map_value T_divisions (rows tree)) /\
          cache_link a R X mx xc xg xt /\ range_link a R C mc rc rg ct /\
          exists expr, NativeUnrTablePathConvertEqual.operand_is (enc_expression rs z) expr /\
            NativeUnrTablePathConvertDispatch.filled_by (fun R => R) i origin plan history tau own held
              k K a H n ix r f fw fs d (enc_expression rs z) p rest w sign x expr
              ds limits G U (operand_complete i origin)) \/
        (exists err, y = RVal (operand_box false err) /\ core_error err /\
          stop (rejection_cost d err) (rejection_clock d err) (rejected_type (actual i) d err))
    | Thrown e => stop [] d (Thrown e)
    end.

Lemma returned_operand : forall i origin own k K a N n ix r f fw fs p ret rest w sign
    ds limits G St x slot gen cq gq xc xg rc rg plan history tau held H d result,
  let F := reading_stack f (conversion_stack (S n) k K) in
  let L := read_heap a N (S n) ix r f fw fs in
  let R := read_heap a H (S n) ix r f fw fs in
  let final := (tau, ends ret F (State R d) result) in
  let point := response_point (actual i) tau own held ret F result 0 in
  let stop := operand_exit i origin plan history tau own held ret F R d result k K a r in
  a < S n -> S n < f -> fits_index ix -> (Z.of_nat (S r) < 4294967296)%Z ->
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) ->
  NativeKernelTrees.term_fits x -> root p <> a -> Syntax.int_ty_ok w sign = true ->
  fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x]) ->
  NativeKernelLinear.builder_at L a ds limits G r St ->
  NativeCxxLogic.below (S (S (S f))) L ->
  operand_callback a (S n) p f (inspect_operand rest) ret ->
  through_call i origin (table_reply i plan) history final -> client_at i point final ->
  value_state (NativeKernelLinearMembers.value_good ds limits G St x fw fs)
    L (S (S (S f))) a ds limits G r St slot gen cq gq xc xg rc rg R d result ->
    returned_with i origin (point,history) own k K a r
      (conversion_evidence a N ds limits G St x ix w sign fw fs r slot gen cq gq xc xg rc rg) /\
    match result with
    | Normal y =>
        (exists rs z full dc fresh U D m vt B tree X mx xt C mc ct,
          y = successful rs z /\ natural_table T_terms full dc 0 fresh (map fst rs) /\
          rows fresh = enc_terms rs /\ rows_fit rs /\ fits_wide z /\
          NativeKernelLinearMembers.value_good ds limits G St x fw fs (enc_expression rs z) U /\
          NativeKernelLinear.builder_at R a ds limits G r U /\ accounted U /\ value_growth 1 St U /\
          variable_link a R D m slot gen vt /\ table_in (memory B) cq gq tree /\
          NativeCxxLogic.below (next B) (memory B) /\
          fetch R (divisions_field a) = Some (map_value T_divisions (rows tree)) /\
          cache_link a R X mx xc xg xt /\ range_link a R C mc rc rg ct /\
          exists expr, NativeUnrTablePathConvertEqual.operand_is (enc_expression rs z) expr /\
            NativeUnrTablePathConvertDispatch.filled_by (fun R => R) i origin plan history tau own held
              k K a H (S n) ix r f fw fs d (enc_expression rs z) p rest w sign x expr
              ds limits G U (operand_complete i origin)) \/
        (exists err, y = RVal (operand_box false err) /\ core_error err /\
          stop (rejection_cost d err) (rejection_clock d err) (rejected_type (actual i) d err))
    | Thrown e => stop [] d (Thrown e)
    end.
Proof.
  intros i origin own k K a N n ix r f fw fs p ret rest w sign ds limits G St x slot gen cq gq xc xg rc rg
    plan history tau held H d result F L R final point stop Low Fresh Size Small Decl Good Apart OK Prim
    Model Prior Callback Full Seen (Later & Moved & Level & Outcome).
  unfold final, R in Full. unfold point,final,R in Seen. unfold R in Moved,Level,Outcome.
  unfold stop,R,point.
  (* The caller receives the same copy or failure as the operand, and
     resumes at the same stack even when a wrap allocates more rows. *)
  lazymatch goal with |- _ /\ ?reply => assert (Reply : reply) end.
  { destruct result as [y|e].
    2: { refine (operand_ends i origin _ _ tau own held ret F _ d _ k K a r _ _ _ H (S n) ix f fw fs
           Low Fresh Level Small Full Seen _). apply resting. }
    destruct Outcome as [(err & -> & Valid)|[(e & Bad)|
      (rs & z & full & dc & fresh & U & D & m & vt & B & tree & X & mx & xt & C & mc & ct &
       Eq & Natural & Rows & Sizes & Wide & Value & Built & Account & Growth & Var & Table & Below &
       Div & Cache & Range)]].
    - right. exists err. split; [reflexivity|]. split; [exact Valid|].
      refine (operand_ends i origin _ _ tau own held ret F _ d _ k K a r _ _ _ H (S n) ix f fw fs
        Low Fresh Level Small Full Seen _).
      cbn [snd ends]. rewrite Callback. now apply reject_operand.
    - discriminate Bad.
    - injection Eq as ->. left.
      exists rs,z,full,dc,fresh,U,D,m,vt,B,tree,X,mx,xt,C,mc,ct.
      split; [reflexivity|]. split; [exact Natural|]. split; [exact Rows|]. split; [exact Sizes|].
      split; [exact Wide|]. split; [exact Value|]. split; [exact Built|]. split; [exact Account|].
      split; [exact Growth|]. split; [exact Var|]. split; [exact Table|]. split; [exact Below|].
      split; [exact Div|]. split; [exact Cache|]. split; [exact Range|].
      change (client_at i (at_host i tau own held (ret (successful rs z)) F)
        (tau,Running (ret (successful rs z)) F (State (read_heap a H (S n) ix r f fw fs) d))) in Seen.
      unfold successful in Full,Seen. cbn [ends] in Full.
      rewrite Callback in Full,Seen.
      pose proof Value as (Valid & rows & constant & expr & Repr & SameValue & FitRows & WideValue & l & Eval).
      assert (Operand : NativeUnrTablePathConvertEqual.operand_is (enc_expression rs z) expr).
      { exists rows,constant. exact (conj Repr (conj SameValue (conj FitRows WideValue))). }
    exists expr. split; [exact Operand|].
    assert (Older : root p < d)
      by exact (Nat.lt_le_trans _ _ _ (NativeCxxLogic.fetch_root _ _ _ _ Prim Prior) Later).
    destruct Moved as [tag Updated].
    destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Model)
      as (g & pc & pl & lv & hints & vt' & xt' & dt & rt & Look & _).
    assert (Read : fetch (read_heap a H (S n) ix r f fw fs) p =
      Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x])).
    { rewrite Updated. rewrite (NativeKernelLinearConstraints.fetch_update_away _ _ _ _ _ Look Apart).
      exact Prim. }
    refine (NativeUnrTablePathConvertDispatch.filled_under (fun R => R)
      i origin _ _ tau own held k K a H n ix r f fw fs d (enc_expression rs z) p rest w sign x expr
      ds limits G U (operand_complete i origin) Low Fresh ltac:(lia) Small Size Decl Operand OK Valid
      Read Older (fun _ _ _ Step _ => Step) _ _).
    2: { intros Prop' Next. apply Next. split; [exact Good|]. split; [exact Apart|].
         pose proof (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Model) as SF.
         destruct (proj1 (LinearConsistency.translation_keeps (signature_of ds) (body_of ds) G
           (S (max_term_depth limits)) l) _ _ _ _ _ _ (Eval l (le_n l)) ltac:(apply SF))
           as (_ & _ & Def & _). exact (proj1 Def). }
    exact (write_converted i origin _ _ tau own held k K a H n ix r f fw fs p rest d
      (enc_expression rs z) ds limits G U (operand_complete i origin) Low Fresh Size Small Full Seen Built
      (fun _ _ _ Step _ => Step)). }
  split; [|exact Reply].
  destruct result as [y|e].
  2: { eapply return_thrown; [exact (follow_here _ _)|exact Reply]. }
  destruct Reply as [(rs & z & full & dc & fresh & U & D & m & vt & B & tree & X & mx & xt & C & mc & ct &
     -> & Natural & Rows & Sizes & _ & Value & Built & _ & _ & Var & Table & Below & Div & Cache & Range & expr & _ & Fill)
     |(err & Bad & Valid & End)].
  - pose proof (return_filled i origin _ _ tau own held k K a H (S n) ix r f fw fs d (enc_expression rs z) p rest
      w sign x expr ds limits G U _ rs z full dc fresh C mc rc rg ct ltac:(lia) eq_refl
      (NativeUnrTablePathWrapDonor.copied_handoff _ _ _ _ _ _ z Natural Rows Sizes) Range Fill)
      as (base & trace & rho & last & L' & c & answer & Path & Through & At & Kept & Added).
    exists base,trace,rho,last,L',c,answer. split.
    { lazymatch goal with |- following _ _ ?dest =>
        change (following (at_host i tau own held (ret (successful rs z)) F,history) trace dest) end.
      unfold successful. rewrite Callback. exact Path. }
    split; [exact Through|]. split; [exact At|]. split; [exact Kept|].
    intros z' Eq. right. do 3 eexists. split; [exact Value|]. split; [exact Built|].
    split; [|exact (Added _ Eq)].
    exists D,m,vt,B,tree,X,mx,xt,C,mc,ct.
    exact (conj Var (conj Table (conj Below (conj Div (conj Cache Range))))).
  - subst y.
    assert (Base : NativeKernelLinearMembers.moved a N H).
    { destruct Moved as [cl Change]. exists cl.
      unfold L,read_heap,conversion_heap,after_types,typed_state,conversion_frame,frame_at in Change.
      cbn [tick born memory next] in Change.
      rewrite !NativeUnrTableTree.update_cons_ne in Change by lia. now injection Change. }
    set (reply := rejected_type (actual i) d err).
    set (tick := rejection_clock d err).
    destruct (operand_return (actual i) a H (S n) ix r f fw fs k K tick reply Low Fresh Level Small)
      as (J & [cl Change] & Restored & ReturnTo).
    assert (Text : passage (actual i) (rejection_cost d err)
      (Running (ret (RVal (operand_box false err))) F (State (read_heap a H (S n) ix r f fw fs) d))
      (ends k K (State J tick) reply)).
    { rewrite <- (app_nil_r (rejection_cost d err)).
      eapply passage_join; [|exact ReturnTo]. unfold operand_box. rewrite Callback. now apply reject_operand. }
    destruct (response_progress i origin _ _ tau own held ret F _ d _ k K (State J tick) reply _
      Full Seen Text) as (ns & path & saved & Cost & Paid' & Walk' & Run' & End').
    exists plan,(history ++ ns),tau,saved,J,tick,reply.
    split; [exact (extend_part _ _ _ _ _ _ (follow_here _ _) (physical_client _ _ _ Walk')
      (eq_trans Paid' (eq_sym Cost)))|].
    split; [exact Run'|]. split; [exact End'|]. split; [exact Restored|].
    intros out Eq. left. exists err. split.
    + unfold reply,rejected_type in Eq. destruct (owns_storage err);
        [destruct (serve (actual i) (S d) 0 (copy_needs err))|];
        first [discriminate Eq | now injection Eq as <-].
    + split; [exact Valid|]. rewrite Change. exact (NativeKernelLinearMembers.moved_step _ _ _ _ Base).
Qed.

Theorem operand_response : forall i origin first own k K a N n ix r f fw fs p ret rest w sign
    ds limits G St x slot gen cq gq xc xg rc rg sigma h arg plan head,
  let F := reading_stack f (conversion_stack (S n) k K) in
  let L := read_heap a N (S n) ix r f fw fs in
  let cmd := value_site a arg f ret in
  let site := (sigma,Running cmd F (State L (S (S (S f))))) in
  let start := at_host i sigma own h cmd F in
  a < S n -> S n < f -> fits_index ix -> (Z.of_nat (S r) < 4294967296)%Z ->
  kernel_function 448 =
    Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) ->
  NativeKernelTrees.term_fits x -> root p <> a -> Syntax.int_ty_ok w sign = true ->
  fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w sign [x]) ->
  NativeKernelLinear.builder_at L a ds limits G r St ->
  NativeCxxLogic.below (S (S (S f))) L ->
  operand_callback a (S n) p f (inspect_operand rest) ret ->
  followed first head start -> through_call i origin (table_reply i plan) head site ->
  value_result_with (NativeKernelLinearMembers.value_good ds limits G St x fw fs)
    i own site start ret F L (S (S (S f))) a ds limits G r St slot gen cq gq xc xg rc rg ->
  converted_answer i origin first own k K a N (S n) ix r f fw fs p ret rest w sign
    ds limits G St x slot gen cq gq xc xg rc rg.
Proof.
  intros * Low Fresh Size Small Decl Good Apart OK Prim Model Prior Callback (before & Walk & Same) Prefix
    (policy & tau & R & d & result & (es & events & held & Physical & Price & Causal &
      Charge & Paid & Run & Seen) & Later & Moved & Level & Outcome).
  destruct (operand_update a N (S n) ix r f fw fs R Low Fresh Moved) as (H & ->).
  pose proof (join_same _ _ _ _ _ _ _ _ Prefix Run
    ltac:(destruct result;intros [Lost|Lost];discriminate)) as Full.
  exists (combine_turns site plan policy),(head ++ es),(before ++ events),tau,held,H,d,result.
  split; [exact (physical_join _ _ _ _ _ Walk Physical)|].
  split.
  { destruct Price as (common & copies & Src & Dst).
    exists (requests head ++ common),copies.
    unfold requests in Same,Src,Dst |- *.
    split.
    - rewrite (flat_map_app _ head es),Src. apply app_assoc.
    - rewrite (flat_map_app _ before events),Same,Dst. apply app_assoc. }
  split.
  { intros e (c & j & ns & Present & Error).
    apply in_app_or in Present. destruct Present as [Earlier|Inside].
    - destruct (causes_transfer before head Same (actual i) e
        (ex_intro _ c (ex_intro _ j (ex_intro _ ns (conj Earlier Error)))))
        as (l & b & asks & Hit & Fail).
      exists l,b,asks. split; [apply in_or_app;now left|exact Fail].
    - destruct (Causal e (ex_intro _ c (ex_intro _ j (ex_intro _ ns (conj Inside Error)))))
        as (l & b & asks & Hit & Fail).
      exists l,b,asks. split; [apply in_or_app;now right|exact Fail]. }
  split; [now apply NativeUnrTableSubtractResult.paid_tail|].
  split; [now apply NativeUnrTableSubtractResult.paid_tail|].
  split; [exact Full|]. split; [exact Seen|]. split; [exact Later|]. split; [exact Moved|].
  split; [exact Level|].
  exact (returned_operand i origin own k K a N n ix r f fw fs p ret rest w sign ds limits G St x
    slot gen cq gq xc xg rc rg _ _ tau held H d result Low Fresh Size Small Decl Good Apart OK Prim
    Model Prior Callback Full Seen (conj Later (conj Moved (conj Level Outcome)))).
Qed.

(* Both the original call and its continuation keep the concrete operand
   heap.  The recursive factor is the same one as in the outer value. *)
Definition operand_run i origin first own M n a ix p w s x k K r
    slot gen cq gq A method j xc xg rc rg ds limits G St :=
  exists N f fw fs rest ret sigma h arg plan head,
    let L := read_heap a N (S n) ix r f fw fs in
    let F := reading_stack f (conversion_stack (S n) k K) in
    let cmd := value_site a arg f ret in
    let site := (sigma,Running cmd F (State L (S (S (S f))))) in
    let start := at_host i sigma own h cmd F in
    took_level a M (S r) N /\ a < S n /\ S n < f /\
    kernel_function 448 = Some (conversion_method type_of_call (inspect_source (inspect_operand rest))) /\
    operand_callback a (S n) p f (inspect_operand rest) ret /\
    NativeKernelTrees.term_fits x /\ root p <> a /\
    Typing.type_of (signature_of ds) G x = Some (Syntax.TInt fw fs) /\
    NativeKernelLinear.builder_at L a ds limits G r St /\
    fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) /\
    followed first head start /\ through_call i origin (table_reply i plan) head site /\
    client_at i start site /\
    (converted_answer i origin first own k K a N (S n) ix r f fw fs p ret rest w s
      ds limits G St x slot gen cq gq xc xg rc rg \/
     value_waiting i site start own ret F L (S (S (S f))) a arg (at_cell (S f))
       ds limits G r St x fw fs slot gen cq gq A method j xc xg rc rg).

Theorem run_operand : forall i origin first own M n a ix p w s x k K r
    D m slot gen vt cq gq t dt A B method j ds limits G St
    X mx xc xg xt C mc rc rg ct extra,
  owed i -> fit (environment i) -> fits_index ix -> accounted St -> Syntax.int_ty_ok w s = true ->
  cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  cache_link a M X mx xc xg xt -> range_link a M C mc rc rg ct ->
  reads_operand i origin first own M (S n) a ix p w s x k K r
    1 D m slot gen vt cq gq t dt A B method j ds limits G St ->
  operand_run i origin first own M n a ix p w s x k K r
    slot gen cq gq A method j xc xg rc rg ds limits G St.
Proof.
  intros * Ow Fit Size Account OK Room Max Cache Ranges
    (N & tail & call & f & fw & fs & plan & head & sigma & held & g & Took & Low & Later &
     Decl & _ & Good & Apart & Width & TypeOf & Prefix & cl & ret & es & events & h & Quiet & Free &
     Walk & Callback & Carry & Built & Term & Away & Ty & Other & Prim & _).
  destruct (converted_site _ Decl) as [rest ->].
  set (arg := first_operand p cl) in *.
  set (F := reading_stack f (conversion_stack (S n) k K)) in *.
  set (cmd := value_site a arg f ret) in *.
  set (L := read_heap a N (S n) ix r f fw fs).
  assert (Fresh : S n < f) by (change (S (S (S (S n))) <= f) in Later;lia).
  destruct Carry as (Through & At & Area & Count & Vars).
  destruct (carried_tables i origin plan (head ++ es) sigma own h cmd F L (S (S (S f)))
    a D m slot gen vt cq gq t dt g A B method j
    (conj Through (conj At (conj Area (conj (registered_forget _ _ _ _ Count) Vars)))))
    as (_ & Table & Below & Div).
  assert (Keep : NativeUnrTableBuildCacheRestore.retained a N L).
  { apply retain_fields.
    all: unfold L,read_heap,conversion_heap,after_types,typed_state,conversion_frame,frame_at;
      cbn [tick born memory next];
      rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia);reflexivity. }
  destruct (retain_next a M N L (retain_fuel a M N (V_index r) Took) Keep)
    as (CacheL & RangeL & _).
  pose proof (follow_part _ _ _ _ _ _ Prefix (physical_client _ _ _ Walk)
    (eq_trans Free (eq_sym Quiet))) as Follow.
  exists N,f,fw,fs,rest,ret,sigma,h,arg,plan,(head ++ es).
  split; [exact Took|]. split; [exact Low|]. split; [exact Fresh|]. split; [exact Decl|].
  split; [exact Callback|]. split; [exact Good|]. split; [exact Apart|]. split; [exact TypeOf|].
  split; [exact Built|]. split; [exact Prim|]. split; [exact Follow|]. split; [exact Through|].
  split; [exact At|].
  destruct (value_progress_width i sigma own h ret F L (S (S (S f))) a arg (at_cell (S f))
    ds limits G r St x fw fs D m slot gen vt B cq gq t A method j X mx xc xg xt C mc rc rg ct extra
    Ow Fit At Built Account Term Away Good Ty Other Width Vars Table Below Div
    (CacheL _ _ _ _ _ Cache) (RangeL _ _ _ _ _ Ranges) Room Max) as [Result|Pending].
  - left. destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Built) as (_ & _ & Bound).
    exact (operand_response i origin first own k K a N n ix r f fw fs p ret rest w s
      ds limits G St x slot gen cq gq xc xg rc rg sigma h arg plan (head ++ es)
      Low Fresh Size ltac:(unfold fuel_bound in Bound;lia) Decl Good Apart OK Prim Built
      (running_below _ _ _ _ _ _ _ _ At) Callback Follow Through Result).
  - now right.
Qed.

(* At the variable selector the operand and the division both start in
   the registered state. Keep the actual prefix, table roots and locals
   so the method can return through this particular variable call. *)
Definition selected_factor i site first own a M n k K ty q ds limits G budget St w s fs
    slot gen cq gq tree dt A B method j xc xg rc rg close :=
  exists r policy trace tau held H d R f idx b sf single x y z ix D m vt
    X mx xt C mc ct history past initial,
    let F := Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
    let u := Normalize.rfactors w s fs in
    let U := NativeKernelLinearVariable.variable_registered St w s u in
    let cont := after_selected a (borrowed ty q) n f final_index idx in
    let ret := index_exit Return n in
    let cmd := select_code a (at_cell idx) (at_cell f) (at_cell (S n)) (RClass 9%positive)
      ty q (at_cell b) (at_cell sf) variable_kind None
      (conversion_branch definition_test definition_error SSkip) definition_test definition_error SSkip
      (fun env => run_statement variable_kind None env SSkip cont) (fun v => Leave (Leave (ret v))) in
    let node := (tau,Running cmd F (State H (S d))) in let point := at_host i tau own held cmd F in
    budget = S r /\ 0 < r /\
    a < n /\ n < f /\ f < idx /\ a <> b /\ a <> sf /\
    H = (sf,single) :: (b,x) :: (idx,y) :: (f,z) :: frame_heap a R n /\
    NativeKernelLinearMembers.moved a M R /\
    NativeKernelLinear.builder_at H a ds limits G r U /\ fits_index ix /\ ix < List.length (Linear.svars U) /\
    ix = List.length (Linear.svars St) /\ Linear.find_var (Linear.svarmap St) w s u = None /\
    cache_link a R X mx xc xg xt /\ range_link a R C mc rc rg ct /\
    variable_link a H D m slot gen vt /\ NativeUnrTableRegistrationFlow.retained a tree 0 b (enc_of_term u) H /\
    fetch H (at_cell idx) = Some (V_index ix) /\ fetch H ty = Some (type_value w s) /\
    fetch H q = Some (factor_vector fs) /\
    followed first trace point /\ through_call i site (table_reply i policy) trace node /\ client_at i point node /\
    trace = history ++ past /\ followed first history initial /\
    selected_call i site trace policy tau own held H (S d) F a b cmd q ix w s fs r
      cq A B method j gq tree dt 0 D m slot gen vt ds limits G U initial past close /\
    match branch w s fs with
    | Direct => False
    | Convert val =>
        exists budget' cl,
          let p := prim_at (at_cell b) (generation cl) in
          let N := (S d,Cell 0 (VPtr (Some p))) :: H in
          let resume := definition_resume false a ty q Return n f idx b sf (S d) in
          r = S budget' /\ lookup b H = Some cl /\
          operand_run i site first own N (conversion_clock (S d)) a ix p w s val resume (Automatic (S d) :: F)
            budget' slot gen cq gq A method j xc xg rc rg ds limits G U
    | Divide op lhs rhs =>
        Linear.mem_div (Linear.sdivs U) w s (quotient w s lhs rhs) = false /\
        NativeUnrBufferHost.whole own q = false /\
        NativeUnrTablePathDivisionReturn.divided i site trace policy tau own held H (S d) F a b cmd
          op w s lhs rhs r cq gq tree D m slot gen vt ds limits G U initial past close
    end.

Lemma factor_selected : forall i site first own a M n k K ty q ds limits G budget St w s fs
    slot gen cq gq t dt A B method j xc xg rc rg close extra,
  owed i -> fit (environment i) -> accounted St ->
  cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  variable_nested i site first own a M n k K ty q ds limits G budget St w s fs
    slot gen cq gq t dt A B method j xc xg rc rg close ->
  selected_factor i site first own a M n k K ty q ds limits G budget St w s fs
    slot gen cq gq t dt A B method j xc xg rc rg close.
Proof.
  intros * Ow Fit Account Room Max
    (fuel & policy & trace & tau & held & H & d & R & f & idx & b & sf & single & x & y & z & ix &
     D & m & vt & X & mx & xt & C & mc & ct & history & past & initial & Level & Positive & Case & Low &
     Fresh & Next & Old & Early & Layout & Change & Built & Size & Bound & Length & Miss & Cache & Ranges & Vars & Kept &
     Read & Ty & Factors & Walk & Run & Seen & Split & Prefix & Choice).
  exists fuel,policy,trace,tau,held,H,d,R,f,idx,b,sf,single,x,y,z,ix,D,m,vt,X,mx,xt,C,mc,ct,history,past,initial.
  split; [exact Level|]. split; [exact Positive|]. split; [exact Low|]. split; [exact Fresh|].
  split; [exact Next|]. split; [exact Old|]. split; [exact Early|]. split; [exact Layout|].
  split; [exact Change|]. split; [exact Built|]. split; [exact Size|]. split; [exact Bound|].
  split; [exact Length|]. split; [exact Miss|]. split; [exact Cache|]. split; [exact Ranges|]. split; [exact Vars|]. split; [exact Kept|].
  split; [exact Read|]. split; [exact Ty|]. split; [exact Factors|]. split; [exact Walk|].
  split; [exact Run|]. split; [exact Seen|]. split; [exact Split|]. split; [exact Prefix|].
  split; [exact Choice|]. unfold selected_call in Choice.
  destruct (branch w s fs) as [|val|op lhs rhs]; [exact Case| |].
  2: { split; [exact Case|]. split; [exact (proj1 Choice)|].
       exact (NativeUnrTablePathDivisionReturn.selected_division i site trace policy tau own held H d _
         a b _ op w s lhs rhs fuel cq A B method j gq t dt D m slot gen vt ds limits G _ initial past close
         Ow (running_below _ _ _ _ _ _ _ _ Seen) Built Vars (proj2 Choice)). }
  destruct Case as (r & cl & -> & CellAt & Operand).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Built) as (fields & Get).
  assert (Last : a < S d)
    by exact (NativeCxxLogic.fetch_root _ _ _ _ Get (running_below _ _ _ _ _ _ _ _ Seen)).
  set (p := prim_at (at_cell b) (generation cl)) in *.
  assert (Same : NativeUnrTableBuildCacheRestore.retained a R ((S d,Cell 0 (VPtr (Some p))) :: H)).
  { apply retain_fields.
    all: rewrite Layout;unfold frame_at; cbn [born memory next];
      rewrite !NativeCxxLogic.fetch_there by (change (root _) with a;lia);reflexivity. }
  destruct Same as (CX & CR & _).
  exists r,cl. split; [reflexivity|]. split; [exact CellAt|].
  exact (run_operand i site first own ((S d,Cell 0 (VPtr (Some p))) :: H) (conversion_clock (S d)) a ix p w s val _ _ r
    D m slot gen vt cq gq t dt A B method j ds limits G _ X mx xc xg xt C mc rc rg ct extra
    Ow Fit Size (accounted_bound St w s _ Account)
    (NativeUnrTablePathConvertTarget.registered_width _ _ _ _ _ _ _ _ _ _ Built)
    (cache_bound extra St w s _ Room) Max
    (CX _ _ _ _ _ Cache) (CR _ _ _ _ _ Ranges) Operand).
Qed.

Local Abbreviation local_heap a M n f w s v :=
  (prepared_memory (memory (frame_at a M n true)) f w s v).
Local Abbreviation local_stack n f v k K :=
  (prepared_stack f (key_cell v f) (division_stack n k K)).
Module P := NativeUnrTablePathValue.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).
(* Reconnect the response to the registration that selected this
   conversion. Rejection unwinds exactly the #443 locals. On success
   the variable WP identifies the final state of the same four trees. *)
Lemma conversion_tables : forall a n f idx b sf d ptr single u y z R N H out
    ds limits G St x ix w sign fw fs r slot gen cq gq xc xg rc rg,
  let t := Syntax.Prim Syntax.OConvert w sign [x] in
  let U := NativeKernelLinearVariable.variable_registered St w sign t in
  let M := (d,ptr) :: (sf,single) :: (b,u) :: (idx,y) :: (f,z) :: frame_heap a R n in
  a < n -> n < f -> f < idx -> a <> b -> a <> sf -> a <> d ->
  took_level a M (S r) N ->
  ix = List.length (Linear.svars St) -> Linear.find_var (Linear.svarmap St) w sign t = None ->
  Typing.type_of (signature_of ds) G x = Some (Syntax.TInt fw fs) ->
  conversion_evidence a N ds limits G U x ix w sign fw fs r slot gen cq gq xc xg rc rg H out ->
  rejected_local a n f idx b sf d H out \/
  (forall L fuel V j, NativeKernelLinear.builder_at L a ds limits G fuel V ->
    NativeKernelLinear.eventually (fun k =>
      Linear.variable (signature_of ds) (body_of ds) G (S (max_term_depth limits)) k St w sign [t]) (V,j) ->
    builder_links a L slot gen cq gq xc xg rc rg).
Proof.
  intros * Low Fresh Later Old Early Apart Took Id Missing Ty
    [(err & -> & Valid & cl & ->)|(v & B & L & Value & Built & Links & Added)].
  - left.
    change (assign false M (NativeKernelLinearRanges.fuel_place a) (VInt (KU 32) (Z.of_nat r)) = Some N) in Took.
    destruct (proj1 (NativeKernelLinearMembers.level_assigned _ _ _ _ Took)) as [c ->].
    exists err,ptr,single,u,y,z,(update a cl (update a c R)).
    refine (conj eq_refl (conj Valid (conj Low (conj Fresh (conj Later (conj Old (conj Early (conj Apart _)))))))).
    unfold M,frame_at. cbn [born memory next]. rewrite !NativeUnrTableTree.update_cons_ne by lia.
    reflexivity.
  - right. intros Q fuel V j End Event.
    exact (converted_links ds limits G St w sign x fw fs v B V ix j a L Q r fuel
      slot gen cq gq xc xg rc rg Id Missing Ty Value Built Links Added End Event).
Qed.

Definition linked_end i site start own k K a M n ds limits G budget St prior w s ms index fs coefficient ts terms
    slot gen cq gq xc xg rc rg :=
  exists plan history tau held u result,
    let target := (tau, ends k K u result) in
    let final := response_point (actual i) tau own held k K result 0 in
    following start history final /\ through_call i site (table_reply i plan) history target /\
    client_at i final target /\
    P.variable_result i ds limits G budget St prior w s ms index fs coefficient ts terms
      a M n history u result /\
    (forall ix, result = Normal (as_index ix) -> builder_links a (memory u) slot gen cq gq xc xg rc rg).

Lemma finish_links : forall i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms start nested f idx b sf d r slot gen cq gq xc xg rc rg,
  let c := borrow_call a ty (factor_slot p) k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  let cmd := definition_resume nested a ty (factor_slot p) Return n f idx b sf d in
  let F := Automatic d :: Automatic sf :: Automatic b :: Automatic idx :: Automatic f :: division_stack n k K in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  accounted prior -> progress_at ds limits G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  returned_with i site start own cmd F a r (fun H y => rejected_local a n f idx b sf d H y \/
    (forall L fuel V j, NativeKernelLinear.builder_at L a ds limits G fuel V ->
       NativeKernelLinear.eventually (fun l =>
         Linear.variable (signature_of ds) (body_of ds) G (S (max_term_depth limits)) l St w s fs) (V,j) ->
       builder_links a L slot gen cq gq xc xg rc rg)) ->
  linked_end i site start own k K a M n ds limits G budget St prior w s
    (fst poly) index fs coefficient ts terms slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Fit At Built Account Past Poly Position Nonempty Ty Away Mono Far OK Ended.
  destruct (finish_with _ i sigma own h k K M n a ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms start nested f idx b sf d r
    Ow Fit At Built Account Past Poly Position Nonempty Ty Away Mono Far OK Ended)
    as (used & path & final & entry & u & result & Trail & Run & Ready & Post & Keep).
  exists used,path,final,entry,u,result.
  split; [exact Trail|]. split; [exact Run|]. split; [exact Ready|]. split; [exact Post|].
  intros j Eq. subst result.
  destruct Post as (_ & _ & [(j' & V & _ & End & _ & _ & _ & _ & Event & _)|(err & Bad & _)]).
  - exact (Keep j eq_refl _ _ _ _ End Event).
  - discriminate Bad.
Qed.

(* In a recursive call a copied expression can split one request
   into several physical requests. Only the suffix after the copy
   uses identical lists. Keep the original trace for exceptions. *)
Definition resumed i site start own K M n a term ty f key d ret w s poly j route fs cf ts rs
    ds limits G budget St prior slot gen cq gq xc xg rc rg tc :=
  let env := prepared_env a term ty n f key in
  exists Q, NativeKernelLinearMembers.moved a M Q /\ NativeCxxLogic.below d Q /\
    NativeKernelLinear.level_at Q a budget /\
    exists policy tau tag ys status,
      let advance := match status with
        | Normal CNext => after_operand env ret d w route
        | _ => factor_exit env ret d w route end in
      (exists b es h,
        let target := (tau,step_finish advance K (State (expression_cells Q d w s poly tag ys 0) b) status) in
        let final := step_client i tau own h advance K status in
        following start es final /\ through_call i site (table_reply i policy) es target /\
        client_at i final target /\ charged (actual i) status (requests es)) /\
      (status <> Normal CNext -> exists answer, status = cache_answer answer /\
        (early_value answer \/ exists e, answer = Thrown e)) /\
      (status = Normal CNext ->
        exists ix U full t,
          NativeKernelLinear.builder_at Q a ds limits G budget U /\
          accounted U /\ value_growth 0 prior U /\ fits_index ix /\
          NativeKernelLinear.eventually (fun fuel =>
            Linear.variable (signature_of ds) (body_of ds) G (S (max_term_depth limits)) fuel St w s fs) (U,ix) /\
          ys = insert_at (NativeKernelLinear.below_count ix rs) (ix,operand_amount route w cf) rs /\
          natural_table T_terms full tc 0 t (map fst ys) /\ holds_terms (memory (blocks full)) t ys /\
          progress_at ds limits G prior w s (fst poly) (S j) U
            (ts ++ [(ix,Linear.centered w cf)])
            (insert_at (NativeKernelLinear.below_count ix rs) (ix,Linear.centered w cf) rs) /\
          builder_links a Q slot gen cq gq xc xg rc rg).

Theorem resume_factor : forall i site start own K M c n a term ty f key d ret w s poly j g route fs cf ts rs
    ds limits G budget St prior slot gen cq gq xc xg rc rg D tc t,
  let N := expression_cells M d w s poly g rs 0 in let env := prepared_env a term ty n f key in
  let k := factor_callback env ret d w j route in
  owed i -> fit (environment i) -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  S d < c -> nth_error (fst poly) j = Some (fs,cf) -> NativeKernelLinear.polynomial_fits w s poly ->
  natural_table T_terms D tc 0 t (map fst rs) -> holds_terms (memory (blocks D)) t rs ->
  linked_end i site start own k K a N c ds limits G budget St prior w s (fst poly) j fs cf ts rs
    slot gen cq gq xc xg rc rg ->
  resumed i site start own K M n a term ty f key d ret w s poly j route fs cf ts rs
    ds limits G budget St prior slot gen cq gq xc xg rc rg tc.
Proof.
  intros * Ow Fit Below Builder Ty Away OK Later Pos Poly Natural Held
    (plan & history & rho & entry & [L endc] & answer & Path & Call & Back & Result & Links).
  destruct (NativeKernelLinearMembers.builder_cell ds limits G M a budget St Builder) as [old Look].
  pose proof (Below _ _ Look) as Early.
  destruct answer as [v|e].
  2: { unfold N,expression_cells in Result.
       destruct (P.restore_local i ds limits G budget St prior w s (fst poly) j fs cf ts rs
         a _ c history L endc (Thrown e) (S d) _ ltac:(lia) Result) as (R & E1 & Step).
       destruct (P.restore_local i ds limits G budget St prior w s (fst poly) j fs cf ts rs
         a _ c history R endc (Thrown e) d _ Early Step) as (Q & E2 & Moved & _ & _ & Cause & Level).
       assert (Heap : L = expression_cells Q d w s poly g rs 0) by (rewrite E1,E2;reflexivity).
       exists Q. split; [exact Moved|]. split.
       { cbn [memory] in Moved. destruct Moved as [cl ->]. now apply NativeCxxHeapLogic.below_update. }
       split; [exact Level|]. exists plan,rho,g,rs,(Thrown e).
       split; [|split; [intros _;exists (Thrown e);split;[reflexivity|right;now exists e]|discriminate]].
       exists endc,history,entry. rewrite <- Heap.
       split; [exact Path|]. split; [exact Call|]. split; [exact Back|].
       destruct Cause as (atc & part & ns & Present & Refusal).
       intros err Eq _. injection Eq as <-. exists atc,part,ns. split; [|exact Refusal].
       apply in_flat_map. exists (RequestAt atc part ns). split; [exact Present|now left]. }
  set (node := response_point (actual i) rho own entry k K (Normal v) 0).
  set (source := (rho, ends k K (State L endc) (Normal v))).
  assert (At : followed node [] node) by (exists []; split; [apply physical_client;constructor|reflexivity]).
  assert (Here : through_call i source (table_reply i (turn (actual i))) [] source)
    by (apply keep_course; [constructor|intros [Lost|Lost];discriminate]).
  pose proof (NativeKernelLinearSteps.residue_wide _ _ _ OK
    (proj1 (proj2 (proj2 (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Pos))))) as Wide.
  destruct (factor_response i source node (turn (actual i)) [] rho own entry K M c n a term ty f key d w s
    poly g rs endc ret D tc t fs j route cf ds limits G budget St prior ts L (Normal v)
    Ow Fit Below Builder Ty Away OK Later Pos Wide Natural Held At Here Back Result)
    as (Q & Heap & Moved & Bound & Level & policy & tau & tag & ys & status & Exit & Bad & Done).
  exists Q. split; [exact Moved|]. split; [exact Bound|]. split; [exact Level|].
  exists (combine_turns source plan policy),tau,tag,ys,status. split.
  - destruct Exit as (clock & es & events & last & Walk & Same & Through & End & Paid).
    exists clock,(history ++ es),last. split; [eapply extend_part;[exact Path|exact Walk|exact Same]|].
    split.
    + eapply join_same; [exact Call|exact Through|destruct status;intros [Lost|Lost];discriminate].
    + split; [exact End|]. now apply NativeUnrTableSubtractResult.paid_tail.
  - split; [exact Bad|]. intro Next.
    destruct (Done Next) as (ix & U & full & tree & Eq & New & Good & _ & Total & Small & Event &
      Rows & Header & Kept & Progress).
    destruct (Links ix Eq) as (D' & m' & vt' & B' & tree' & X' & mx' & xt' & C' & mc' & ct' &
      Var & T & Bl & Field & Cache & Range).
    cbn [memory] in Var,Field,Cache,Range. rewrite Heap in Var,Field,Cache,Range.
    destruct (proj2 (local_tables a Q d w s poly g rs Early)) as (CX & CR & CV & _ & CD).
    exists ix,U,full,tree.
    split; [exact New|]. split; [exact Good|]. split; [exact Total|]. split; [exact Small|].
    split; [exact Event|]. split; [exact Rows|]. split; [exact Header|]. split; [exact Kept|].
    split; [exact Progress|]. exists D',m',vt',B',tree',X',mx',xt',C',mc',ct'.
    split; [exact (CV _ _ _ _ _ Var)|]. split; [exact T|]. split; [exact Bl|].
    exact (conj (eq_trans CD Field) (conj (CX _ _ _ _ _ Cache) (CR _ _ _ _ _ Range))).
Qed.

Definition after_definition i site start own K M c n a term ty f key d ret w s poly j g route fs cf ts rs
    ds limits G budget St prior slot gen cq gq xc xg rc rg :=
  let N := expression_cells M d w s poly g rs 0 in
  let k := factor_callback (prepared_env a term ty n f key) ret d w j route in
  linked_end i site start own k K a N c ds limits G budget St prior w s
    (fst poly) j fs cf ts rs slot gen cq gq xc xg rc rg /\
  exists tc, resumed i site start own K M n a term ty f key d ret w s poly j route fs cf ts rs
    ds limits G budget St prior slot gen cq gq xc xg rc rg tc.

Definition selected_term i origin first own K opening n a term ty f key d ret w s poly
    ds limits G budget prior slot gen cq gq A method part xc xg rc rg
    (position : nat -> list (nat * Z) -> option (list place) -> Linear.state -> Prop) :=
  exists plan prefix sigma h M c j g rs route St fs cf ts B tree dt,
    let N := expression_cells M d w s poly g rs 0 in
    let p := P.item_at d 0 j in let q := factor_slot p in
    let k := factor_callback (prepared_env a term ty n f key) ret d w j route in
    let cmd := borrow_call a ty q k in let site := (sigma,Running cmd K (State N c)) in
    let point := at_host i sigma own h cmd K in
    let close := variable_completed i site [] (turn (actual i)) site own h k K a N c ds limits G
      budget St prior w s (fst poly) j fs cf ts rs in
    NativeKernelLinearMembers.moved a opening M /\ position j rs route St /\
    followed first prefix point /\ through_call i origin (table_reply i plan) prefix site /\
    client_at i point site /\ S d < c /\ NativeCxxLogic.below d M /\
    NativeKernelLinear.builder_at M a ds limits G budget St /\
    accounted prior /\ progress_at ds limits G prior w s (fst poly) j St ts rs /\
    nth_error (fst poly) j = Some (fs,cf) /\ fs <> [] /\
    fetch M ty = Some (type_value w s) /\ root ty <> a /\
    (exists R tc donor, natural_table T_terms R tc 0 donor (map fst rs) /\
      holds_terms (memory (blocks R)) donor rs) /\
    fetch N p = Some (NativeKernelLinear.enc_monomial (fs,cf)) /\ root p <> a /\
    selected_factor i site point own a N c k K ty q ds limits G budget St w s fs
      slot gen cq gq tree dt A B method part xc xg rc rg close /\
    ((exists head events middle,
        physical_path point events middle /\ copy_cost (actual i) head events /\
        (forall e, caused (actual i) head e -> caused (actual i) events e) /\
        after_definition i site (middle,head) own K M c n a term ty f key d ret w s poly j g route fs cf ts rs
          ds limits G budget St prior slot gen cq gq xc xg rc rg) \/
     (exists val inner base before local stack arg T X time U fw fs' fuel,
        branch w s fs = Convert val /\ budget = S (S fuel) /\
        let node := (inner,Running (builder_value a arg T local) stack (State X time)) in
        exists last,
          let dest := at_host i inner own last (builder_value a arg T local) stack in
          followed point before dest /\ through_call i site (table_reply i base) before node /\
          client_at i dest node /\ NativeKernelLinear.builder_at X a ds limits G fuel U /\
          accounted U /\ (exists extra, cache_room extra U /\ (Z.of_nat extra <= 3 * 2 ^ 63)%Z) /\
          value_waiting i node dest own local stack X time a arg T ds limits G fuel U val fw fs'
            slot gen cq gq A method part xc xg rc rg /\
          (complete_value i own node dest local stack X time a ds limits G fuel U val fw fs'
             slot gen cq gq xc xg rc rg ->
           exists head middle, copy_walk (actual i) point head middle /\
             after_definition i site (middle,head) own K M c n a term ty f key d ret w s poly j g route fs cf ts rs
               ds limits G budget St prior slot gen cq gq xc xg rc rg)) \/
     (exists op lhs rhs, branch w s fs = Divide op lhs rhs)).

Lemma select_pending : forall i origin first own K opening n a term ty f addr d finish w s poly
    ds limits G budget St slot gen cq gq A method part xc xg rc rg position extra,
  owed i -> fit (environment i) -> cache_room extra St -> (Z.of_nat extra <= 3 * 2 ^ 63)%Z ->
  Syntax.int_ty_ok w s = true -> NativeKernelLinear.polynomial_fits w s poly ->
  recursive_factor i origin first own K n a term ty f addr d finish w s poly
    ds limits G budget St slot gen cq gq A method part xc xg rc rg opening position ->
  selected_term i origin first own K opening n a term ty f addr d finish w s poly
    ds limits G budget St slot gen cq gq A method part xc xg rc rg position.
Proof.
  intros * Ow Fit Room Max OK Poly
    (plan & prefix & tau & held & L & c & j & g & rs & route & U & fs & cf & ts & B' & t & dt &
    MovedL & Route & Follow & Run & Seen & Late & Below & Built & Before & Past & Position & Parts & TypeL & Far & TableRS & Item & Different & Nested).
  exists plan,prefix,tau,held,L,c,j,g,rs,route,U,fs,cf,ts,B',t,dt.
  split; [exact MovedL|]. split; [exact Route|].
  split; [exact Follow|]. split; [exact Run|]. split; [exact Seen|]. split; [exact Late|].
  split; [exact Below|]. split; [exact Built|]. split; [exact Before|]. split; [exact Past|].
  split; [exact Position|]. split; [exact Parts|]. split; [exact TypeL|]. split; [exact Far|]. split; [exact TableRS|].
  split; [exact Item|]. split; [exact Different|].
  destruct (proj1 Past) as [l Steps].
  pose proof (accounted_each _ _ _ _ l w s _ _ _ _ (Steps l (le_n l)) Before) as Now.
  pose proof (proj2 (each_accounts _ _ _ _ l w s _ _ _ _
    (proj1 (proj2 (translation_accounts _ _ _ _ l))) (Steps l (le_n l)) (proj1 Before))) as Growth.
  pose proof (cache_after _ _ _ _ Room Growth) as Space. rewrite Nat.add_0_r in Space.
  pose proof (factor_selected i _ _ own a _ c _ _ ty _ ds limits G budget U w s fs slot gen
    cq gq t dt A B' method part xc xg rc rg _ extra Ow Fit Now Space Max Nested) as Selected.
  split; [exact Selected|].
  destruct Selected as
    (fuel & policy & trace & rho & last & H & tick & R & key & idx & b & sf & single & u & y & z & ix &
     D' & m' & vt' & X' & mx' & xt' & C' & mc' & ct' & history & past & initial & Budget & _ &
     LowH & New & LateIdx & OldB & OldSF & Layout & _ & BuiltH & Index & _ & Length & Missing & _ & _ & _ &
     _ & _ & _ & _ & _ & _ & SeenH & _ & _ & _ & Case).
  destruct (branch w s fs) as [|val|op lhs rhs] eqn:Pick; [contradiction| |].
  2: { right. right. now exists op,lhs,rhs. }
  destruct Case as (r' & cl & Smaller & _ & N' & f' & fw & fs' & rest & ret & picks & last' & arg &
    base & pre & Took' & Low' & Fresh & Decl & Callback & Good & Apart & TypeVal & Model & Prim &
    Walk & Through & AtCall & Case).
  pose proof (selected_operands w s fs) as Shape. rewrite Pick in Shape. subst fs.
  set (t' := Syntax.Prim Syntax.OConvert w s [val]).
  set (reg := NativeKernelLinearVariable.variable_registered U w s t').
  set (p' := prim_at (at_cell b) (generation cl)).
  set (q := factor_slot (P.item_at d 0 j)).
  set (k := factor_callback (prepared_env a term ty n f addr) finish d w j route).
  set (M := expression_cells L d w s poly g rs 0).
  set (site := (tau,Running (borrow_call a ty q k) K (State M c))).
  set (cmd := definition_resume false a ty q Return c key idx b sf (S tick)).
  set (F := Automatic (S tick) :: Automatic sf :: Automatic b :: Automatic idx :: Automatic key ::
    division_stack c k K).
  assert (Rejoin : forall start, returned_with i site start own cmd F a r'
      (conversion_evidence a N' ds limits G reg val ix w s fw fs' r' slot gen cq gq xc xg rc rg) ->
    after_definition i site start own K L c n a term ty f addr d finish w s poly j g route [t'] cf ts rs
      ds limits G budget U St slot gen cq gq xc xg rc rg).
  { intros start Reached. unfold after_definition. cbv zeta.
    destruct (NativeUnrTableBuildReturn.expression_builder L a d ds limits G budget U ty w s poly g rs 0
      Below Built TypeL) as [ModelN TypeN].
    destruct (NativeKernelLinearMembers.builder_cell _ _ _ _ _ _ _ BuiltH) as [cell Look].
    pose proof (running_below _ _ _ _ _ _ _ _ SeenH _ _ Look) as Earlier.
    destruct Reached as (base' & trace' & rho' & last'' & Q & b' & out & Foot & Course & AtQ & LevelQ & Finish).
    assert (Links : forall y', out = Normal y' ->
      rejected_local a c key idx b sf (S tick) Q y' \/
      (forall L' r'' V j', NativeKernelLinear.builder_at L' a ds limits G r'' V ->
        NativeKernelLinear.eventually (fun k =>
          Linear.variable (signature_of ds) (body_of ds) G (S (max_term_depth limits)) k U w s
            [Syntax.Prim Syntax.OConvert w s [val]]) (V,j') ->
        builder_links a L' slot gen cq gq xc xg rc rg)).
    { intros y' Eq. rewrite Layout in Took'.
      exact (conversion_tables a c key idx b sf (S tick) _ single u y z R N' Q y'
        ds limits G U val ix w s fw fs' r' slot gen cq gq xc xg rc rg LowH New LateIdx OldB OldSF
        (Nat.lt_neq _ _ Earlier) Took' Length Missing TypeVal (Finish _ Eq)). }
    pose proof (finish_links i tau own held _ _ _ c a ty (P.item_at d 0 j)
      ds limits G budget U St w s poly j _ cf ts rs _ false key idx b sf (S tick) r' slot gen cq gq xc xg rc rg
      Ow Fit Seen ModelN Before Past Poly Position Parts TypeN Far Item Different OK
      (ex_intro _ base' (ex_intro _ trace' (ex_intro _ rho' (ex_intro _ last''
        (ex_intro _ Q (ex_intro _ b' (ex_intro _ out
          (conj Foot (conj Course (conj AtQ (conj LevelQ Links))))))))))))
      as Finished.
    destruct TableRS as (full & tc & donor & Natural & Rows).
    split; [exact Finished|]. exists tc.
    eapply resume_factor; [exact Ow|exact Fit|exact Below|exact Built|exact TypeL|exact Far|exact OK|
      exact Late|exact Position|exact Poly|exact Natural|exact Rows|exact Finished]. }
  destruct Case as [Answered|Waiting].
  - left.
    destruct Answered as (turns & head & events & final & saved & heap & endc & reply &
      Path & Cost & Causes & _ & _ & _ & _ & _ & _ & _ & Reached & _).
    exists head,events. eexists.
    split; [exact Path|]. split; [exact Cost|]. split; [exact Causes|]. exact (Rejoin _ Reached).
  - right. left.
    exists val,picks,base,pre,ret. eexists. exists arg,(at_cell (S f')). eexists.
    exists (S (S (S f'))),reg,fw,fs',r'. split; [reflexivity|]. split; [rewrite Budget,Smaller;reflexivity|].
    exists last'. split; [exact Walk|]. split; [exact Through|]. split; [exact AtCall|].
    split; [exact Model|]. split; [exact (accounted_bound U w s t' Now)|].
    split; [exists extra; exact (conj (cache_bound extra U w s t' Space) Max)|].
    split; [exact Waiting|].
    intros (policy' & es & tau' & tag & L' & endc & reply & Physical & Call & At & Paid & State').
    destruct (operand_update a N' (S (conversion_clock (S tick))) ix r' f' fw fs' L'
      Low' Fresh (proj1 (proj2 State'))) as (base' & ->).
    pose proof (join_same _ _ _ _ _ _ _ _ Through Call
      ltac:(destruct reply;intros [Lost|Lost];discriminate)) as Full.
    destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model) as (_ & _ & Bound).
    destruct (returned_operand i site own cmd F a N' (conversion_clock (S tick)) ix r' f' fw fs'
      p' ret rest w s ds limits G reg val slot gen cq gq xc xg rc rg _ _ tau' tag base' endc reply
      Low' Fresh Index ltac:(unfold fuel_bound in Bound;lia) Decl Good Apart OK Prim Model
      (running_below _ _ _ _ _ _ _ _ AtCall) Callback Full At State') as [Returned _].
    exists (pre ++ es). eexists. split; [exact (copy_join _ _ _ _ _ _ (followed_copy _ _ _ _ Walk) Physical)|].
    exact (Rejoin _ Returned).
Qed.

Definition selected_value i origin first own k K M n a term ty ds limits G r St x w s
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
    selected_term i origin first own F L n a term ty f key d (prepared_exit n) w s poly
      ds limits G budget St slot gen cq gq A method part xc xg rc rg (factor_position d poly St).
Theorem value_selected : forall i sigma own h k K M n a term ty ds limits G r St x w s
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
  selected_value i origin first own k K M n a term ty ds limits G r St x w s
    slot gen cq gq A method part xc xg rc rg.
Proof.
  intros * Ow Fit At Start Account Input Apart Size TypeAt Away Width Vars Table Low Div Cache Ranges Room Max.
  destruct (value_progress_width i sigma own h k K M n a term ty ds limits G r St x w s
    D m slot gen vt B cq gq tree A method part X mx xc xg xt C mc rc rg ct extra
    Ow Fit At Start Account Input Apart Size TypeAt Away Width Vars Table Low Div Cache Ranges Room Max)
    as [Done|Waiting]; [now left|right].
  destruct Waiting as (budget & N & f & v & poly & d & Level & Took & Early & Later & KeyBound &
    VFit & Norm & Miss & OK & Read & Nonempty & Poly & Model & Key & Got & Pending).
  exists budget,N,f,v,poly,d.
  split; [exact Level|]. split; [exact Took|]. split; [exact Early|]. split; [exact Later|].
  split; [exact KeyBound|]. split; [exact VFit|]. split; [exact Norm|]. split; [exact Miss|].
  split; [exact OK|]. split; [exact Read|]. split; [exact Nonempty|]. split; [exact Poly|].
  split; [exact Model|]. split; [exact Key|]. split; [exact Got|].
  eapply select_pending;[exact Ow|exact Fit|exact Room|exact Max|exact OK|exact Poly|exact Pending].
Qed.
