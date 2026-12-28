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
From CppL Require Linear NativeKernelLinearValueModel NativeKernelLinearSteps NativeUnrTableVariableSearch.
From CppL Require Import NativeUnrTablePathValue NativeUnrTablePathReturn NativeUnrTablePathState.
Local Abbreviation progress_at ds L G prior w s ms :=
  (NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s ms).
From CppL Require NativeUnrBufferReview.
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.

Lemma variable_found : forall i ds limits G budget St prior w s poly index fs coefficient ts terms a M n es d ix,
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  accounted prior -> progress_at ds limits G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) ->
  Syntax.int_ty_ok w s = true -> n <= d ->
  Linear.find_var (Linear.svarmap St) w s (Normalize.rfactors w s fs) = Some ix ->
  variable_result i ds limits G budget St prior w s (fst poly) index fs coefficient ts terms
    a M n es (State M d) (Normal (as_index ix)).
Proof.
  intros * Builder Before Past (_ & _ & Elements & Unique) Position OK Later Known.
  destruct (every_nth _ _ _ _ _ Elements Position) as (_ & _ & Small & _).
  assert (Var : NativeKernelLinear.eventually (fun l =>
    Linear.variable (signature_of ds) (body_of ds) G (S (max_term_depth limits)) l St w s fs) (St,ix)).
  { exists 1. intros [|l] Large; [inversion Large|].
    exact (NativeKernelLinearValues.variable_found_model _ _ _ _ _ _ _ _ _ _ Known). }
  destruct (proj1 Past) as [l Steps].
  pose proof (accounted_each _ _ _ _ l w s _ _ _ _ (Steps l (le_n l)) Before) as Now.
  pose proof (proj2 (each_accounts _ _ _ _ l w s _ _ _ _
    (proj1 (proj2 (translation_accounts _ _ _ _ l))) (Steps l (le_n l)) (proj1 Before))) as Total.
  pose proof (NativeKernelLinearSteps.variable_fits _ _ _ _ _ _ _ _ _ _
    (proj1 Now) (NativeKernelLinearConstraints.builder_state_fits _ _ _ _ _ _ _ Builder) Var) as Fits.
  split; [exact (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder)|].
  split; [exact Later|]. left. exists ix,St.
  split; [reflexivity|]. split; [exact Builder|]. split; [exact Now|].
  split; [exact (proj2 (growth_same _ _))|]. split; [exact Total|].
  split; [exact Fits|]. split; [exact Var|].
  exact (NativeKernelLinearValueModel.gathered_next _ _ _ _ _ _ _ _ (proj1 Before) Unique
    _ _ _ _ _ _ _ _ Past Position Var Fits (NativeKernelLinearSteps.centered_wide _ _ _
      OK (NativeKernelLinearSteps.residue_wide _ _ _ OK Small))).
Qed.

(* In either monomial loop, a successful lookup returns the same
   heap with the concrete variable-table clock advanced by the arrow.
   The only continuation that can change the Builder is a fresh key. *)
Theorem monomial_variable : forall i sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty p ds limits G budget St prior w s
    poly index fs coefficient ts terms,
  let q := factor_slot p in
  let c := borrow_call a ty q k in let origin := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let plan := turn (actual i) in
  owed i -> fit (environment i) ->
  carrying i origin plan [] sigma own h c K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  accounted prior -> progress_at ds limits G prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  (exists policy es tau held d r b,
    let target := (tau, ends k K (State M d) r) in
    let final := response_point (actual i) tau own held k K r 0 in
    followed first es final /\ through_call i origin (table_reply i policy) es target /\
    client_at i final target /\
    variable_result i ds limits G budget St prior w s (fst poly) index fs coefficient ts terms
      a M n es (State M d) r /\
    (forall ix, r = Normal (as_index ix) ->
      carrying i origin policy es tau own held (k (as_index ix)) K M d
        a 0 D b slot gen vt cq gq t dt g A B method j)) \/
  (NativeUnrTableVariableSearch.variable_absent i origin first own k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s fs ds limits G budget St /\
    resumes i origin n (variable_completed i origin [] plan origin own h k K a M n ds limits G
      budget St prior w s (fst poly) index fs coefficient ts terms)).
Proof.
  intros * Ow Fit Input Builder Account Past Poly Position Nonempty Ty Away Mono Far OK.
  destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Position) as (Size & Good & _).
  assert (Arg : fetch M q = Some (factor_vector fs))
    by (eapply NativeCxxLogic.fetch_member; [exact Mono|reflexivity]).
  assert (Part : NativeCxxValue.path q <> []).
  { unfold q,factor_slot,member. cbn [NativeCxxValue.path]. destruct (NativeCxxValue.path p); discriminate. }
  destruct (NativeUnrTableVariableSearch.variable_search i sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s fs ds limits G budget St
    Ow Fit Input Builder Ty Away Arg Far Part OK Nonempty Size Good)
    as [Early|[(policy & es & tau & held & d & ix & Later & Known & Walk & Live)|Absent]].
  - left. destruct (variable_failed i origin first own M n k K a ds limits G budget St prior w s
      (fst poly) index fs coefficient ts terms Builder Early)
      as (policy & es & tau & held & d & r & Walk & Run & Seen & Post).
    exists policy,es,tau,held,d,r,m.
    split; [exact Walk|]. split; [exact Run|]. split; [exact Seen|]. split; [exact Post|].
    intros ix ->. destruct Input as (_ & At & Area & Count & Link).
    pose proof (projected_view i sigma (fun _ => c) K own h M n (Normal (RVal VUnit)) At) as View.
    assert (Tidy : NativeUnrBufferHost.tidy (actual i) own h)
      by (destruct At as ([_ Reader] & _); inversion Reader; assumption).
    pose proof (linked_view _ _ _ _ _ _ _ _ _ Area Tidy View) as Div.
    split; [exact Run|]. split; [exact Seen|]. split; [|exact (conj Count Link)].
    exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Area Seen (map_clock _ _ _ _ _ d Div)).
  - left. exists policy,es,tau,held,d,(Normal (as_index ix)),(S m).
    split; [exact Walk|]. split; [exact (proj1 Live)|]. split; [exact (proj1 (proj2 Live))|]. split.
    + exact (variable_found _ _ _ _ _ _ _ _ _ poly _ _ _ _ _ _ _ _ _ _ _
        Builder Account Past Poly Position OK Later Known).
    + intros other Eq. pose proof (f_equal (fun r => match r with Normal v => v | Thrown _ => RVal VUnit end) Eq) as Same.
      change (as_index ix = as_index other) in Same. rewrite <- Same. exact Live.
  - right. split; [exact Absent|].
    exact (variable_resume i origin [] plan sigma own h k K M n a ty p ds limits G budget St prior w s
      poly index fs coefficient ts terms Ow (proj1 Input) (proj1 (proj2 Input))
      Builder Account Past Poly Position Nonempty Ty Away Mono Far OK).
Qed.
