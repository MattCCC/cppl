(* Natural insertion for the local expression uses its actual source
   operand. Compare the stopped bodies before resuming the caller. *)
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
From CppL Require NativeUnrTableNaturalInsert.
From CppL Require Import NativeUnrTableRangeSteps.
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

Lemma stopped_table : forall i base sigma id args s bill u r es v a,
  table_path (actual i) id args s bill u r ->
  source i (table_reply i base) (sigma,Running (NativeUnrRun.kernel_enter id args) [] s)
    es (sigma,Stopped (NativeUnrTableStack.returned v a)) ->
  v = u /\ a = r /\ requests es = bill.
Proof.
  intros * Run Body.
  destruct (Run Return [] base) as (events & Steps & Price).
  pose proof (ordinary_trace _ _ _ _ Steps) as Done.
  rewrite <- (reply_table i base) in Done.
  pose proof (NativeUnrTableStack.invoke_body _ _ _ _ _ _ _ _ _ Done) as Lead.
  destruct (leads_course _ _ _ _ _ Lead sigma) as (fs & tau & Text & Charge).
  destruct (same_body _ _ _ _ _ Body ltac:(intros; reflexivity) _ _ Text
    ltac:(intros; reflexivity)) as [-> Eq].
  assert (Same : v = u /\ a = r).
  { destruct r,a; cbn [NativeUnrTableStack.returned] in Eq; split; congruence. }
  split; [exact (proj1 Same)|]. split; [exact (proj2 Same)|].
  change (requests fs = requests events) in Charge. now rewrite Charge.
Qed.

Definition term_store f M :=
  let n := S (S f) in
  let H := memory (tick (born (enc_expression [] 0) (State M f))) in
  HStore (State [] n) (State H n) (blocks (placed (table_object Leaf) (header_storage n))) 0 0.

Local Abbreviation starting f M := (tick (born (enc_expression [] 0) (State M f))).
Local Abbreviation term_need := ([Row (RInt (KU 32)) (RInt (KI 128))]).

Definition term_delivery i base sigma own entry M f K index ix k u r es saved physical full answer :=
  let call := single_call f index k in
  let start := (sigma,Running call K (starting f M)) in
  let target := (sigma,ends (fun _ => k) K u r) in
  let here := at_host i sigma own entry call K in
  let ready := response_point (actual i) sigma own saved (fun _ => k) K r 0 in
  let stored := term_store f M in
  let before := Site (terms f) 0 (autos stored) (blocks stored) 0 0 in
  let after := Site (terms f) 0 (autos stored) (blocks full) (operation full) (asked full) in
  let denial := serve (actual i) (S (S f)) 0 term_need in
  requests es = [(S (S f),0,term_need)] /\
  through_call i start (table_reply i base) es target /\ client_at i ready target /\
  walk segment event segment_step (AtSite before here) physical (AtClient after ready) /\
  Forall defined physical /\ requests physical = requests es /\
  truns (actual i) kernel_special (literal_site stored M f index) physical
    [Acquired (S (S f)) term_need denial] (table_end full answer) /\
  client full = State [] (next u) /\ memory (autos full) = memory (starting f M) /\
  match denial with
  | Some err => answer = Thrown err /\ blocks full = blocks stored
  | None =>
      answer = Normal (made_answer 1) /\ next (blocks full) = 2 /\
      exists t, natural_table T_terms full 0 0 t [ix] /\
        rows t = [(V_index ix,V_wide 1)] /\ cells t = [1]
  end.

Lemma closed_term : forall E x es ns h r,
  truns E kernel_special x es ns (lands TReturn [] h r) ->
  truns E kernel_special x (es ++ [exit_event r]) ns (table_end h r).
Proof.
  intros * Run. rewrite <- app_nil_r with (l := ns).
  eapply truns_trans; [exact Run|]. destruct r;
    refine (TNext _ _ _ _ _ [] _ _ _ _); [reflexivity|constructor|reflexivity|constructor].
Qed.

Theorem singleton_member : forall i base sigma own entry M f K index ix k,
  let c := single_call f index k in
  let src := (sigma,Running c K (starting f M)) in
  NativeCxxLogic.below f M -> fetch M index = Some (V_index ix) -> fits_index ix ->
  client_at i (at_host i sigma own entry c K) src ->
  let '(u,r) := single_result i M f ix in
  exists es saved physical full answer,
    term_delivery i base sigma own entry M f K index ix k u r es saved physical full answer.
Proof.
  intros * Low Ix Fit Client.
  set (n := S (S f)). set (U := starting f M).
  set (B := blocks (placed (table_object Leaf) (header_storage n))).
  set (H := memory U). set (stored := term_store f M).
  assert (Natural : natural_table T_terms stored 0 0 Leaf []).
  { destruct (divisions_header (header_storage n) (NativeCxxLogic.below_nil 0)) as [Table Bound].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact Table|].
    split; [|exact Bound]. split; [reflexivity|]. split; constructor. }
  assert (Map : map_at T_terms (rows Leaf) 0 (State H n) (terms f)).
  { exists (enc_expression [] 0). split; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|].
    split; [now left|reflexivity]. }
  assert (Own : own_object (terms f)).
  { split; [reflexivity|]. constructor; [eexists; reflexivity|constructor]. }
  assert (Key : fetch H index = Some (V_index ix)).
  { unfold H,U. cbn [tick born memory next]. rewrite NativeCxxLogic.fetch_there; [exact Ix|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Ix Low)). }
  assert (Wide : fits_wide 1) by (unfold fits_wide; lia).
  destruct (NativeUnrTableNaturalInsert.insert_segment i base (autos stored) T_terms sigma own entry
    (fun _ => k) K H n (memory B) (next B) 0 0 0 0 Leaf [] 0 (terms f) index ix 137
    [RVal (V_wide 1)] (V_wide 1) (V_wide 1) Natural Map Own Key Fit
    (NativeUnrTableNaturalInsert.EmplaceValue T_terms H _ (simple_wide _ Wide))
    (wide_coerces _ Wide) Client)
    as (full & answer & es & physical & ns & saved & N & d & r & t & keys & version &
       Walk & Safe & Price & Equal & Autos & Later & Op & Part & Clock & Time & Charged &
       Through & Back & Tbl & Next & Written & Body & Put & tail & Trace & Text).
  destruct (fresh_coefficient (actual i) [] H n B 0 ix 1 ns full answer Put)
    as (Charge & ClientClock & Held & Result).
  rewrite Charge in Body. pose proof (closed_term _ _ _ _ _ _ Body) as Exit.
  pose proof (coefficient_passage (actual i) U f index ix (RVal (V_wide 1)) 1
    (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Key Fit (or_introl eq_refl) Wide) as Source.
  unfold coefficient_result in Source.
  change (next U) with n in Source. change (memory U) with H in Source.
  unfold single_result. change (S (S f)) with n.
  change [Row (i_key T_terms) (i_value T_terms)] with term_need.
  destruct (serve (actual i) n 0 term_need) as [err|] eqn:Serve.
  2: unfold H,U in Source; cbn [memory tick born] in Source;
       rewrite NativeUnrTableTree.update_cons_eq in Source.
  all: destruct (stopped_table _ _ _ _ _ _ _ _ _ _ _ _ Source Text) as (Eq & -> & Paid);
    injection Eq as -> ->.
  all: exists es,(at_clock saved (S n)),(physical ++ [exit_event answer]),full,answer.
  all: unfold term_delivery; cbv zeta; fold n; rewrite Serve;
    split; [rewrite Trace; exact Paid|]; split; [exact Through|]; split; [exact Back|];
    split; [exact Walk|]; split; [exact Safe|]; split; [exact (eq_sym Price)|];
    exact (conj Exit (conj ClientClock (conj Held Result))).
Qed.
