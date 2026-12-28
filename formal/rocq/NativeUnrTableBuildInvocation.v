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
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleTurn.
From CppL Require Import NativeUnrTableScaleText NativeUnrTableSubtractCopy NativeUnrTableSubtractInvocation.
From CppL Require NativeUnrTableRegistrationRange.
From CppL Require Import NativeUnrTableFinishText.
From CppL Require Import NativeUnrTableBuildText NativeUnrTableBuildOwner NativeUnrTableFinishInvocation
  NativeUnrTableRegistrationOwnership NativeUnrTableSubtractRelease.
From CppL Require NativeKernelOrderedTableRemovePure NativeUnrTableRegistrationReads.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Definition linear_effect E ready a x y m (prior : ending rv) cost c result initial events finish
    (path : physical_path initial events finish) :=
  match prior with
  | Thrown e => cost = [] /\ c = a /\ result = Thrown e
  | Normal (RVal (VExp _ _ true v)) =>
      exists start slot full t keys rs,
        let plan := linear_plan E a rs (x-y) m in
        ready = ready_header start slot /\ v = enc_expression rs (x-y) /\ fits_wide (x-y) /\
        natural_table T_terms full slot 0 t keys /\ transferred E full slot t rs (x-y) /\
        cost = fst plan /\ (c,result) = snd plan /\ finish_answer (kept_pairs rs) (x-y+m) result /\
        difference_consumed E full slot t (x-y) a result initial events finish path
  | Normal v =>
      exists msg,
        (msg = overflow_text \/ msg = constant_message) /\ v = diagnostic_value msg /\
        cost = diagnostic_cost (S a) msg /\ c = S (S a) /\ result = reported_constraint E (S a) msg
  end.

Definition linear_done i u sigma own h M n this p q x y m a prior history ready ret K :=
  let N := factor_memory n m M in let F := result_stack n ret K in
  let k := linear_after this p q n in
  let origin := (sigma,ends k F (State N a) prior) in
  let initial := response_point (actual i) sigma own h k F prior 0 in
  exists es events final c result,
    let target := (sigma,ends ret K (State M c) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    exists path : physical_path initial events finish,
    requests events = requests es /\ through_call i origin (table_reply i u) es target /\
    client_at i finish target /\ charged (actual i) result (requests (history ++ es)) /\
    linear_effect (actual i) ready a x y m prior (requests es) c result initial events finish path.

Lemma linear_diagnostic : forall i u sigma own h M n this p q x y m a msg history ready ret K,
  let N := factor_memory n m M in let F := result_stack n ret K in
  let cmd := linear_after this p q n (diagnostic_value msg) in
  let origin := (sigma,Running cmd F (State N a)) in
  let initial := at_host i sigma own h cmd F in
  msg = overflow_text \/ msg = constant_message ->
  client_at i initial origin ->
  linear_done i u sigma own h M n this p q x y m a (Normal (diagnostic_value msg)) history ready ret K.
Proof.
  intros * Which At.
  assert (Nonempty : msg <> "") by (destruct Which as [-> | ->]; discriminate).
  assert (Before : through_call i origin (table_reply i u) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  set (r := reported_constraint (actual i) (S a) msg).
  destruct (client_progress i origin [] u sigma own h cmd F N a ret K (State M (S (S a))) r
    (diagnostic_cost (S a) msg) Before At (linear_error _ _ _ _ _ _ _ _ _ _ _ Nonempty))
    as (es & events & final & Cost & Paid & Walk & Through & Back).
  exists es,events,final,(S (S a)),r,(physical_client _ _ _ Walk).
  split; [now rewrite Cost|]. split; [exact Through|]. split; [exact Back|]. split.
  - apply paid_tail. rewrite Cost. unfold r,reported_constraint.
    destruct (serve (actual i) (S a) 0 [Text (String.length msg)]) as [err|] eqn:Denied.
    + intros e Eq _. injection Eq as <-. do 3 eexists. split; [left; reflexivity|exact Denied].
    + intros e Bad; discriminate.
  - exists msg. exact (conj Which (conj eq_refl (conj Cost (conj eq_refl eq_refl)))).
Qed.

Lemma linear_continue : forall i u sigma own h M n this p q lhs x y m a prior history ready ret K,
  let N := factor_memory n m M in let F := result_stack n ret K in
  let k := linear_after this p q n in
  let origin := (sigma,ends k F (State N a) prior) in
  let initial := response_point (actual i) sigma own h k F prior 0 in
  fits_wide m -> charged (actual i) prior (requests history) ->
  after_copy (actual i) (S n) lhs x y ready prior ->
  client_at i initial origin ->
  linear_done i u sigma own h M n this p q x y m a prior history ready ret K.
Proof.
  intros * Fit Charge After At.
  destruct prior as [v|err].
  2: { assert (Before : through_call i origin (table_reply i u) [] origin)
         by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
       destruct (response_progress i origin [] u sigma own h k F N a (Thrown err)
         ret K (State M a) (Thrown err) [] Before At (linear_throw _ _ _ _ _ _ _ _))
         as (es & events & final & Cost & Paid & Walk & Through & Back).
       exists es,events,final,a,(Thrown err),(physical_client _ _ _ Walk).
       split; [now rewrite Cost|]. split; [exact Through|]. split; [exact Back|]. split.
       - unfold requests in *. now rewrite flat_map_app,Cost,app_nil_r.
       - exact (conj Cost (conj eq_refl eq_refl)). }
  unfold after_copy in After. destruct (copy_refusal _ _ _ _); [discriminate|].
  destruct After as (start & slot & full & t & keys & rs & Ready & Table & Held & Outcome & Exit).
  destruct Outcome as [[Wide ->]|[->|[_ ->]]].
  2,3: eapply linear_diagnostic; [auto|exact At].
  destruct Exit as (z & Equal & Transfer).
  assert (Kz : z = (x-y)%Z) by (unfold enc_expression in Equal; congruence).
  subst z.
  destruct (use_difference i u sigma own h M n this p q m a rs (x-y) ret K full slot t keys
    Table Transfer Wide Fit At) as (es & events & final & path & Same & Exact & Run & Linked & Paid & Good & Clean).
  set (plan := linear_plan (actual i) a rs (x-y) m).
  exists es,events,final,(fst (snd plan)),(snd (snd plan)),path.
  split; [exact Same|]. split; [exact Run|]. split; [exact Linked|]. split; [now apply paid_tail|].
  exists start,slot,full,t,keys,rs. split; [exact Ready|]. split; [reflexivity|]. split; [exact Wide|].
  split; [exact Table|]. split; [exact Transfer|]. split; [exact Exact|]. split; [symmetry; apply surjective_pairing|].
  exact (conj Good Clean).
Qed.

(* The call site is a method, while both arithmetic helpers are static.
   The margin occupies the outer slot across both helpers. The inner
   expected remains live until the second call has returned or thrown. *)
Theorem linear_invoked : forall i u sigma own h K M n this p q lhs rhs x y arg kind m ret
    store vs left right D,
  let cmd := Invoke 460 [RLoc this;RLoc p;RLoc q;arg] ret in
  let origin := (sigma,Running cmd K (State M n)) in
  let initial := at_host i sigma own h cmd K in
  fetch M p = Some (enc_expression lhs x) -> fetch M q = Some (enc_expression rhs y) ->
  NativeCxxLogic.gives M arg (VInt kind m) -> fits_wide m -> fits_wide y ->
  spot_fetch store vs = Some (expression_at left x) ->
  holds_terms (memory (blocks store)) left lhs ->
  NativeCxxLogic.below (next (blocks store)) (memory (blocks store)) ->
  holds_terms (memory (blocks D)) right rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  client_at i initial origin ->
  exists ready es events final c result,
    let target := (sigma,ends ret K (State M c) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    copied_to (actual i) (at_clock store (S n)) vs left lhs x ready /\
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) result (requests es) /\
    exists prior a middle first pre steps tail,
      let after := linear_after this p q n in let F := result_stack n ret K in
      let src := (sigma,ends after F (State (factor_memory n m M) a) prior) in
      let point := response_point (actual i) sigma own middle after F prior 0 in
      exists path : physical_path point tail finish,
      es = first ++ steps /\ events = pre ++ tail /\
      physical_path initial pre point /\ requests pre = requests first /\
      through_call i origin (table_reply i u) first src /\ client_at i point src /\
      after_copy (actual i) (S n) lhs x y ready prior /\
      linear_effect (actual i) ready a x y m prior (requests steps) c result point tail finish path.
Proof.
  intros * Left Right Arg Fit Y Read Lhs Low Rhs Bound At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  set (N := factor_memory n m M). set (F := result_stack n ret K).
  set (after := linear_after this p q n). set (sub := Invoke 462 [RLoc p;RLoc q] after).
  assert (Before : through_call i origin (table_reply i u) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  destruct (client_progress i origin [] u sigma own h cmd K M n (fun _ => sub) F
    (State N (S n)) (Normal (RVal VUnit)) [] Before At
    (linear_prefix (actual i) M n this p q lhs rhs x y arg kind m ret K Left Right Arg Fit))
    as (prefix & first & h' & Free & Empty & Walk & Pre & Next).
  assert (Left' : fetch N p = Some (enc_expression lhs x)).
  { unfold N,factor_memory. rewrite NativeCxxLogic.fetch_there; [exact Left|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Left Below)). }
  assert (Right' : fetch N q = Some (enc_expression rhs y)).
  { unfold N,factor_memory. rewrite NativeCxxLogic.fetch_there; [exact Right|].
    exact (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Right Below)). }
  assert (Updated : spot_fetch (at_clock store (S n)) vs = Some (expression_at left x)).
  { destruct store. unfold at_clock,with_client. rewrite fetch_clock. exact Read. }
  destruct (subtract_invoked i u sigma own h' F N (S n) p q lhs rhs x y after
    (at_clock store (S n)) vs left right D Left' Right' Updated eq_refl Lhs Low Rhs Bound Y Next)
    as (ready & history & calls & middle & a & prior & Copy & Passed & Same & Through & Link & Paid & Outcome).
  destruct (linear_continue i u sigma own middle M n this p q lhs x y m a prior history ready ret K
    Fit Paid Outcome Link) as (steps & tail & final & c & result & path & Match & Last & Back & Cost & Effect).
  pose proof (physical_join _ _ _ _ _ (physical_client _ _ _ Walk) Passed) as Path.
  pose proof (charges_app _ _ _ _ (eq_trans Empty (eq_sym Free)) Same) as PrefixCost.
  assert (SoFar : through_call i origin (table_reply i u) (prefix ++ history)
      (sigma,ends after F (State N a) prior)).
  { apply keep_course; [eapply course_app; [exact (proj1 Pre)|exact (proj1 Through)]
      |intros [Bad|Bad]; destruct prior; discriminate]. }
  exists ready,((prefix ++ history) ++ steps),((first ++ calls) ++ tail),final,c,result.
  split; [exact Copy|]. split; [exact (physical_join _ _ _ _ _ Path path)|].
  split; [now apply charges_app|]. split.
  { apply keep_course; [eapply course_app; [exact (proj1 SoFar)|exact (proj1 Last)]
      |intros [Bad|Bad]; destruct result; discriminate]. }
  split; [exact Back|]. split; [rewrite <- app_assoc; now apply paid_tail|].
  exists prior,a,middle,(prefix ++ history),(first ++ calls),steps,tail,path.
  split; [reflexivity|]. split; [reflexivity|].
  exact (conj Path (conj PrefixCost (conj SoFar (conj Link (conj Outcome Effect))))).
Qed.
