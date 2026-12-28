(* The returned difference feeds constrain while both local slots remain live.
   Subtraction diagnostics and exceptions skip the second call. *)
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
From CppL Require Import NativeUnrTableRegistrationInput NativeUnrTableRegistrationBound NativeUnrTableBuildConstrain
  NativeUnrTableBuildPrefixExit NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathConvertScope.
From CppL Require Import NativeUnrTablePathBeforeText.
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
Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Definition before_effect E a M g H cs x y m ready d (prior : ending rv) cost c N result :=
  match prior with
  | Thrown e => cost = [] /\ c = d /\ result = Thrown e /\ N = M
  | Normal (RVal (VExp _ _ true v)) =>
      exists start slot full t keys rs,
        ready = ready_header start slot /\ v = enc_expression rs (x-y) /\ fits_wide (x-y) /\
        natural_table T_terms full slot 0 t keys /\ transferred E full slot t rs (x-y) /\
        difference_installed E full slot t (x-y) /\
        released E (difference_store full slot t) (difference_slot full) t
          (NativeUnrTableRegistrationReads.outcome_of result) /\
        constraint_recorded a M g H cs (kept_pairs rs) (x-y+m)%Z N result
  | Normal v =>
      exists msg,
        (msg = overflow_text \/ msg = constant_message) /\ v = diagnostic_value msg /\
        cost = diagnostic_cost (S d) msg /\ c = S (S d) /\ result = constraint_failure E (S d) msg /\ N = M
  end.

Definition before_done i u sigma own h M n a p q g H cs x y m d prior history ready ret K :=
  let B := factor_memory n m M in let F := result_stack n ret K in
  let k := before_after a p q n in
  let origin := (sigma,ends k F (State B d) prior) in
  let initial := response_point (actual i) sigma own h k F prior 0 in
  exists es events final c N result,
    let target := (sigma,ends ret K (State N c) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    physical_path initial events finish /\
    requests events = requests es /\ through_call i origin (table_reply i u) es target /\
    client_at i finish target /\ charged (actual i) result (requests (history ++ es)) /\
    before_effect (actual i) a M g H cs x y m ready d prior (requests es) c N result.

Lemma before_diagnostic : forall i u sigma own h M n a p q g H cs x y m d msg history ready ret K,
  let N := factor_memory n m M in let F := result_stack n ret K in
  let cmd := before_after a p q n (diagnostic_value msg) in
  let origin := (sigma,Running cmd F (State N d)) in let initial := at_host i sigma own h cmd F in
  msg = overflow_text \/ msg = constant_message -> client_at i initial origin ->
  before_done i u sigma own h M n a p q g H cs x y m d (Normal (diagnostic_value msg)) history ready ret K.
Proof.
  intros * Which At.
  assert (Nonempty : msg <> "") by (destruct Which as [-> | ->]; discriminate).
  assert (Before : through_call i origin (table_reply i u) [] origin)
    by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
  set (r := constraint_failure (actual i) (S d) msg).
  destruct (client_progress i origin [] u sigma own h cmd F N d ret K (State M (S (S d))) r
    (diagnostic_cost (S d) msg) Before At (before_error _ _ _ _ _ _ _ _ _ _ _ Nonempty))
    as (es & events & final & Cost & Paid & Walk & Through & Back).
  exists es,events,final,(S (S d)),M,r. split; [now apply physical_client|].
  split; [now rewrite Cost|]. split; [exact Through|]. split; [exact Back|]. split.
  - apply paid_tail. rewrite Cost. unfold r,constraint_failure.
    destruct (serve (actual i) (S d) 0 [Text (String.length msg)]) as [err|] eqn:Denied.
    + intros e Eq _. injection Eq as <-. do 3 eexists. split; [left; reflexivity|exact Denied].
    + intros e Bad; discriminate.
  - exists msg. exact (conj Which (conj eq_refl (conj Cost (conj eq_refl (conj eq_refl eq_refl))))).
Qed.

Lemma before_continue : forall i u sigma own h M n a p q g H cs lhs x y m d prior history ready ret K,
  let B := factor_memory n m M in let F := result_stack n ret K in
  let k := before_after a p q n in
  let origin := (sigma,ends k F (State B d) prior) in
  let initial := response_point (actual i) sigma own h k F prior 0 in
  a < n -> n < d -> lookup a M = Some (Cell g (around H cs)) ->
  fits_wide m -> charged (actual i) prior (requests history) ->
  after_copy (actual i) (S n) lhs x y ready prior ->
  client_at i initial origin ->
  before_done i u sigma own h M n a p q g H cs x y m d prior history ready ret K.
Proof.
  intros * Early Past Get Fit Charge After At.
  destruct prior as [v|err].
  2: { assert (Before : through_call i origin (table_reply i u) [] origin)
         by (apply keep_course; [constructor|intros [Bad|Bad]; discriminate]).
       destruct (response_progress i origin [] u sigma own h k F B d (Thrown err)
         ret K (State M d) (Thrown err) [] Before At (linear_throw _ _ _ _ _ _ _ _))
         as (es & events & final & Cost & Paid & Walk & Through & Back).
       exists es,events,final,d,M,(Thrown err). split; [now apply physical_client|].
       split; [now rewrite Cost|]. split; [exact Through|]. split; [exact Back|]. split.
       - unfold requests in *. now rewrite flat_map_app,Cost,app_nil_r.
       - exact (conj Cost (conj eq_refl (conj eq_refl eq_refl))). }
  unfold after_copy in After. destruct (copy_refusal _ _ _ _); [discriminate|].
  destruct After as (start & slot & full & t & keys & rs & Ready & Table & Held & Outcome & Exit).
  destruct Outcome as [[Wide ->]|[->|[_ ->]]].
  2,3: eapply before_diagnostic; [auto|exact At].
  destruct Exit as (z & Equal & Transfer).
  assert (Kz : z = (x-y)%Z) by (unfold enc_expression in Equal; congruence). subst z.
  destruct (install_difference _ _ _ _ _ _ _ Table Transfer) as (Move & Terms & Bound).
  set (L := held_sub d rs (x-y) B). set (stack := linear_stack d n ret K).
  set (D := shed_header slot full).
  assert (Stored : lookup a L = Some (Cell g (around H cs)))
    by (unfold L,held_sub,B,factor_memory; rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia;exact Get).
  assert (Read : fetch L (difference_at d) = Some (enc_expression rs (x-y))).
  { unfold L,held_sub,fetch. cbn [difference_at extend root at_cell].
    rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  destruct (reads_client i u sigma own _ _ _ _ _ _
    (before_use (actual i) M n a p q m d rs (x-y) ret K g H cs Early Past Fit Get) h At)
    as (pre & out & front & First & No & Free & Begin & Link).
  destruct (constrain_invoked i u sigma own front stack L (S (S d)) a (difference_at d) rs (x-y)
    (RVal (V_wide m)) m before_end D t g H cs Stored Read eq_refl Terms Bound Wide Fit Link)
    as (N & c & r & es & events & saved & Path & Same & Through & Back & Paid & Later & Recorded).
  destruct (before_leave (actual i) M n d m rs (x-y) ret K c r a g H cs _ _ N Early Past Recorded)
    as (Q & Kept & Text).
  destruct (response_progress i _ es u sigma own saved before_end stack N c r ret K (State Q c) r [] Through Back Text)
    as (more & tail & final & Priced & Cost & Walk & Trace & Linked).
  exists (pre ++ es ++ more),(out ++ events ++ tail),final,c,Q,r.
  split; [eapply physical_join; [exact First|eapply physical_join; [exact Path|now apply physical_client]]|].
  split; [unfold requests in *;now rewrite !flat_map_app,No,Free,Same,Cost,Priced|].
  split.
  { apply keep_course; [eapply course_app; [exact (proj1 Begin)|exact (proj1 Trace)]|].
    destruct r;intros [Bad|Bad];discriminate Bad. }
  split; [exact Linked|]. split.
  { apply paid_tail. apply paid_tail. unfold requests in *. now rewrite flat_map_app,Priced,app_nil_r. }
  exists start,slot,full,t,keys,rs. split; [exact Ready|]. split; [reflexivity|]. split; [exact Wide|].
  split; [exact Table|]. split; [exact Transfer|]. split; [exact Move|]. split; [|exact Kept].
  pose proof (local_header D t rs Terms (unique_terms _ _ _ Terms) Bound) as Placed.
  refine (release_result _ _ _ _ _ rs _ Placed _).
  split; [exact (NativeKernelOrderedTableRotate.nodes_in_cons _ _ _ _ _ (proj1 Terms) Bound)|exact (proj2 Terms)].
Qed.

Definition before_update a M g H cs z N (result : ending rv) :=
  match result with
  | Normal v =>
      (v = accepted VUnit /\ exists rows,
         N = update a (Cell (S g) (around H (cs ++ [constraint_value (kept_pairs rows) z]))) M) \/
      (exists msg, (msg = overflow_text \/ msg = constant_message) /\
         v = rejected (NativeKernelSubtractDiagnostic.malformed msg) /\ N = M)
  | Thrown _ => N = M
  end.

Lemma before_recorded : forall E a M g H cs n lhs x y m ready d prior cost c N result,
  after_copy E n lhs x y ready prior ->
  before_effect E a M g H cs x y m ready d prior cost c N result ->
  before_update a M g H cs (x-y+m) N result.
Proof.
  intros * After End. destruct prior as [v|e].
  2: { destruct End as (_ & _ & -> & ->). reflexivity. }
  unfold after_copy in After. destruct (copy_refusal _ _ _ _); [discriminate|].
  destruct After as (start & slot & full & t & keys & rs & _ & _ & _ & Out & _).
  destruct Out as [[Wide ->]|[->|[_ ->]]].
  2,3: destruct End as (msg & Which & _ & _ & _ & -> & ->);
    unfold constraint_failure; destruct (serve _ _ _ _); [reflexivity|right;exists msg;now split].
  destruct End as (head & q & h & tree & ks & ys & _ & _ & _ & _ & _ & _ & _ & Post).
  destruct result as [out|err]; [|exact Post].
  destruct Post as [(-> & _ & _ & ->)|[-> ->]].
  - left. split; [reflexivity|now exists ys].
  - right. exists constant_message. split; [now right|now split].
Qed.

Theorem before_invoked : forall i u sigma own h K M n a p q lhs rhs x y arg kind m ret
    store vs left right D g H cs,
  let cmd := Invoke 456 [RLoc (at_cell a);RLoc p;RLoc q;arg] ret in
  let origin := (sigma,Running cmd K (State M n)) in let initial := at_host i sigma own h cmd K in
  lookup a M = Some (Cell g (around H cs)) ->
  fetch M p = Some (enc_expression lhs x) -> fetch M q = Some (enc_expression rhs y) ->
  NativeCxxLogic.gives M arg (VInt kind m) -> fits_wide m -> fits_wide y ->
  spot_fetch store vs = Some (expression_at left x) ->
  holds_terms (memory (blocks store)) left lhs ->
  NativeCxxLogic.below (next (blocks store)) (memory (blocks store)) ->
  holds_terms (memory (blocks D)) right rhs ->
  NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  client_at i initial origin ->
  exists ready es events final c Q result,
    let target := (sigma,ends ret K (State Q c) result) in
    let finish := response_point (actual i) sigma own final ret K result 0 in
    copied_to (actual i) (at_clock store (S n)) vs left lhs x ready /\
    physical_path initial events finish /\ requests events = requests es /\
    through_call i origin (table_reply i u) es target /\ client_at i finish target /\
    charged (actual i) result (requests es) /\
    before_update a M g H cs (x-y+m) Q result /\
    exists prior d middle first pre steps tail,
      let after := before_after a p q n in let F := result_stack n ret K in
      let src := (sigma,ends after F (State (factor_memory n m M) d) prior) in
      let point := response_point (actual i) sigma own middle after F prior 0 in
      es = first ++ steps /\ events = pre ++ tail /\
      physical_path initial pre point /\ physical_path point tail finish /\ requests pre = requests first /\
      through_call i origin (table_reply i u) first src /\ client_at i point src /\
      after_copy (actual i) (S n) lhs x y ready prior /\
      before_effect (actual i) a M g H cs x y m ready d prior (requests steps) c Q result.
Proof.
  intros * Get Left Right Arg Fit Y Read Lhs Low Rhs Bound At.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  set (N := factor_memory n m M). set (F := result_stack n ret K).
  set (after := before_after a p q n).
  destruct (reads_client i u sigma own _ _ _ _ _ _
    (before_start (actual i) M n a p q lhs rhs x y arg kind m ret K Left Right Arg Fit) h At)
    as (prefix & first & h' & Walk & Free & Empty & Pre & Next).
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
    as (ready & history & calls & middle & d & prior & Copy & Passed & Same & Through & Link & Paid & Outcome).
  assert (Past : n < d).
  { destruct prior; refine (proj1 (proj2 (course_interval _ _ _ _ _ (proj1 Through) _)));
    intros [Bad|Bad];discriminate Bad. }
  destruct (before_continue i u sigma own middle M n a p q g H cs lhs x y m d prior history ready ret K
    (Below _ _ Get) Past Get Fit Paid Outcome Link) as
    (steps & tail & final & c & Q & result & Exit & Match & Last & Back & Cost & Effect).
  pose proof (physical_join _ _ _ _ _ Walk Passed) as Path.
  pose proof (charges_app _ _ _ _ (eq_trans Empty (eq_sym Free)) Same) as PrefixCost.
  assert (SoFar : through_call i origin (table_reply i u) (prefix ++ history)
      (sigma,ends after F (State N d) prior)).
  { apply keep_course; [eapply course_app; [exact (proj1 Pre)|exact (proj1 Through)]
      |intros [Bad|Bad]; destruct prior; discriminate]. }
  exists ready,((prefix ++ history) ++ steps),((first ++ calls) ++ tail),final,c,Q,result.
  split; [exact Copy|]. split; [exact (physical_join _ _ _ _ _ Path Exit)|].
  split; [now apply charges_app|]. split.
  { apply keep_course; [eapply course_app; [exact (proj1 SoFar)|exact (proj1 Last)]
      |intros [Bad|Bad]; destruct result; discriminate]. }
  split; [exact Back|]. split; [rewrite <- app_assoc; now apply paid_tail|].
  split; [exact (before_recorded _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Outcome Effect)|].
  exists prior,d,middle,(prefix ++ history),(first ++ calls),steps,tail.
  split; [reflexivity|]. split; [reflexivity|].
  exact (conj Path (conj Exit (conj PrefixCost (conj SoFar (conj Link (conj Outcome Effect)))))).
Qed.
