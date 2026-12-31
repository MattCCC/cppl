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
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit
  NativeUnrTableBuildPrefixFlow NativeUnrTableBuilder NativeUnrTablePathFind NativeUnrTableCache.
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
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Abbreviation sleeping a M n := (memory (frame_at a M n false)).

(* Builder::value retains the same physical cache while its scope
   consumes a level and introduces normalized and key. *)
Definition cache_link a M B m cq gq t :=
  table_in B cq gq t /\ NativeCxxLogic.below m B /\
  exists rs, values_kept B t rs /\ fetch M (values_field a) = Some (map_value T_values rs).

Theorem cache_birth : forall E h M a pc pl q first count,
  let c := next (blocks h) in
  let B := blocks (placed (table_object Leaf) h) in
  let vars := empty_builder pc pl q first count in
  NativeCxxLogic.below c (memory (blocks h)) ->
  truns E kernel_special (TRunning (TCall false T_values 127 [] TReturn) [] h)
    [Action Control; Action Control] [] (TRunning (TReturn (HVal (table_object Leaf))) [] h) /\
  cache_link a (memory (born vars (State M a))) (memory B) (next B) c 0 Leaf.
Proof.
  intros * Below. split; [apply default_member_run|].
  destruct (divisions_header h Below) as [Table Bound].
  split; [exact Table|]. split; [exact Bound|].
  exists []. split; [apply values_kept_empty|].
  unfold fetch. change (root (values_field a)) with a.
  cbn [born memory next lookup]. now rewrite Nat.eqb_refl.
Qed.

Lemma scoped_cache : forall a M n N r f w s v ds limits G St B m cq gq t,
  let idx := key_cell v f in
  let L := prepared_memory (frame_heap a N n) f w s v in
  a < n -> S (S n) <= f -> f < idx ->
  took_level a M (S r) N ->
  NativeKernelLinear.builder_at L a ds limits G r St ->
  cache_link a M B m cq gq t ->
  exists rs g, values_kept B t rs /\
    map_at T_values rs g (State L (S idx)) (values_field a).
Proof.
  intros * Low Time Bound Took Builder (_ & _ & rs & Held & Read).
  assert (Field : fetch L (values_field a) = Some (map_value T_values rs)).
  { unfold L,prepared_memory,norm_memory,frame_at,born. cbn [memory next].
    rewrite !NativeCxxLogic.fetch_there by (change (root (values_field a)) with a; unfold idx in *; lia).
    rewrite (plain_sibling (values_field a) (NativeKernelLinearRanges.fuel_place a)
      _ _ _ _ eq_refl eq_refl eq_refl Took). exact Read. }
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & _).
  assert (Map : map_at T_values (map value_row xt) g (State L (S idx)) (values_field a)).
  { eexists. split; [exact Look|]. split; [left; reflexivity|reflexivity]. }
  pose proof (map_fetch _ _ _ _ _ Map) as Old. cbn [memory] in Old. rewrite Field in Old.
  injection Old as Eq. exists rs,g. split; [exact Held|]. now rewrite Eq.
Qed.

Definition cache_answer (r : ending rv) :=
  match r with Normal v => Normal (CReturn v) | Thrown e => Thrown e end.

Lemma answered_cache : forall E M a g B m op j t d res n r,
  decision E M a g B m op j t d res n r ->
  (exists ix, res = Normal (ix,false) /\ n = S (S d) /\ r = Normal CNext) \/
  (exists result, r = cache_answer result /\
    match result with
    | Normal v => exists ix ys x, res = Normal (ix,true) /\ v = successful ys x
    | Thrown _ => True
    end).
Proof.
  intros * Case. destruct res as [[ix [|]]|e].
  - right. destruct Case as (node & name & te & ys & x & final & _ & _ & _ & _ & _ & _ & ->).
    unfold cache_result. destruct (copy_refusal E (S (S d)) ys x).
    + exists (Thrown e). now split.
    + exists (Normal (successful ys x)). split; [reflexivity|]. exists ix,ys,x. now split.
  - left. exists ix. exact (conj eq_refl Case).
  - right. exists (Thrown e). exact (conj (proj2 Case) I).
Qed.

Definition continue_value i origin policy history first sigma own M k K c r (prefix : list event) :=
  exists es events final,
    let target := (sigma,ends k K (State M c) r) in
    let finish := response_point (actual i) sigma own final k K r 0 in
    (exists after, events = prefix ++ after) /\ physical_path first events finish /\ requests events = requests es /\
    through_call i origin (table_reply i policy) (history ++ es) target /\
    client_at i finish target /\ charged (actual i) r (requests (history ++ es)).

Lemma release_cached : forall i origin policy history first sigma own last a M n N r f c w s v k K
    answer env head fs prefix,
  let L := prepared_memory (frame_heap a N n) f w s v in
  let F := prepared_stack f (key_cell v f) (division_stack n k K) in
  let ret := cache_continue env (prepared_exit n) in
  let result := cache_answer answer in
  let stage := step_client i sigma own last ret F result in
  let now := (sigma,step_finish ret F (State L c) result) in
  a < n -> NativeKernelLinear.level_at N a r ->
  assign false N (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some M ->
  (exists after, fs = prefix ++ after) -> physical_path first fs stage -> requests fs = requests head ->
  through_call i origin (table_reply i policy) (history ++ head) now ->
  client_at i stage now -> charged (actual i) result (requests head) ->
  continue_value i origin policy history first sigma own M k K c answer prefix.
Proof.
  intros * Low Level Put (after & Emit) Walk Price Run End Cost.
  pose proof (release_prepared (actual i) a N n M r f c w s v k K answer Low Level Put) as Tail.
  assert (Before : through_call i origin (table_reply i policy) (history ++ head)
    (sigma,ends (fun v => prepared_exit n (CReturn v)) F (State L c) answer)).
  { destruct answer; exact Run. }
  assert (At : client_at i (response_point (actual i) sigma own last (fun v => prepared_exit n (CReturn v)) F answer 0)
    (sigma,ends (fun v => prepared_exit n (CReturn v)) F (State L c) answer)).
  { destruct answer; exact End. }
  destruct (response_progress i origin _ policy sigma own last _ F L c answer k K (State M c) answer []
    Before At Tail) as (es & events & final & Free & Empty & Steps & Together & Linked).
  exists (head ++ es),(fs ++ events),final. split.
  { exists (after ++ events). rewrite Emit, app_assoc. reflexivity. }
  split.
  - eapply physical_join; [exact Walk|apply physical_client; destruct answer; exact Steps].
  - split; [apply charges_app; [exact Price|now rewrite Empty]|].
    rewrite app_assoc. split; [exact Together|]. split; [exact Linked|].
    unfold requests in Free |- *. rewrite flat_map_app,Free,app_nil_r.
    apply paid_tail. destruct answer; [intros err Bad; discriminate|].
    intros err Eq Failure. injection Eq as <-. exact (Cost _ eq_refl Failure).
Qed.

Definition cache_progress i origin history first own M N n a term ty ds limits G r St f w s v k K
    A B m op j cq gq t :=
  let key := key_cell v f in
  let L := prepared_memory (frame_heap a N n) f w s v in
  let F := prepared_stack f key (division_stack n k K) in
  let env := prepared_env a term ty n f key in
  let tail := cache_missing env (prepared_exit n) in
  exists plan tau full physical res g d result before prefix,
    let start := Site (values_field a) cq A (State B m) op j in
    let finish := Site (values_field a) cq A (blocks full) (operation full) (asked full) in
    let c := next (client full) in
    (exists p q,
      physical_path first before p /\
      walk segment event segment_step (AtSite start p) prefix (AtClient finish q)) /\
    blocks full = State B m /\ memory (autos full) = L /\ S key <= c /\ c <= d /\
    ends_alike t (stamped g (values_field a)) physical (found_at t g (values_field a) res) /\
    decision (actual i) L a g B m (operation full) (asked full) t c res d result /\
    cache_read St w s v result /\
    ((exists ix es fs last,
        let target := (tau,Running tail F (State L d)) in
        let dest := at_host i tau own last tail F in
        res = Normal (ix,false) /\ d = S (S c) /\ result = Normal CNext /\
        (exists after, fs = before ++ prefix ++ after) /\
        physical_path first fs dest /\ requests fs = requests es /\
        through_call i origin (table_reply i plan) (history ++ es) target /\ client_at i dest target /\
        NativeKernelLinear.builder_at L a ds limits G r St /\ cache_link a L B m cq gq t /\
        fetch L (at_cell key) = Some (enc_typed w s v) /\ fetch L (at_cell f) = Some (norm_value v)) \/
     (exists answer, result = cache_answer answer /\
        continue_value i origin plan history first tau own M k K d answer (before ++ prefix) /\
        match answer with
        | Normal y => exists ix ys x, res = Normal (ix,true) /\ y = successful ys x
        | Thrown _ => True
        end)).

Lemma consult_cache_width : forall i origin u history first sigma own M N n a term ty ds limits G r St f w s v k K
    A B m op j cq gq t,
  a < n -> S (S n) <= f ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N ->
  cache_link a M B m cq gq t ->
  fits_width w -> NativeKernelTrees.term_fits v ->
  key_ready i u origin history first sigma own N n a term ty ds limits G r St f w s v k K ->
  cache_progress i origin history first own M N n a term ty ds limits G r St f w s v k K A B m op j cq gq t.
Proof.
  intros * Low Later Model Take Link Ty Fit (pre & prior & mid & Path & Free & Empty & Before & At &
    Time & Builder & Key & Term).
  set (key := key_cell v f) in *.
  set (L := prepared_memory (frame_heap a N n) f w s v) in *.
  set (F := prepared_stack f key (division_stack n k K)) in *.
  set (env := prepared_env a term ty n f key).
  set (cmd := prepared_command a term ty n f key) in *.
  set (site := (sigma,Running cmd F (State L (S key)))) in *.
  destruct (scoped_cache a M n N r f w s v ds limits G St B m cq gq t
    Low Later Time Take Builder Link) as (rs & g & Kept & Map).
  destruct Link as (Table & Small & _).
  destruct (inspect_cache_ordered i a ds limits G r St rs A L (S key) B m op j cq gq t w s v key g
    sigma own mid ty term (at_cell (S n)) (at_cell f) (RClass 9%positive)
    (normalized_type (frame_env a term ty n)) (prepared_exit n) F u Builder Table Kept Small Map
    (conj Ty Fit) Key At)
    as (full & physical & res & policy & tau & es & fs & last & d & result &
        (prefix & suffix & Cut & Lookup) & Blocks & Autos & Range & Begun & Clock & Same & Case & Meaning &
        Cost & Walk & Paid & Run & Linked).
  set (plan := NativeUnrTablePathRepeat.combine_turns site u policy).
  assert (Safe : ~ lost (tau,step_finish (cache_continue env (prepared_exit n)) F (State L d) result))
    by (intros [Bad|Bad]; destruct result; discriminate).
  pose proof (NativeUnrTablePathRepeat.join_same _ _ _ _ _ _ _ _ Before Run Safe) as Joined.
  rewrite <- app_assoc in Joined.
  pose proof (physical_join _ _ _ _ _ Path Walk) as All.
  assert (Bill : requests (prior ++ fs) = requests (pre ++ es))
    by (apply charges_app; [now rewrite Empty|exact Paid]).
  exists plan,tau,full,physical,res,g,d,result,prior,prefix.
  split; [do 2 eexists; split; [exact Path|exact Lookup]|].
  split; [exact Blocks|]. split; [exact Autos|]. split; [exact Begun|]. split; [exact Clock|].
  split; [exact Same|]. split; [exact Case|]. split; [exact Meaning|].
  destruct (answered_cache _ _ _ _ _ _ _ _ _ _ _ _ _ Case) as [(ix & Hit & Tick & ->)|(answer & -> & Answer)].
  - left. exists ix,(pre ++ es),(prior ++ fs),last.
    split; [exact Hit|]. split; [exact Tick|]. split; [reflexivity|].
    split; [exists suffix; now rewrite Cut|].
    split; [exact All|]. split; [exact Bill|]. split; [exact Joined|]. split; [exact Linked|].
    split; [exact Builder|]. split; [|exact (conj Key Term)].
    split; [exact Table|]. split; [exact Small|]. exists rs.
    exact (conj Kept (map_fetch _ _ _ _ _ Map)).
  - right. exists answer. split; [reflexivity|]. split; [|exact Answer].
    assert (Emit : exists after, prior ++ fs = (prior ++ prefix) ++ after).
    { exists suffix. now rewrite Cut,app_assoc. }
    exact (release_cached i origin plan history first tau own last a M n N r f d w s v k K answer env
      (pre ++ es) (prior ++ fs) (prior ++ prefix) Low (proj2 (NativeKernelLinearMembers.level_assigned M a r N Take))
      (undo_level _ _ _ _ _ _ _ _ Model Take) Emit All Bill Joined Linked (paid_tail _ _ _ pre _ Cost)).
Qed.

Corollary consult_cache : forall i origin u history first sigma own M N n a term ty ds limits G r St f w s v k K
    A B m op j cq gq t,
  a < n -> S (S n) <= f ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  took_level a M (S r) N ->
  cache_link a M B m cq gq t ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits v ->
  key_ready i u origin history first sigma own N n a term ty ds limits G r St f w s v k K ->
  cache_progress i origin history first own M N n a term ty ds limits G r St f w s v k K A B m op j cq gq t.
Proof.
  intros * Low Later Model Take Link Ty Fit Ready.
  exact (consult_cache_width i origin u history first sigma own M N n a term ty ds limits G r St f w s v k K
    A B m op j cq gq t Low Later Model Take Link (NativeKernelLinearValues.int_ty_ok_width w s Ty) Fit Ready).
Qed.

(* On the path that returned from normal, every successful key
   construction reaches the physical lookup. *)
Local Abbreviation prefix_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Lemma physical_value_exit : forall i u origin history first sigma own M n k K cost f result,
  value_exit_on prefix_walk i u origin history first sigma own M n k K cost f result ->
  value_exited i u origin history first sigma own M n k K cost f result.
Proof.
  intros * (es & out & held & Walk & More).
  exists es,out,held. exact (conj (physical_client _ _ _ Walk) More).
Qed.

Theorem value_lookup_width : forall i u sigma own h k K M n a term ty ds limits G r St x w s
    A B m op j cq gq t,
  let cmd := builder_value a term ty k in let origin := (sigma,Running cmd K (State M n)) in
  let start := at_host i sigma own h cmd K in let F := division_stack n k K in
  let next := after_frame a term ty n r in
  client_at i start origin -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  cache_link a M B m cq gq t ->
  exists N pre events held,
    let target := (sigma,Running next F (frame_at a N n (has_level r))) in
    let point := at_host i sigma own held next F in
    took_level a M r N /\ physical_path start events point /\ requests pre = [] /\ requests events = [] /\
    through_call i origin (table_reply i u) pre target /\ client_at i point target /\
    match r with
    | 0 => let c := S (S n) in
        value_exited i u origin pre point sigma own M n k K (diagnostic_cost c exhausted)
          (diagnostic_clock (actual i) c exhausted) (exhausted_answer (actual i) c)
    | S d =>
      exists es tau f prior returned,
        let resume := normalized_after a term ty n in
        let src := (tau,ends resume F (State (frame_heap a N n) f) prior) in
        let p := response_point (actual i) tau own returned resume F prior 0 in
        through_call i target (table_reply i u) es src /\
        through_call i origin (table_reply i u) (pre ++ es) src /\ client_at i p src /\
        (owed i -> fit (environment i) -> u = turn (actual i) ->
          physical_path start (events ++ es) p) /\
        S (S n) <= f /\ charged (actual i) prior (requests es) /\
        ((exists cost e answer, value_exited i u origin (pre ++ es) p tau own M n k K cost e answer) \/
         (exists v, prior = Normal (RVal (norm_value v)) /\ NativeKernelTrees.term_fits v /\
           v = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x /\
           refusal (actual i) (enc_of_term v) (S f) = None /\
           cache_progress i origin (pre ++ es) p own M N n a term ty ds limits G d St f w s v k K
             A B m op j cq gq t))
    end.
Proof.
  intros * At Model Term T Fit Ty Y Ok Cache.
  destruct (value_prefix i u sigma own h k K M n a term ty ds limits G r St x w s At Model Term T Fit Ty Y)
    as (N & pre & events & held & Take & Walk & Free & Empty & Run & Linked & After).
  exists N,pre,events,held.
  split; [exact Take|]. split; [exact (physical_client _ _ _ Walk)|]. split; [exact Free|]. split; [exact Empty|].
  split; [exact Run|]. split; [exact Linked|].
  destruct r as [|r]; [exact (physical_value_exit _ _ _ _ _ _ _ _ _ _ _ _ _ _ After)|].
  destruct After as (es & tau & f & prior & returned & Called & Combined & End & Physical & Later & Charge & Done).
  exists es,tau,f,prior,returned.
  split; [exact Called|]. split; [exact Combined|]. split; [exact End|]. split.
  { intros Ow Fit' Turn. exact (physical_client _ _ _ (Physical Ow Fit' Turn)). }
  split; [exact Later|]. split; [exact Charge|].
  unfold after_normal in Done. cbv zeta in Done.
  destruct prior as [value|err].
  2: { left. do 3 eexists. apply physical_value_exit. exact Done. }
  destruct Done as [(err & _ & _ & Exit)|(v & -> & Valid & Exact & Step)].
  { left. do 3 eexists. apply physical_value_exit. exact Exit. }
  destruct (refusal (actual i) (enc_of_term v) (S f)) as [err|] eqn:Copy.
  { left. do 3 eexists. apply physical_value_exit. exact Step. }
  right. exists v. split; [reflexivity|]. split; [exact Valid|]. split; [exact Exact|]. split; [exact Copy|].
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  apply (consult_cache_width i origin u (pre ++ es) _ tau own M N n a term ty ds limits G r St f w s v k K
    A B m op j cq gq t (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) Later Model Take Cache Ok Valid).
  destruct Step as (steps & out & final & Move & More).
  exists steps,out,final. exact (conj (physical_client _ _ _ Move) More).
Qed.

Corollary value_lookup : forall i u sigma own h k K M n a term ty ds limits G r St x w s
    A B m op j cq gq t,
  let cmd := builder_value a term ty k in let origin := (sigma,Running cmd K (State M n)) in
  let start := at_host i sigma own h cmd K in let F := division_stack n k K in
  let next := after_frame a term ty n r in
  client_at i start origin -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> Syntax.int_ty_ok w s = true ->
  cache_link a M B m cq gq t ->
  exists N pre events held,
    let target := (sigma,Running next F (frame_at a N n (has_level r))) in
    let point := at_host i sigma own held next F in
    took_level a M r N /\ physical_path start events point /\ requests pre = [] /\ requests events = [] /\
    through_call i origin (table_reply i u) pre target /\ client_at i point target /\
    match r with
    | 0 => let c := S (S n) in
        value_exited i u origin pre point sigma own M n k K (diagnostic_cost c exhausted)
          (diagnostic_clock (actual i) c exhausted) (exhausted_answer (actual i) c)
    | S d =>
      exists es tau f prior returned,
        let resume := normalized_after a term ty n in
        let src := (tau,ends resume F (State (frame_heap a N n) f) prior) in
        let p := response_point (actual i) tau own returned resume F prior 0 in
        through_call i target (table_reply i u) es src /\
        through_call i origin (table_reply i u) (pre ++ es) src /\ client_at i p src /\
        (owed i -> fit (environment i) -> u = turn (actual i) ->
          physical_path start (events ++ es) p) /\
        S (S n) <= f /\ charged (actual i) prior (requests es) /\
        ((exists cost e answer, value_exited i u origin (pre ++ es) p tau own M n k K cost e answer) \/
         (exists v, prior = Normal (RVal (norm_value v)) /\ NativeKernelTrees.term_fits v /\
           v = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x /\
           refusal (actual i) (enc_of_term v) (S f) = None /\
           cache_progress i origin (pre ++ es) p own M N n a term ty ds limits G d St f w s v k K
             A B m op j cq gq t))
    end.
Proof.
  intros * At Model Term T Fit Ty Y Ok Cache.
  exact (value_lookup_width i u sigma own h k K M n a term ty ds limits G r St x w s
    A B m op j cq gq t At Model Term T Fit Ty Y (NativeKernelLinearValues.int_ty_ok_width w s Ok) Cache).
Qed.

(* Stop before the first physical member. No table dispatch can be
   hidden between entering value and reaching the cache or an exit. *)
Theorem value_before_table : forall i sigma own h k K M n a term ty ds limits G r St x w s,
  let c := builder_value a term ty k in let first := at_host i sigma own h c K in
  let origin := (sigma,Running c K (State M n)) in let policy := table_reply i (turn (actual i)) in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> root term <> a -> NativeKernelTrees.term_fits x ->
  fetch M ty = Some (type_value w s) -> root ty <> a -> fits_width w ->
  (exists events tau held d result es,
    let target := (tau,ends k K (State M d) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    prefix_walk first events final /\ through_call i origin policy es target /\
    client_at i final target /\ n <= d /\ charged (actual i) result (requests es) /\ early_value result) \/
  (exists events tau held f t N es,
    let key := key_cell t f in let L := prepared_memory (frame_heap a N n) f w s t in
    let cmd := cache_find a key (cache_resume (prepared_env a term ty n f key) (prepared_exit n)) in
    let F := prepared_stack f key (division_stack n k K) in
    let target := (tau,Running cmd F (State L (S key))) in let final := at_host i tau own held cmd F in
    prefix_walk first events final /\ through_call i origin policy es target /\ client_at i final target /\
    S (S n) <= f /\ f < key /\ took_level a M r N /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred r) St /\
    NativeKernelLinearValues.key_fits (w,s,t) /\ fetch L (at_cell key) = Some (enc_typed w s t) /\
    fetch L (at_cell f) = Some (norm_value t) /\
    t = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x /\
    fetch L ty = Some (type_value w s) /\
    (forall d answer, passage (actual i) []
      (ends (fun v => prepared_exit n (CReturn v)) F (State L d) answer)
      (ends k K (State M d) answer))).
Proof.
  intros * Ow Fit At Model Term T Size Ty Y Width.
  destruct (value_prefix i (turn (actual i)) sigma own h k K M n a term ty ds limits G r St x w s
    At Model Term T Size Ty Y)
    as (N & pre & before & live & Take & Walk & _ & _ & _ & _ & After).
  destruct r as [|r].
  { left. destruct After as (es & out & held & Move & _ & _ & Run & More).
    eexists (before ++ out),sigma,held,_,_,(pre ++ es).
    exact (conj (walks_together _ _ _ Walk _ _ Move) (conj Run More)). }
  destruct After as (es & tau & f & prior & returned & _ & _ & _ & Go & Later & _ & Done).
  specialize (Go Ow Fit eq_refl).
  unfold after_normal in Done. cbv zeta in Done.
  destruct prior as [v|err].
  1: destruct Done as [(err & _ & _ & Done)|(t & -> & Valid & Exact & Done)].
  2: destruct (refusal (actual i) (enc_of_term t) (S f)) as [err|] eqn:Copy.
  1,2,4: left;destruct Done as (steps & out & held & Move & _ & _ & Run & More);
    eexists ((before ++ es) ++ out),tau,held,_,_,((pre ++ es) ++ steps);
    exact (conj (walks_together _ _ _ Go _ _ Move) (conj Run More)).
  right. destruct Done as (steps & out & held & Move & _ & _ & Run & Seen & Fresh & Builder & Key & Norm).
  exists ((before ++ es) ++ out),tau,held,f,t,N,((pre ++ es) ++ steps).
  assert (Find : prepared_command a term ty n f (key_cell t f) =
     cache_find a (key_cell t f) (cache_resume (prepared_env a term ty n f (key_cell t f)) (prepared_exit n))).
  { exact (enter_cache a ty term (at_cell (S n)) (at_cell f) (key_cell t f) (RClass 9%positive)
      (normalized_type (frame_env a term ty n)) (prepared_exit n)). }
  cbv zeta. rewrite <- Find. split;[exact (walks_together _ _ _ Go _ _ Move)|].
  split;[exact Run|]. split;[exact Seen|]. split;[exact Later|]. split;[exact Fresh|].
  split;[exact Take|].
  split;[exact Builder|]. split;[exact (conj Width Valid)|].
  split;[exact Key|]. split;[exact Norm|]. split;[exact Exact|].
  split.
  2: { intros d answer.
       destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
       exact (release_prepared (actual i) a N n M r f d w s t k K answer
         (NativeCxxLogic.fetch_root _ _ _ _ Obj (running_below _ _ _ _ _ _ _ _ At))
         (proj2 (NativeKernelLinearMembers.level_assigned M a r N Take))
         (undo_level _ _ _ _ _ _ _ _ Model Take)). }
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty (running_below _ _ _ _ _ _ _ _ At)) as Low.
  unfold prepared_memory,norm_memory. cbn [frame_at born memory next].
  do 3 rewrite NativeCxxLogic.fetch_there by lia.
  unfold fetch. rewrite (NativeCxxHeapLogic.assign_other _ _ _ _ _ Take Y). exact Ty.
Qed.
