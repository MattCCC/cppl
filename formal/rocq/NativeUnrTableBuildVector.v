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
  NativeKernelLinearValueModel NativeKernelLinearConversion NativeKernelLinearTranslation.
From CppL Require NativeUnrBufferStack NativeUnrBufferClosures NativeUnrBufferActive.
From CppL Require Import NativeUnrTablePathReturn NativeUnrTablePathOutcome NativeUnrTablePathGuard.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.


Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

From CppL Require Import NativeUnrTableVariableReturn NativeUnrBufferReview.
Local Abbreviation route := (@NativeUnrBufferClosures.in_frames unobserved ClientRegion).
Local Abbreviation staged i sigma own h x :=
  ((actual i,(sigma,replay own h x)) : NativeUnrBufferEndpoint.point).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation temp_args a p t :=
  [RLoc (at_cell a);RLoc (NativeCxxValue.member p F_type);RVal (factor_vector [t])].
Local Abbreviation vector_heap M n t := ((S n,Cell 0 (factor_vector [t])) :: M).

(* Both variable calls in define_division bind exactly one vector to
   the reference parameter, at the invocation's own clock. *)
Lemma vector_entry : forall E a p t w s M n rest,
  kernel_function 443 = Some (variable_method rest) ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  passage E [] (Running (run_entry 443 (temp_args a p t)) [] (State M (S n)))
    (Running (body_at_cell a p (S n) rest) [Automatic (S n)]
      (State (vector_heap M n t) (S (S n)))).
Proof.
  intros * Site Get.
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N (temp_args a p t) Site) as Entry.
  cbn [NativeUnrMarks.variant] in Entry. rewrite Entry.
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    let c := eval hnf in cmd in change cmd with c end.
  eapply pass_peek; [exact Get|reflexivity|].
  lazymatch goal with |- passage _ _ (Running ?cmd _ _) _ =>
    let c := eval hnf in cmd in change cmd with c end.
  apply pass_begin. apply resting.
Qed.

Lemma vector_clock : forall i pi sigma a p w s t k K M n es tau u r,
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  source i pi (sigma,Running (Invoke 443 (temp_args a p t) k) K (State M (S n)))
    es (tau, ends k K u r) -> S n < next u.
Proof.
  intros * Ty Run. set (args := temp_args a p t).
  destruct variable_method_site as [code Site].
  pose proof (passage_source _ _ _ _ (vector_entry (replying (environment i) pi) a p t w s M n code Site Ty))
    as Start.
  destruct (leads_course i pi _ _ _ Start sigma) as (head & rho & Prefix & _).
  destruct (invocation_prefix i pi sigma 443 args k K (State M (S n)) es tau u r _ _
    Run Prefix ltac:(intros [Lost|Lost]; discriminate)) as (rest & _ & Suffix).
  pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Suffix
    ltac:(destruct r; intros [Lost|Lost]; discriminate)))) as Later.
  destruct r; exact Later.
Qed.


Lemma vector_suffix : forall i sigma own h k K M n a p ds limits G budget St w s t
    history base picks x entry,
  let c := Invoke 443 (temp_args a p t) k in
  let site := (sigma,Running c K (State M (S n))) in let first := at_host i sigma own h c K in
  let node := under_caller k K (picks,x) in
  let point := staged i picks own entry (snd node) in
  let policy := combine_turns node base (turn (actual i)) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits t ->
  through_call i site (table_reply i base) history node ->
  client_at i point node -> scope_on n (snd node) -> live_client x -> route x ->
  exists suffix tau held u r,
    let target := (tau, ends k K u r) in
    let final := response_point (actual i) tau own held k K r 0 in
    host_walk point suffix final /\
    through_call i site (table_reply i policy) (history ++ suffix) target /\
    client_at i final target /\
    source i (table_reply i policy) (picks,x) suffix (tau,Stopped (NativeUnrTableStack.returned u r)) /\
    NativeKernelLinearMembers.moved a M (memory u) /\ S n < next u /\
    member_outcome i a ds limits G budget (RInt (KU 32))
      (NativeKernelLinearMembers.variable_good ds limits G St w s [t]) (history ++ suffix) (memory u) r.
Proof.
  intros * Ow Well At Builder Ty Away OK Fit Prefix Seen Scope Open Code.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  set (pi := table_reply i policy). set (E := replying (environment i) pi).
  pose proof (NativeKernelLinearLevels.variable_at ds limits G (NativeUnrRun.choosing_as E)
    NativeKernelCheckRefinement.type_of_ok NativeKernelCheckRefinement.normalizer budget
    M (S n) a St (RLoc (NativeCxxValue.member p F_type)) (RVal (factor_vector [t]))
    w s [t] Low (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) Builder Ty Away OK (or_introl eq_refl) I
    ltac:(discriminate) ltac:(vm_compute; reflexivity) (conj Fit I)) as Method.
  destruct Method as ([[N d] v|[N d] e| |] & (depth & Stop) & Result); try contradiction.
  all: destruct Result as (cell & Put & Later & Good).
  all: first [set (r := @Normal rv v) | set (r := @Thrown rv e)].
  all: pose proof (evaluated_report E 443 (temp_args a p t) depth (State M (S n))
    (State N d) r (Stop depth (le_n depth))) as Report.
  all: destruct (project_body i pi sigma own h 443 _ k K M (S n) _ a _ _ N d _ At Obj
    (ex_intro _ cell Put) Later Report) as (full & tau & cl & Charge & Run & Back & body & BodyEq & Body).
  all: pose proof (vector_clock i pi sigma a p w s t k K M n full tau (State N d) r Ty (proj1 Run)) as Time.
  all: destruct (invocation_suffix i sigma own h k K M (S n) a 443 (temp_args a p t)
    history base picks x entry full tau (State N d) r body n Ow Well At Prefix Seen Scope Open Code
    (le_n _) Time (ex_intro _ cell Put) Run BodyEq Body) as (suffix & held & -> & Walk & End & Tail).
  all: exists suffix,tau,held,(State N d),r; split; [exact Walk|]; split; [exact Run|];
    split; [exact End|]; split; [exact Tail|]; split; [now exists cell|]; split; [exact Time|].
  - exact Good.
  - destruct Good as [Storage Level]. split; [exact Storage|]. split; [|exact Level].
    destruct (Charge e eq_refl Storage) as (stamp & j & ns & In & Fault).
    exists stamp,j,ns. exact (conj (asked_for _ _ _ _ In) Fault).
Qed.

From CppL Require Import NativeUnrTableVariableUnwind NativeUnrTableVariableLayout
  NativeUnrTableVariableFailure NativeUnrTableBuildLinks NativeUnrTableBuildCacheRestore
  NativeUnrTablePathRanges NativeUnrTableValueLookup.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.

Definition vector_result i sigma own h k K M n a p ds limits G budget St w s t
    slot gen cq gq xc xg rc rg :=
  let c := Invoke 443 (temp_args a p t) k in
  let site := (sigma,Running c K (State M (S n))) in let first := at_host i sigma own h c K in
  exists plan es tau held u r,
    let target := (tau, ends k K u r) in
    let final := response_point (actual i) tau own held k K r 0 in
    followed first es final /\ through_call i site (table_reply i plan) es target /\
    client_at i final target /\ NativeKernelLinearMembers.moved a M (memory u) /\ S n < next u /\
    member_outcome i a ds limits G budget (RInt (KU 32))
      (NativeKernelLinearMembers.variable_good ds limits G St w s [t]) es (memory u) r /\
    (forall ix, r = Normal (as_index ix) -> builder_links a (memory u) slot gen cq gq xc xg rc rg).

Local Abbreviation locals_at n locals :=
  (map Automatic locals ++ short_stack (S (S n)) [Automatic (S n)]).

Lemma vector_stack : forall locals n K,
  let F := locals_at n locals in
  In (S n) (NativeUnrBufferStack.automatics (F ++ K)) /\
  no_handler F /\ @NativeUnrBufferStack.stacked ClientRegion unobserved F.
Proof.
  induction locals as [|a rest IH]; intros n K.
  - split; [right;now left|]. split; [exact I|]. split; [|exact (conj I (conj I I))].
    cbn [NativeUnrBufferStack.saved NativeUnrBufferStack.inspecting_exit exits record_exits unobserved].
    intro e. cbn [NativeUnrBufferStack.scoped]. split; [intro Wrong;vm_compute in Wrong;discriminate|].
    split; [discriminate|]. apply calling_valid.
    + vm_compute. reflexivity.
    + intros. reflexivity.
    + intros F. discriminate.
    + split; [discriminate|intro; exact I].
  - destruct (IH n K) as (Slot & No & Stack).
    exact (conj (or_intror Slot) (conj No (conj I Stack))).
Qed.

Lemma vector_throw : forall i sigma own h k K M n a p ds limits G budget St w s t
    slot gen cq gq xc xg rc rg history base picks locals e v entry,
  let c := Invoke 443 (temp_args a p t) k in
  let site := (sigma,Running c K (State M (S n))) in let first := at_host i sigma own h c K in
  let x := Unwound e (locals_at n locals) v in
  let node := under_caller k K (picks,x) in
  let point := staged i picks own entry (snd node) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits t ->
  followed first history point -> through_call i site (table_reply i base) history node ->
  client_at i point node ->
  vector_result i sigma own h k K M n a p ds limits G budget St w s t slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Well At Builder Ty Away OK Fit Reached Prefix Seen.
  destruct (vector_stack locals n (Caller k :: K)) as (Slot & No & Stack).
  destruct (vector_suffix i sigma own h k K M n a p ds limits G budget St w s t
    history base picks x entry Ow Well At Builder Ty Away OK Fit Prefix Seen Slot I
    (scoped_remainder i k K picks x point Ow Seen Stack))
    as (suffix & tau & held & u & r & Walk & Run & Back & Local & Move & Time & Post).
  pose proof (local_exception _ _ _ _ _ _ _ _ _ _ Local No) as ->.
  exists (combine_turns node base (turn (actual i))),(history ++ suffix),tau,held,u,(Thrown e).
  split; [exact (follow_client _ _ _ _ _ Reached Walk)|]. split; [exact Run|]. split; [exact Back|].
  split; [exact Move|]. split; [exact Time|]. split; [exact Post|discriminate].
Qed.

Local Abbreviation vector_return n v :=
  (Leave (Leave (index_exit (fun z => Leave (Return z)) (S (S n)) (CReturn v)))).

Lemma vector_return_scope : forall n f c b sf v,
  @NativeUnrBufferStack.scoped ClientRegion unobserved (locals_at n [sf;b;c;f]) NativeUnrBufferStack.closed
    (vector_return n v).
Proof.
  intros. split; [exact I|]. split; [exact I|]. split; [intro Wrong;vm_compute in Wrong;discriminate|].
  split; [discriminate|]. apply calling_valid.
  - vm_compute. reflexivity.
  - intros. reflexivity.
  - intros _ Wrong. vm_compute in Wrong. discriminate.
  - split; [discriminate|intro;exact I].
Qed.

Local Abbreviation scope_heap a M clock := (memory (frame_at a M clock true)).

Lemma vector_clean : forall i sigma own h k K M n a p ds limits G r St w s t
    slot gen cq gq xc xg rc rg history base picks entry H d R f idx b sf x y z single v
    D m vt B tree X mx xt C mc ct,
  let c := Invoke 443 (temp_args a p t) k in
  let site := (sigma,Running c K (State M (S n))) in let first := at_host i sigma own h c K in
  let cfg := Running (vector_return n v) (locals_at n [sf;b;idx;f]) (State H d) in
  let node := under_caller k K (picks,cfg) in
  let point := staged i picks own entry (snd node) in
  owed i -> fit (environment i) -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G (S r) St ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits t ->
  a < S n -> S (S n) < f -> f < idx -> a <> b -> a <> sf ->
  H = (sf,single) :: (b,x) :: (idx,y) :: (f,z) :: scope_heap a R (S (S n)) ->
  NativeKernelLinearMembers.moved a (vector_heap M n t) R -> NativeKernelLinear.level_at H a r ->
  variable_link a H D m slot gen vt -> table_in (memory B) cq gq tree ->
  NativeCxxLogic.below (next B) (memory B) ->
  fetch H (divisions_field a) = Some (map_value T_divisions (rows tree)) ->
  cache_link a R X mx xc xg xt -> range_link a R C mc rc rg ct ->
  followed first history point -> through_call i site (table_reply i base) history node ->
  client_at i point node ->
  vector_result i sigma own h k K M n a p ds limits G (S r) St w s t slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow Well At Builder Ty Away OK Fit Low Fresh Later Old Early Heap Moved Level Vars Table Below
    Read Cache Ranges Reached Prefix Seen.
  destruct (vector_stack [sf;b;idx;f] n (Caller k :: K)) as (Slot & No & Stack).
  assert (Ready : route cfg).
  { refine (scoped_remainder i k K picks cfg point Ow Seen _).
    exact (conj Stack (vector_return_scope n f idx b sf v)). }
  destruct (vector_suffix i sigma own h k K M n a p ds limits G (S r) St w s t
    history base picks cfg entry Ow Well At Builder Ty Away OK Fit Prefix Seen Slot I Ready)
    as (suffix & tau & held & u & out & Walk & Run & Back & Local & Move & Time & Post).
  destruct Vars as (Nodes & Small & Keys).
  rewrite Heap in Keys,Level,Read.
  unfold NativeKernelLinear.level_at,frame_at in Keys,Level,Read; cbn [born memory next] in Keys,Level,Read.
  rewrite !NativeCxxLogic.fetch_there in Keys,Level,Read by (change (root _) with a;lia).
  destruct (level_raise _ _ _ Level) as [W Undo].
  destruct (assignment_root _ _ _ _ _ Undo) as [cl Put].
  change (root _) with a in Put.
  destruct Moved as [old ->]. rewrite NativeUnrTableTree.update_cons_ne in * by lia.
  rewrite NativeUnrTableTree.update_cons_ne in Put by lia. subst W.
  pose proof (returned_temporary (actual i) a (update a old M) (S (S n)) r _ f z idx y b x sf single d v
    (S n) (Cell 0 (factor_vector [t])) ltac:(lia) Level Undo) as Finish.
  rewrite <- Heap in Finish.
  destruct (local_path_result i (combine_turns node base (turn (actual i))) picks cfg
    suffix tau u out [] _ (Normal v) Local Finish) as (_ & -> & -> & _).
  exists (combine_turns node base (turn (actual i))),(history ++ suffix),tau,held,
    (State (update a cl (update a old M)) d),(Normal v).
  split; [exact (follow_client _ _ _ _ _ Reached Walk)|]. split; [exact Run|]. split; [exact Back|].
  split; [exact Move|]. split; [exact Time|]. split; [exact Post|].
  intros ix Eq.
  destruct (retain_fuel _ _ _ _ Undo) as (CX & CR & CV & _ & CD).
  set (V := update a cl (update a old M)).
  assert (Drop : NativeUnrTableBuildCacheRestore.retained a (vector_heap V n t) V).
  { apply retain_fields. all: rewrite NativeCxxLogic.fetch_there by (change (root _) with a;lia);reflexivity. }
  destruct Drop as (DX & DR & DV & _ & DD).
  exists D,m,vt,B,tree,X,mx,xt,C,mc,ct.
  split; [exact (DV _ _ _ _ _ (CV _ _ _ _ _ (conj Nodes (conj Small Keys))))|].
  split; [exact Table|]. split; [exact Below|].
  split; [exact (eq_trans DD (eq_trans CD Read))|].
  exact (conj (DX _ _ _ _ _ (CX _ _ _ _ _ Cache)) (DR _ _ _ _ _ (CR _ _ _ _ _ Ranges))).
Qed.
