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
Import BodySteps.
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry
  NativeUnrMarks.given_here NativeUnrMarks.iterator_here NativeCxxInteger.convert.

Definition factor_env a arg n :=
    [("frame",LObj (RClass 9%positive) (at_cell (S n)));
     ("factors",LRef (RVec (RClass C_Term)) (factors_ref arg));
     ("type",LRef (RClass C_IntType) (type_ref arg)); ("this",LRef RAny (at_cell a))].
Definition variable_fail a arg n rest v :=
  NativeUnrSource.finish kernel_layout variable_kind v
    (fun c => then_ (done c) (run_statement variable_kind None (factor_env a arg n) (SSeq recursive_key rest) (fun _ => done CNext))
       (leave_scope (after_args arg) n)).

Definition variable_refusal E c : ending rv :=
  match serve E c 0 [Text (String.length exhausted)] with
  | Some err => Thrown err
  | None => Normal (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false
      (NativeKernelSubtractDiagnostic.malformed exhausted)))
  end.

Lemma reject_variable : forall E a M arg rest n k K, after_args arg = Return ->
  let c := S (S n) in let f := diagnostic_clock E c exhausted in
  passage E (diagnostic_cost c exhausted)
    (Running (report_limit (variable_fail a arg n rest)) (division_stack n k K) (frame_at a M n false))
    (ends k K (State M f) (variable_refusal E c)).
Proof.
  intros * Plain c f.
  refine (passage_join E _ _ _ [] _
    (report_passage E exhausted (memory (frame_at a M n false)) c
      (division_stack n k K) (variable_fail a arg n rest)) _).
  unfold f, diagnostic_clock, diagnostic_result, variable_refusal, division_stack.
  destruct (serve E c 0 _); cbn [ends].
  - refine (crossing E _ (Action Destroy) _ _ [] _ _ _); [exact I|intros; reflexivity|].
    refine (passage_join E [] _ _ [] _ (release_inactive E a M n _ _ _) _).
    refine (crossing E _ (Action Destroy) _ _ [] _ _ _).
    + split; [reflexivity|intros; exact (conj I eq_refl)].
    + intros; reflexivity.
    + unfold frame_at. cbn [born memory next]. apply pass_drop.
      refine (crossing E _ (Action Unwind) _ _ [] _ _ _); [exact I|intros; reflexivity|apply resting].
  - unfold variable_fail. rewrite Plain. expose_source. step_control. step_control. unfold close_scope.
    refine (passage_join E [] _ _ [] _ (release_inactive E a M n _ _ _) _).
    step_control. unfold frame_at. cbn [born memory next]. apply pass_leave.
    expose_source. step_control. apply resting.
Qed.

Local Ltac variable_head :=
  lazymatch goal with |- paired ?c ?K ?s ?last ?F ?u =>
    let cmd := eval hnf in c in change (paired cmd K s last F u)
  end.
Local Ltac variable_step :=
  refine (paired_step _ _ _ (Action Control) _ _ _ _ _ _ _ _ eq_refl _);
    [split; [reflexivity|intros; split; first [exact I|reflexivity]]
    |intros E pick; reflexivity|].

(* Keep the continuation of fail explicit on the exhausted branch.
   The borrowed factors do not create an automatic at parameter entry. *)
Lemma variable_exhaustion : forall a M n arg rest K,
  a < n -> fetch M (member (at_cell a) F_fuel_) = Some (enc_fuel 0) ->
  paired (variable_body a arg rest) K (State M n)
    (report_limit (variable_fail a arg n rest)) (short_stack n K) (frame_at a M n false).
Proof.
  intros * Low Read.
  variable_head. eapply paired_peek; [exact Read|intros; discriminate|].
  variable_head. refine (checked_scope a M n 0 M _ _ _ _ _ Low ltac:(lia) Read eq_refl _).
  variable_head. apply paired_begin. variable_step.
  variable_head. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  variable_head. cbn [born memory next]. variable_step.
  let f := eval vm_compute in (kernel_function 28) in
  let code := match f with Some ?fn => fn end in
  assert (Decl : kernel_function 28 = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function _ _ 0%N [RLoc (at_cell (S n))] Decl) as Entry;
  cbn [NativeUnrMarks.variant] in Entry; rewrite Entry; clear Entry Decl. variable_step.
  variable_head. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  variable_step. variable_step. apply paired_rest.
Qed.

Definition variable_failure i origin first own M n k K :=
  exists plan es tau held d r,
    let target := (tau, ends k K (State M d) r) in
    let final := response_point (actual i) tau own held k K r 0 in
    followed first es final /\ through_call i origin (table_reply i plan) es target /\
    client_at i final target /\ n <= d /\ charged (actual i) r (requests es) /\
    match r with
    | Normal v => exists err,
        v = RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false err) /\ core_error err
    | Thrown e => NativeCxxLogic.only_allocation e
    end.

Lemma out_of_levels : forall i origin first plan es sigma own h k K M n a arg rest,
  let c := S (S n) in let cmd := variable_body a arg rest in let F := Caller k :: K in
  let point := at_host i sigma own h cmd F in let src := (sigma,Running cmd F (State M n)) in
  after_args arg = Return -> a < n ->
  fetch M (member (at_cell a) F_fuel_) = Some (enc_fuel 0) ->
  followed first es point -> through_call i origin (table_reply i plan) es src ->
  client_at i point src ->
  variable_failure i origin first own M n k K.
Proof.
  intros i origin first plan es sigma own h k K M n a arg rest c cmd F point src Plain Low Fuel Prior Run Ready.
  set (report := report_limit (variable_fail a arg n rest)).
  set (F' := division_stack n k K).
  set (entry := frame_at a M n false).
  destruct (variable_exhaustion a M n arg rest F Low Fuel i sigma own h Ready)
    as (start & saved & _ & Walk & Steps & Seen).
  assert (Before : through_call i origin (table_reply i plan) (es ++ start) (sigma,Running report F' entry)).
  { apply keep_course; [|intros [Bad|Bad]; discriminate].
    eapply course_app; [exact (proj1 Run)|exact (Steps _)]. }
  set (f := diagnostic_clock (actual i) c exhausted).
  set (ans := variable_refusal (actual i) c).
  destruct (client_progress i origin (es ++ start) plan sigma own saved report F' (memory entry) c k K
    (State M f) ans _ Before Seen (reject_variable (actual i) a M arg rest n k K Plain))
    as (more & events & final & Cost & Paid & Path & Done & Back).
  exists plan,((es ++ start) ++ more),sigma,final,f,ans.
  split; [eapply follow_part; [exact (follow_client _ _ _ _ _ Prior Walk)|exact (physical_client _ _ _ Path)|now rewrite Cost]|].
  split; [exact Done|]. split; [exact Back|].
  unfold f,ans,diagnostic_clock,variable_refusal,c.
  destruct (serve (actual i) (S (S n)) 0 [Text (String.length exhausted)]) eqn:Serve;
    split; [lia| |lia|].
  - split; [|exact (serve_kind _ _ _ _ _ Serve)].
    intros err Eq _. injection Eq as <-. exists (S (S n)),0,[Text (String.length exhausted)].
    split; [unfold requests in Cost |- *; rewrite flat_map_app; apply in_or_app; right; rewrite Cost; now left|exact Serve].
  - split; [intros e Eq; discriminate Eq|].
    exists (NativeKernelSubtractDiagnostic.malformed exhausted).
    split; [reflexivity|]. exists 6%Z,exhausted. split; [lia|reflexivity].
Qed.

(* Both the first monomial and every iteration of either range loop
   pass factors by reference. Keep the two physical tables carried by
   this invocation while entering the active scope. *)
Theorem variable_entry : forall i plan sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G fuel St,
  let c := borrow_call a ty q k in let origin := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in
  carrying i origin plan [] sigma own h c K M n
    a 0 D m slot gen vt cq gq t dt g A B method j ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M q = Some (factor_vector parts) -> root q <> a -> NativeCxxValue.path q <> [] ->
  match fuel with
  | 0 => variable_failure i origin first own M n k K
  | S r => exists L tail ret history saved,
      let cmd := call_render ty q ret in let F := division_stack n k K in
      let P := frame_heap a L n in
      kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
      variable_key a (borrowed ty q) n (SSeq find_stmt tail) = cmd /\
      a < n /\ took_level a M (S r) L /\
      NativeKernelLinear.level_at L a r /\ NativeKernelLinear.builder_at P a ds limits G r St /\
      fetch P ty = Some (type_value w s) /\ fetch P q = Some (factor_vector parts) /\
      followed first history (at_host i sigma own saved cmd F) /\
      walk NativeUnrBufferEndpoint.point event non_table_step first history (at_host i sigma own saved cmd F) /\
      carrying i origin plan history sigma own saved cmd F P (S (S n))
        a 0 D m slot gen vt cq gq t dt g A B method j
  end.
Proof.
  intros i plan sigma own h k K M n a D m slot gen vt cq gq t dt g A B method j ty q w s parts ds limits G fuel St c origin first Active Builder Ty Apart Get Away Path.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (Value & _ & Bound).
  pose proof (running_below _ _ _ _ _ _ _ _ (proj1 (proj2 Active))) as Low.
  assert (Earlier : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Value Low).
  assert (Small : (Z.of_nat fuel < 4294967296)%Z) by (change (fuel <= 4096) in Bound; lia).
  destruct (factors_client i origin plan [] sigma own h k K M n
    a D m slot gen vt cq gq t dt g A B method j ty q w s parts Active Ty Get Path)
    as (rest & es & saved & Site & _ & Begin & Entry).
  set (arg := borrowed ty q).
  assert (Prior : followed first es (at_host i sigma own saved (variable_body a arg rest) (Caller k::K))).
  { exists es. exact (conj (physical_client _ _ _ Begin) eq_refl). }
  destruct fuel as [|r].
  { exact (out_of_levels i origin first plan es sigma own saved k K M n a arg rest eq_refl
      Earlier Value Prior (proj1 Entry) (proj1 (proj2 Entry))). }
  destruct (client_scope_at i origin plan es sigma own saved arg rest (Caller k :: K) M n
    a 0 D m slot gen vt cq gq t dt g A B method j (S r) Entry Value Small)
    as (L & fs & held & cmd & Put & _ & Walk & Current & ->).
  pose proof (NativeUnrTableBuildPrefix.builder_scope _ _ _ _ _ _ _ n _ Builder ltac:(lia) Put) as Scoped.
  assert (Keep : forall p v, root p <> a -> fetch M p = Some v -> fetch (frame_heap a L n) p = Some v).
  { intros * Other Read. cbn [frame_at born memory next]. rewrite NativeCxxLogic.fetch_there.
    - unfold fetch. now rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ _ Put Other).
    - pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Low). lia. }
  destruct (find_stmt_site _ Site) as (tail & ->).
  destruct (begin_variable a arg n (SSeq find_stmt tail)) as [ret Call].
  rewrite Call in Walk,Current.
  exists L,tail,ret,(es ++ fs),held.
  split; [exact Site|]. split; [exact Call|]. split; [exact Earlier|]. split; [exact Put|].
  split; [exact (proj2 (NativeKernelLinearMembers.level_assigned _ _ r _ Put))|].
  split; [exact Scoped|]. split; [exact (Keep _ _ Apart Ty)|]. split; [exact (Keep _ _ Away Get)|].
  split; [exact (follow_client _ _ _ _ _ Prior Walk)|].
  split; [exact (walks_together _ _ _ Begin _ _ Walk)|exact Current].
Qed.

Lemma variable_failed : forall i origin first own M n k K a ds L G budget St prior w s ms index fs cf ts terms,
  NativeKernelLinear.builder_at M a ds L G budget St ->
  variable_failure i origin first own M n k K ->
  exists plan es tau held d r,
    let target := (tau, ends k K (State M d) r) in
    let final := response_point (actual i) tau own held k K r 0 in
    followed first es final /\ through_call i origin (table_reply i plan) es target /\
    client_at i final target /\
    NativeUnrTablePathValue.variable_result i ds L G budget St prior w s ms index fs cf ts terms
      a M n es (State M d) r.
Proof.
  intros * Builder (plan & es & tau & held & d & r & Walk & Run & Seen & Later & Charge & Result).
  exists plan,es,tau,held,d,r. split; [exact Walk|]. split; [exact Run|]. split; [exact Seen|].
  split; [exact (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder)|].
  split; [exact Later|].
  pose proof (proj1 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder))) as Level.
  destruct r as [v|e].
  - destruct Result as (err & -> & Safe). right. exists err. exact (conj eq_refl (conj Safe Level)).
  - split; [exact Result|]. split; [|exact Level].
    destruct (Charge e eq_refl Result) as (stamp & j & ns & In & Fault).
    exists stamp,j,ns. exact (conj (asked_for _ _ _ _ In) Fault).
Qed.
