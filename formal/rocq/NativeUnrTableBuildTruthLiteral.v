From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableLogic NativeUnrTableSearch
  NativeUnrTablePicks NativeUnrTablePickedHost NativeUnrTableRangeSteps NativeUnrTableBuilder NativeUnrTableBirth
  NativeUnrTableArguments NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTablePathStep NativeUnrTableBuildPrefix.
From CppL Require NativeUnrSource NativeUnrRun NativeUnrMarks NativeUnrBufferEndpoint NativeUnrBufferHost
  NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees Linear.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildValue NativeUnrTableBuildLinks NativeUnrTableBuildOperand NativeUnrTableBuildRunFinish
  NativeUnrTableBuildEmpty NativeUnrTableBuildText NativeUnrTableSubtractText NativeUnrTableValueLookup
  NativeUnrTableRegistrationNext NativeUnrTablePathRanges NativeUnrTablePathCoverage NativeUnrTablePathRepeat
  NativeUnrTableBuildPrefixFlow NativeUnrTableRegistrationInput.
From CppL Require NativeUnrTableStack NativeKernelLinearMembers Syntax.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableBuildFactOperands NativeUnrTableBuildFactReturn
  NativeUnrTableBuildEntry NativeUnrTableBuildRemainder NativeUnrTablePathConvertText NativeUnrTableRegistrationBound.
From CppL Require Import NativeUnrTableBuildNormalPair NativeUnrTablePathGuard NativeUnrTablePathReturn.
From CppL Require NativeUnrBufferStack.
Local Abbreviation actual_plan i := (turn (actual i)).
From CppL Require Import NativeUnrTableBuildTruthTests NativeUnrTableBuildNormalCompare NativeUnrTableBuildFactCompare
  NativeUnrTableBuildNormalized NativeUnrTableBuildDiffer NativeUnrTableBuildQuotient
  NativeUnrTableTree NativeUnrTablePathEqualityCall.
From CppL Require NativeKernelLiteral.
From CppL Require Import NativeUnrTableBuildTruthCall NativeUnrTableRegistrationConstrain.
From CppL Require NativeKernelCheckRefinement NativeKernelSizes.
Local Opaque NativeCxxInteger.convert.
From CppL Require Import NativeUnrTableBuildTruthEntry NativeUnrTableBuildConstrain NativeUnrTableStored
  NativeUnrTableScaleText NativeUnrTableFinishText NativeUnrTableFinishInvocation NativeUnrTableBuildSameSign
  NativeUnrTableBuildEither NativeUnrTableSites NativeUnrTableBuildLiteral NativeUnrTableBuildBoundsReturn.

Definition impossible_heap M (n : nat) := (n,Cell 0 (enc_expression [] 0)) :: M.
Definition impossible_result a n :=
  constrain_resume a (at_cell n) (S n) (fun u => Leave (Return u)).
Definition impossible_frames n ret K := Automatic (S n) :: result_stack n ret K.

From CppL Require Import NativeUnrTableSubtractReference.

Lemma impossible_declare : forall E M n a ret K,
  let N := factor_memory (S n) 1 (impossible_heap M n) in
  exists resume,
    let start := Running (Begin (enc_expression [] 0) resume) (Caller ret::K) (State M n) in
    passage E [] (Running (impossible_call a ret) K (State M n)) start /\
    recording E [] start
      (Running (Invoke 463 [RLoc (at_cell n);RVal (V_wide 1)] (impossible_result a n))
        (impossible_frames n ret K) (State N (S (S (S n))))).
Proof.
  intros *. eexists. split.
  - unfold impossible_call. nested_call. expose_source. apply resting.
  - apply (seen_pass_begin ask_event write_event). expose_source. apply (seen_pass_begin ask_event write_event). expose_source.
    apply (seen_pass_order ask_event write_event). intro digit. cbv beta. binary_arguments. expose_source.
    eapply (seen_pass_load ask_event write_event);[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    apply (seen_resting ask_event write_event).
Qed.

Lemma impossible_start : forall E M n a ret K,
  let N := factor_memory (S n) 1 (impossible_heap M n) in
  passage E [] (Running (impossible_call a ret) K (State M n))
    (Running (Invoke 463 [RLoc (at_cell n);RVal (V_wide 1)] (impossible_result a n))
      (impossible_frames n ret K) (State N (S (S (S n))))).
Proof.
  intros *. destruct (impossible_declare E M n a ret K) as (resume & Before & After).
  exact (passage_join _ _ _ _ _ _ Before (recording_cost _ _ _ _ After)).
Qed.

Lemma impossible_insert : forall E M n a k K tag H old cs,
  let N := factor_memory (S n) 1 (impossible_heap M n) in
  let d := S (S (S n)) in let f := S (S (S (S (S d)))) in
  let result := constraint_reply true (constraint_value [] 1) in
  let out := constraint_heap E M a tag (with_disjunctions H old) cs (constraint_value [] 1) f in
  a < n -> lookup a M = Some (Cell tag (around (with_disjunctions H old) cs)) ->
  passage E [(S f,0,insert_constraint cs)]
    (ends (impossible_result a n) (impossible_frames n k K) (State N f) result)
    (ends k K (State out (S (S f))) (pushed_constraint E cs f)).
Proof.
  intros * Early Get. set (B := impossible_heap M n).
  assert (Obj : lookup a B = Some (Cell tag (around (with_disjunctions H old) cs))).
  { unfold B,impossible_heap. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Get. }
  pose proof (constrain_insert E B (S n) a (at_cell n) 1 tag (with_disjunctions H old) cs
    [] 1 f (fun u => Leave (Return u)) (result_stack n k K) ltac:(lia) ltac:(unfold f,d;lia) Obj) as Push.
  unfold out.
  refine (passage_join E _ _ _ [] _ Push _).
  unfold pushed_constraint,constraint_heap. destruct (serve E (S f) 0 (insert_constraint cs)).
  * cbn [ends]. apply pass_drop.
    refine (crossing _ _ (Action Unwind) _ _ [] _ _ (resting _ _)); [exact I|intros;reflexivity].
  * unfold B,impossible_heap. rewrite update_cons_ne by lia.
    cbn [ends]. apply pass_leave. step_control. apply resting.
Qed.

Theorem impossible_invoked : forall i u sigma own h k K M n a tag H old cs,
  let c := impossible_call a k in
  let site := (sigma,Running c K (State M n)) in let first := at_host i sigma own h c K in
  lookup a M = Some (Cell tag (around (with_disjunctions H old) cs)) ->
  client_at i first site ->
  bounds_exit i site first u sigma own k K a M H.
Proof.
  intros * Get At.
  pose proof (running_below _ _ _ _ _ _ _ _ At _ _ Get) as Early.
  set (B := impossible_heap M n).
  set (N := factor_memory (S n) 1 B).
  set (d := S (S (S n))). set (f := S (S (S (S (S d))))).
  set (F := impossible_frames n k K).
  set (ret := impossible_result a n).
  destruct (reads_client i u sigma own _ _ _ _ _ _ (impossible_start (actual i) M n a k K) h At)
    as (pre & out & front & First & No & Free & Begin & Link).
  assert (Read : fetch N (at_cell n) = Some (enc_expression [] 0)).
  { unfold N,factor_memory. rewrite NativeCxxLogic.fetch_there by (change (n <> S n);lia).
    exact (NativeCxxLogic.fetch_here _ _ _ [] _). }
  assert (Terms : holds_terms [] Leaf []) by repeat constructor.
  destruct (finish_invoked i u sigma own front F N d (at_cell n) [] 0 (RVal (V_wide 1)) (KI 128) 1 ret
    (header_storage d) Leaf Read eq_refl Terms (NativeCxxLogic.below_nil 0)
    ltac:(unfold fits_wide;lia) ltac:(unfold fits_wide;lia) Link)
    as (es & events & saved & last & Path & Keeps & Same & Costs & Through & Ready & _).
  set (result := constraint_reply true (constraint_value [] 1)).
  change (through_call i (sigma,Running (Invoke 463 [RLoc (at_cell n);RVal (V_wide 1)] ret) F (State N d))
    (table_reply i u) es (sigma,ends ret F (State N f) result)) in Through.
  change (client_at i (response_point (actual i) sigma own saved ret F result 0)
    (sigma,ends ret F (State N f) result)) in Ready.
  eapply close_bounds with (head := pre ++ es) (k := ret) (F := F) (L := N) (f := f) (prior := result);
    [ | |exact Ready|].
  - exists (out ++ events). split; [eapply physical_join;[exact First|exact Path]|].
    unfold requests in *. now rewrite !flat_map_app,No,Free,Same.
  - apply keep_course;[eapply course_app;[exact (proj1 Begin)|exact (proj1 Through)]|].
    intros [Bad|Bad];discriminate Bad.
  - exists [(S f,0,insert_constraint cs)],
      (constraint_heap (actual i) M a tag (with_disjunctions H old) cs (constraint_value [] 1) f),
      (S (S f)),(pushed_constraint (actual i) cs f).
    split.
    + exact (impossible_insert (actual i) M n a k K tag H old cs Early Get).
    + unfold pushed_constraint,constraint_heap. destruct (serve (actual i) (S f) 0 (insert_constraint cs)).
      * split;[exact I|]. exists tag,old,cs. symmetry. now apply update_same.
      * split;[now exists true,VUnit|]. do 3 eexists. reflexivity.
Qed.

Theorem literal_truth : forall i own a ds limits G r slot gen cq gq xc xg rc rg w s z,
  truth_at i own a ds limits G r slot gen cq gq xc xg rc rg (Syntax.Lit w s z).
Proof.
  intros i own a ds limits G r slot gen cq gq xc xg rc rg w s z sigma h k K M n St term holds extra cmd site first
    Ow Fit At Builder Links Acc Room Bound Input Away Size.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input Low) as Back.
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root term) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current term cl) eqn:Live;[|discriminate Get].
  destruct (ready_bounds _ _ _ _ _ _ _ Builder) as (tag & H & old & cs & Obj).
  pose proof (Low _ _ Obj) as Early.
  set (N := lit_heap M n holds term cl).
  set (F := [Automatic (S n);Automatic n]).
  set (J := F ++ Caller k::K).
  assert (There : lookup a N = Some (Cell tag (around (with_disjunctions H old) cs))).
  { unfold N,lit_heap,eq_memory,holds_heap. do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Obj. }
  destruct (bounds_builder _ _ _ _ _ There) as (fields & This).
  destruct (lit_enter (actual i) a term k K M n w s z holds cl fields Back Found Live Input (proj2 Size) This)
    as (ret & Exit & Text).
  destruct (lit_enter (actual i) a term Return [] M n w s z holds cl fields Back Found Live Input (proj2 Size) This)
    as (base & _ & Intro).
  set (plan := turn (actual i)).
  assert (Both : bounds_exit i site first plan sigma own ret J a N H).
  { destruct (Bool.eqb (negb (Z.eqb z 0)) holds) eqn:Test.
    - destruct (reads_client i plan sigma own cmd K (State M n) (ret (accepted VUnit)) J
        (State N (S (S (S n)))) Text h At)
        as (pre & out & front & Path & Free & Charge & Run & Seen).
      exists pre,front,N,(S (S (S n))),(Normal (accepted VUnit)).
      split;[exists out;exact (conj Path (eq_trans Charge (eq_sym Free)))|].
      split;[exact Run|]. split;[exact Seen|]. split;[now exists true,VUnit|].
      exists tag,old,cs. symmetry. now apply update_same.
    - destruct (reads_client i plan sigma own cmd K (State M n) (impossible_call a ret) J
        (State N (S (S (S (S n))))) Text h At)
        as (pre & out & front & Path & Free & Charge & Run & Seen).
      destruct (impossible_invoked i plan sigma own front ret J N (S (S (S (S n)))) a tag H old cs There Seen)
        as (qs & saved & R & f & answer & Walk & Call & BackAt & Unit & Effect).
      exists (pre ++ qs),saved,R,f,answer.
      split;[destruct Walk as (events & Steps & Price);eapply follow_part;
        [exists out;exact (conj Path (eq_trans Charge (eq_sym Free)))|exact Steps|exact Price]|].
      split;[|exact (conj BackAt (conj Unit Effect))].
      apply keep_course;[eapply course_app;[exact (proj1 Run)|exact (proj1 Call)]|].
      destruct answer;intros [Lost|Lost];discriminate Lost. }
  destruct Both as (es & saved & R & f & answer & Path & Run & Seen & Unit & new & ns & xs & ->).
  set (cell := Cell new (around (with_disjunctions H ns) xs)).
  set (B := update a cell M).
  eapply (truth_finish i sigma own h k K M n a term ds limits G r St (Syntax.Lit w s z) holds n
    plan es sigma saved ret F (update a cell N) f answer [] (State B f) answer);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|lia| |apply followed_copy;exact Path|
      exact Run|exact Seen| | |].
  - do 5 eexists. split;[|exact Intro]. destruct (Bool.eqb (negb (Z.eqb z 0)) holds);lia.
  - destruct answer;now left.
  - unfold N,lit_heap,eq_memory,holds_heap. do 2 rewrite update_cons_ne by lia. destruct answer.
    + destruct Unit as (ok & value & ->). cbn [ends]. rewrite Exit. do 2 apply pass_leave. apply resting.
    + do 2 apply pass_drop. apply resting.
  - intros _. exact (compared_links _ _ _ _ _ _ new ns xs _ _ _ _ _ _ _ _ Obj Links).
Qed.
