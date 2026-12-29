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
From CppL Require Import NativeUnrTableBuildTruthEntry NativeUnrTableIndexGuard NativeUnrTableBuildBoundsReturn.

From CppL Require Import NativeUnrTableBuildTruthNegation NativeUnrTableBuildTruthDispatch
  NativeUnrTableStored NativeUnrTableMachine NativeUnrTableBuildWrapTools
  NativeUnrTableBuildSameSign NativeUnrTableBuildEither NativeUnrTableBuildLiteral.
From CppL Require Import NativeUnrTableBuildUnbounded NativeUnrTableBuildProduct NativeUnrTableBuildOutside
  NativeUnrTableBuildTruthLiteral NativeUnrTableStaticProductEntry NativeUnrTableBuildResult
  NativeUnrTableBuildOperands NativeUnrTableBuildContinue.
From CppL Require NativeKernelLinearConstraints NativeUnrTableSites.

Definition fallback_tail := Eval vm_compute in match representable_code with
  | SSeq _ rest => rest | _ => SSkip end.
Definition fallback_body a p n := rest_truth a p n fallback_tail.
Definition fit_statements := Eval vm_compute in match representable_code with
  | SSeq (SIf _ _ _ (SBlock b) _) rest => b | _ => SSkip end.
Definition fit_exit a p n c :=
  then_ (done c) (done CNext)
    (fun z => then_ (done z)
      (run_statement division_kind None (prim_env a p n) fallback_tail (fun _ => done CNext))
      (fun u => Leave (truth_exit u))).
Definition fit_exact a p n := operand_local (prim_env a p n) fit_statements "exact" (fit_exit a p n).
Definition fit_local a p n d :=
  let env := prim_env a p n in
  let init := match fit_statements with SSeq (SDecl _ _ init) _ => init | _ => IEq EThis end in
  let ty := declared_type kernel_names kernel_global kernel_tables division_scope
       (NativeUnrSource.declared env) RAny init in
  ("exact",LObj ty (at_cell d))::env.
Definition fit_always a p n d :=
  let body := match fit_statements with
  | SSeq _ (SSeq _ (SSeq _ body)) => body | _ => SSkip end in
  operand_local (fit_local a p n d) body "always" (fun u => Leave (fit_exit a p n u)).

Lemma exact_called : forall E a p cl M n holds o w s x y K d,
  let b := primitive_pointer p cl in let N := primitive_heap M n holds p cl in
  primitive_data a p cl M n holds o w s [x;y] ->
  passage E [] (Running (branch_truth a p n representable_code true) K (State N d))
    (Running (Invoke 444 [RLoc (at_cell a);RLoc b] (fit_exact a p n)) K (State N d)).
Proof.
  intros * (_ & _ & _ & _ & fields & Builder).
  assert (Ptr : fetch N (at_cell (S (S n))) = Some (VPtr (Some b)))
    by apply (NativeCxxLogic.fetch_here _ _ _ [] _).
  expose_source.
  do 2 (eapply pass_load;[exact Ptr|reflexivity|reflexivity|expose_source]).
  eapply pass_peek;[exact Builder|reflexivity|apply resting].
Qed.

Local Ltac test_optional :=
  expose_source;apply pass_begin;expose_source;
  do 3 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]);
  eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source];
  eapply pass_load;[exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _)|reflexivity|reflexivity|expose_source].
Definition exact_box choice := VExp (ROpt (RClass C_Expression)) (RClass C_CoreError) true
  (NativeKernelLinear.enc_optional_expression choice).
Definition exact_heap M (d : nat) choice := (d,Cell 0 (exact_box choice))::M.
Definition exact_pointer d := extend 0 (extend 0 (at_cell d) PSome) PSome.
Definition exact_exit (ret : rv -> command) :=
  forall ok v, let result := RVal (VExp RUnit (RClass C_CoreError) ok v) in
  ret result = Leave (Leave (Leave (Return result))).

Lemma from_exact : forall E M n a p b d rs z holds fields K,
  let N := exact_heap M d (Some (rs,z)) in
  fetch N (at_cell (S (S n))) = Some (VPtr (Some b)) ->
  fetch N (at_cell n) = Some (VBool holds) ->
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  exists ret, exact_exit ret /\
  passage E [] (Running (fit_exact a p n (RVal (exact_box (Some (rs,z))))) K (State M d))
    (Running (checked_exact holds a (exact_pointer d) (NativeCxxValue.member b F_type) ret)
      (Automatic d::K) (State N (S (S d)))).
Proof.
  intros * Ptr Flag Obj.
  destruct (primitive_marks b) as (Plain & _).
  destruct holds;eexists;split.
  2,4: test_optional;eapply pass_load;[exact Flag|reflexivity|reflexivity|expose_source];
    apply pass_order;intro digit;cbv beta;
    bounds_arguments E digit [RLoc (exact_pointer d);RLoc (NativeCxxValue.member b F_type)];
    [constructor;[intro k;expose_source|constructor;[intro k;expose_source|constructor]]
    |expose_source;eapply pass_peek;[exact Obj|reflexivity|apply resting]].
  2,4: do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]);
    eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source];
    do 2 (eapply pass_load;[exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _)|reflexivity|reflexivity|expose_source]);
    eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|apply resting].
  2,3: rewrite Plain;expose_source;
    do 2 (eapply pass_load;[exact Ptr|reflexivity|reflexivity|expose_source]);apply resting.
  all: intros [] v;reflexivity.
Qed.

Lemma from_nonlinear : forall E M n a p b d fields K,
  let N := exact_heap M d None in
  fetch N (at_cell (S (S n))) = Some (VPtr (Some b)) ->
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  passage E [] (Running (fit_exact a p n (RVal (exact_box None))) K (State M d))
    (Running (product_start a b (fit_always a p n d)) (Automatic d::K) (State N (S d))).
Proof.
  intros * Ptr Obj. test_optional.
  do 2 (eapply pass_load;[exact Ptr|reflexivity|reflexivity|expose_source]).
  eapply pass_peek;[exact Obj|reflexivity|apply resting].
Qed.

Definition always_box flag := VExp (RInt KBool) (RClass C_CoreError) true (VBool flag).
Definition always_heap M (f : nat) flag := (f,Cell 0 (always_box flag))::M.

Lemma fall_through : forall E M n a p d f K,
  passage E [] (Running (fit_always a p n d (product_answer false))
      (Automatic d::K) (State (exact_heap M d None) f))
    (Running (fallback_body a p n) K (State M (S f))).
Proof.
  intros *. expose_source. apply pass_begin. expose_source.
  do 3 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]).
  eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  eapply pass_load;[exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _)|reflexivity|reflexivity|expose_source].
  do 2 apply pass_leave. apply resting.
Qed.

Lemma product_decided : forall E M n a p d f holds fields K,
  let N := always_heap (exact_heap M d None) f true in
  fetch N (at_cell n) = Some (VBool holds) ->
  fetch N (at_cell a) = Some (VObj C_Builder fields) ->
  exists ret, comparison_return ret /\
    let cmd := if holds then ret (accepted VUnit) else impossible_call a ret in
    passage E [] (Running (fit_always a p n d (product_answer true))
      (Automatic d::K) (State (exact_heap M d None) f))
      (Running cmd (Automatic f::Automatic d::K) (State N (if holds then S f else S (S f)))).
Proof.
  intros * Flag Obj. destruct holds.
  1: exists (fun result => Leave (Leave (Leave (Leave (Return result)))));split.
  3: eexists;split.
  2,4: cbv zeta;expose_source;apply pass_begin;expose_source;
    do 3 (eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source]);
    eapply pass_part;[exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source];
    eapply pass_load;[exact (NativeCxxLogic.fetch_here_at _ _ _ [PSome] _)|reflexivity|reflexivity|expose_source];
    eapply pass_load;[exact Flag|reflexivity|reflexivity|expose_source].
  2: apply resting.
  2: apply pass_order;intro digit;cbv beta;binary_arguments;expose_source;
    eapply pass_peek;[exact Obj|reflexivity|apply resting].
  all: intros [] v;reflexivity.
Qed.

Definition fit_result (pos : option nat) :=
  match pos with Some _ => RInt KBool | None => ROpt (RClass C_Expression) end.
Definition fit_reply a p n pos :=
  match pos with Some d => fit_always a p n d | None => fit_exact a p n end.
Definition fit_place n K pos :=
  let F := Automatic (S (S n))::Automatic n::K in
  match pos with Some d => Automatic d::F | None => F end.
Definition fit_heap L pos := match pos with Some d => exact_heap L d None | None => L end.

Lemma fit_rejected : forall E M n a p cl holds pos f err,
  let N := primitive_heap M n holds p cl in
  core_error err ->
  passage E (rejection_cost f err)
    (Running (fit_reply a p n pos (RVal (VExp (fit_result pos) (RClass C_CoreError) false err)))
      (fit_place n [] pos) (State (fit_heap N pos) f))
    (ends Return [] (State M (rejection_clock f err)) (rejected_type E f err)).
Proof.
  intros * Err. destruct pos;revert err Err.
  - reject_operand "always" 4.
  - reject_operand "exact" 3.
Qed.

Lemma fit_declined : forall i sigma own h k K M n holds a p ds limits G r St o w s x y
    plan pre picks entry q L f pos prior slot gen cq gq xc xg rc rg,
  let c := ask_truth a p holds k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.Prim o w s [x;y] in
  let ret := fit_reply a p n pos in let J := fit_place n (Caller k::K) pos in
  let R := fit_heap (primitive_heap L n holds p q) pos in
  let node := (picks,ends ret J (State R f) prior) in
  let point := response_point (actual i) picks own entry ret J prior 0 in
  owed i -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_term P) -> root p <> a -> NativeKernelTrees.term_fits P ->
  (exists cmd frame0 frames heap clock, S (S n) < clock /\
    passage (actual i) [] (Running (ask_truth a p holds Return) [] (State M n))
      (Running cmd (frame0::frames) (State heap clock))) ->
  copy_walk (actual i) first pre point -> through_call i site (table_reply i plan) pre node ->
  client_at i point node -> fit_error (fit_result pos) prior ->
  completed_unit i own site first k K M n a ds limits G r
     (truth_post ds limits G St P holds) slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow At Builder Input Away Size Intro Copy Run Seen Early.
  set (F := fit_place n [] pos).
  assert (Frames : F ++ Caller k :: K = J) by (destruct pos;reflexivity).
  assert (Scope : scope_on (S n) (snd node)).
  { destruct prior,pos;cbn [node J fit_place ends snd scope_on NativeUnrBufferStack.automatics];
      first [now left|right;now left]. }
  assert (Stop : exists price t result,
    passage (actual i) price (ends ret F (State R f) prior) (ends Return [] t result) /\
    result <> Normal (accepted VUnit)).
  { destruct prior as [v|e].
    - destruct Early as [(e & Bad)|(err & Error & Eq)];[discriminate Bad|injection Eq as ->].
      exists (rejection_cost f err),(State L (rejection_clock f err)),(rejected_type (actual i) f err).
      split;[exact (fit_rejected _ L n a p q holds pos f err Error)|apply rejected_guard].
    - exists [],(State L f),(Thrown e). split;[|discriminate].
      destruct pos;cbn [ends F R fit_place fit_heap primitive_heap prim_heap holds_heap exact_heap];
        repeat apply pass_drop;apply resting. }
  destruct Stop as (price & t & result & Exit & Bad).
  eapply (truth_finish i sigma own h k K M n a p ds limits G r St P holds (S n)
    plan pre picks entry ret F R f prior price t result);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|lia|exact Intro|
     rewrite Frames;exact Copy|rewrite Frames;exact Run|rewrite Frames;exact Seen|rewrite Frames;exact Scope|
     exact Exit|intros Accept;contradiction].
Qed.

Definition fit_frames n d last :=
  let locals := [Automatic d;Automatic (S (S n));Automatic n] in
  match last with Some f => Automatic f :: locals | None => locals end.
Definition fit_cells L n holds p cl d choice last :=
  let B := exact_heap (primitive_heap L n holds p cl) d choice in
  match last with Some f => always_heap B f true | None => B end.

Lemma fit_answer : forall i sigma own h k K M n holds a p ds limits G r St o w s x y
    plan pre picks origin point cl L d choice last ret slot gen cq gq xc xg rc rg tag H old cs,
  let c := ask_truth a p holds k in let site := (sigma,Running c K (State M n)) in
  let first := at_host i sigma own h c K in let P := Syntax.Prim o w s [x;y] in
  let F := fit_frames n d last in let J := F ++ Caller k :: K in
  let N := fit_cells L n holds p cl d choice last in
  owed i -> client_at i first site ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M p = Some (enc_of_term P) -> root p <> a -> NativeKernelTrees.term_fits P ->
  (exists cmd frame0 frames heap clock, S (S n) < clock /\
    passage (actual i) [] (Running (ask_truth a p holds Return) [] (State M n))
      (Running cmd (frame0::frames) (State heap clock))) ->
  a < n -> n < d -> (match last with None => True | Some f => d < f end) ->
  lookup a L = Some (Cell tag (around (with_disjunctions H old) cs)) ->
  builder_links a L slot gen cq gq xc xg rc rg ->
  copy_walk (actual i) first pre point -> through_call i site (table_reply i plan) pre origin ->
  (match last with None => exact_exit ret | Some _ => comparison_return ret end) ->
  bounds_exit i origin point plan picks own ret J a N H ->
  completed_unit i own site first k K M n a ds limits G r
     (truth_post ds limits G St P holds) slot gen cq gq xc xg rc rg.
Proof.
  intros * Ow At Builder Input Away Size Intro Early Later Late Get Links Copy Run Exit
    (es & saved & T & f & answer & Walk & Call & BackAt & Unit & new & ns & xs & ->).
  set (item := Cell new (around (with_disjunctions H ns) xs)).
  set (B := update a item L).
  assert (Shape : update a item N = fit_cells B n holds p cl d choice last).
  { unfold N,B,fit_cells. destruct last;unfold always_heap,exact_heap,primitive_heap,prim_heap,holds_heap;
    rewrite !update_cons_ne by lia;reflexivity. }
  eapply (truth_finish i sigma own h k K M n a p ds limits G r St P holds (S n)
    plan (pre ++ es) picks saved ret F (update a item N) f answer [] (State B f) answer);
    [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|lia|exact Intro| | |exact BackAt| | |].
  - eapply copy_join;[exact Copy|]. apply followed_copy. exact Walk.
  - apply keep_course;[eapply course_app;[exact (proj1 Run)|exact (proj1 Call)]|].
    destruct answer;intros [Lost|Lost];discriminate Lost.
  - destruct answer,last;cbn [F fit_frames snd ends app scope_on NativeUnrBufferStack.automatics];
      right;first [now left|right;now left].
  - rewrite Shape. destruct answer.
    + destruct Unit as (ok & value & ->). destruct last;cbn [ends];rewrite Exit;
        repeat apply pass_leave;apply resting.
    + destruct last;repeat apply pass_drop;apply resting.
  - intros _. exact (compared_links _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Get Links).
Qed.


Definition boolean_tail i own site first k K M n a p ds limits G r term holds slot gen cq gq xc xg rc rg :=
  (exists cmd frame0 frames heap clock, S (S n) < clock /\
    passage (actual i) [] (Running (ask_truth a p holds Return) [] (State M n))
      (Running cmd (frame0::frames) (State heap clock))) /\
  exists plan pre picks entry L addr f U extra,
    let N := prim_heap L n holds addr in let J := prim_frames n k K in
    let cmd := fallback_body a p n in
    let point := at_host i picks own entry cmd J in let node := (picks,Running cmd J (State N f)) in
    copy_walk (actual i) first pre point /\ through_call i site (table_reply i plan) pre node /\
    client_at i point node /\ NativeKernelLinear.builder_at N a ds limits G r U /\
    builder_links a N slot gen cq gq xc xg rc rg /\ accounted U /\ cache_room extra U /\
    (Z.of_nat extra <= 3 * 2 ^ 63)%Z /\ fetch N p = Some (enc_of_term term).

Theorem representable_truth : forall i own a ds limits G r slot gen cq gq xc xg rc rg o w s x y,
  Linear.is_fits o = true ->
  forall sigma h k K M n St p holds extra,
    let term := Syntax.Prim o w s [x;y] in
    let cmd := ask_truth a p holds k in let site := (sigma,Running cmd K (State M n)) in
    let first := at_host i sigma own h cmd K in
    owed i -> fit (environment i) -> client_at i first site ->
    NativeKernelLinear.builder_at M a ds limits G r St ->
    builder_links a M slot gen cq gq xc xg rc rg ->
    accounted St -> cache_room extra St -> (Z.of_nat (extra + 3) <= 3 * 2 ^ 63)%Z ->
    fetch M p = Some (enc_of_term term) -> root p <> a -> NativeKernelTrees.term_fits term ->
    completed_unit i own site first k K M n a ds limits G r
      (truth_post ds limits G St term holds) slot gen cq gq xc xg rc rg \/
    boolean_tail i own site first k K M n a p ds limits G r term holds slot gen cq gq xc xg rc rg.
Proof.
  intros * Op. intros * Ow Fit At Builder Links Acc Room Bound Input Away Size.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Early. change (a < n) in Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Input Low) as Back.
  pose proof Input as Get. unfold fetch in Get.
  destruct (lookup (root p) M) as [cl|] eqn:Found;[|discriminate Get].
  destruct (current p cl) eqn:Live;[|discriminate Get].
  set (b := primitive_pointer p cl). set (N := primitive_heap M n holds p cl).
  set (F := prim_frames n k K). set (c := S (S (S (S (S (S n)))))).
  pose proof Size as (Width & Count & X & Y & _).
  pose proof (primitive_fields a p cl M n holds o w s [x;y] fields Back Found Live Input Early Obj) as Data.
  pose proof (select_truth (actual i) a p cl M n holds o w s [x;y] k K Back Found Live Input
    Data Count (andb_false_r _)) as Dispatch.
  assert (No : Linear.is_comparison o = false) by (destruct o;discriminate Op || reflexivity).
  unfold selected_command,selected_clock,compares,represents in Dispatch. rewrite No,Op in Dispatch.
  pose proof (exact_called (actual i) a p cl M n holds o w s x y F c Data) as NextCall.
  assert (Intro : exists cmd frame0 frames heap clock, S (S n) < clock /\
    passage (actual i) [] (Running (ask_truth a p holds Return) [] (State M n))
      (Running cmd (frame0::frames) (State heap clock))).
  { exists (prim_body a p n),(Automatic (S (S n))),[Automatic n;Caller Return],N,(S (S (S n))).
    split;[lia|]. exact (prim_enter (actual i) a p Return [] M n _ holds cl 3
      (NativeKernelLinear.enc_prim o w s [x;y]) Back Found Live Input eq_refl eq_refl). }
  set (test := Invoke 444 [RLoc (at_cell a);RLoc b] (fit_exact a p n)).
  set (base := actual_plan i).
  destruct (reads_client i base sigma own cmd K (State M n) test F (State N c)
    (passage_join _ _ _ _ _ _ Dispatch NextCall) h At)
    as (pre & out & live & Walk & Free & Charge & End & Here).
  pose proof Data as (Slot & _ & Prim & _).
  assert (Model : NativeKernelLinear.builder_at N a ds limits G r St).
  { unfold N,primitive_heap,prim_heap,holds_heap. do 2 (apply builder_above;[|lia]). exact Builder. }
  assert (Current : builder_links a N slot gen cq gq xc xg rc rg).
  { unfold N,primitive_heap,prim_heap,holds_heap. do 2 (apply links_above;[|lia]). exact Links. }
  destruct (unbounded_invoked i sigma own live (fit_exact a p n) F N c a b o ds limits G r St x y w s
    slot gen cq gq xc xg rc rg extra Op Ow Fit Here Model Current Acc Room ltac:(lia) Prim Away X Y Width)
    as (plan & hist & tau & held & R & d & result & Copy & Run & Seen & Paid & (cell & Changed) & Outcome).
  set (policy := combine_turns (sigma,Running test F (State N c)) base plan).
  pose proof (join_same _ _ _ _ _ _ _ _ End Run
    ltac:(destruct result;intros [Lost|Lost];discriminate Lost)) as Through.
  fold policy in Through.
  assert (Prefix : copy_walk (actual i) first pre (at_host i sigma own live test F)).
  { apply followed_copy. exists out. exact (conj Walk (eq_trans Charge (eq_sym Free))). }
  pose proof (copy_join _ _ _ _ _ _ Prefix Copy) as Full.
  set (L := update a cell M).
  assert (Shape : R = primitive_heap L n holds p cl).
  { rewrite Changed. unfold N,primitive_heap,prim_heap,holds_heap. do 2 rewrite update_cons_ne by lia. reflexivity. }
  rewrite Shape in Through,Seen,Outcome.
  destruct Outcome as [Err|(U & ex & ey & AtU & Saved & Good & Space & Ok & Both & Choice)].
  { left. exact (fit_declined i sigma own h k K M n holds a p ds limits G r St o w s x y
      policy (pre ++ hist) tau held cl L d None result slot gen cq gq xc xg rc rg
      Ow At Builder Input Away Size Intro Full Through Seen Err). }
  set (B := primitive_heap L n holds p cl).
  assert (Old : S (S n) < d).
  { destruct Choice as [(-> & _)|(rs & z & -> & _)];pose proof (running_below _ _ _ _ _ _ _ _ Seen) as LowR;
    exact (LowR _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  destruct (ready_bounds _ _ _ _ _ _ _ AtU) as (tag & H & old & cs & GetB).
  assert (GetL : lookup a L = Some (Cell tag (around (with_disjunctions H old) cs))).
  { unfold primitive_heap,prim_heap,holds_heap in GetB.
    do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne in GetB by lia. exact GetB. }
  assert (LinksL : builder_links a L slot gen cq gq xc xg rc rg).
  { unfold primitive_heap,prim_heap,holds_heap in Saved. do 2 (apply links_below in Saved;[|lia]). exact Saved. }
  assert (ReadB : fetch B b = Some (NativeKernelLinear.enc_prim o w s [x;y])).
  { unfold B. rewrite <- Shape,Changed. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
    exact Prim. }
  assert (Ptr : forall choice, fetch (exact_heap B d choice) (at_cell (S (S n))) = Some (VPtr (Some b))).
  { intro choice. unfold exact_heap. rewrite NativeCxxLogic.fetch_there by (cbn;lia).
    apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
  destruct (bounds_builder _ _ _ _ _ GetB) as (fs & This).
  assert (Obj' : forall choice, fetch (exact_heap B d choice) (at_cell a) = Some (VObj C_Builder fs)).
  { intro choice. unfold exact_heap. rewrite NativeCxxLogic.fetch_there by (cbn;lia). exact This. }
  destruct Choice as [(-> & Mul)|(rs & z & -> & Wide & D & m & Held & Small & Owner)].
  2: { left. set (choice := Some (rs,z)). set (T := exact_heap B d choice).
    set (J := Automatic d :: F).
    assert (Flag : fetch T (at_cell n) = Some (VBool holds)).
    { unfold T,exact_heap,B,primitive_heap,prim_heap. do 2 rewrite NativeCxxLogic.fetch_there by (cbn;lia).
      apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
    destruct (from_exact (actual i) B n a p b d rs z holds fs F (Ptr choice) Flag (Obj' choice))
      as (ret & Exit & Text).
    set (invoke := checked_exact holds a (exact_pointer d) (NativeCxxValue.member b F_type) ret).
    destruct (response_progress i site (pre ++ hist) policy tau own held (fit_exact a p n) F B d
      (some_expression rs z) (fun _ => invoke) J (State T (S (S d))) (Normal (RVal VUnit)) [] Through Seen Text)
      as (es & events & top & Cost & NoCost & Advance & Path & Now).
    assert (GetT : lookup a T = Some (Cell tag (around (with_disjunctions H old) cs))).
    { unfold T,exact_heap. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact GetB. }
    assert (Ty : fetch T (NativeCxxValue.member b F_type) = Some (type_value w s)).
    { unfold T,exact_heap. rewrite NativeCxxLogic.fetch_there by (change (root p <> d);lia).
      exact (proj1 (primitive_parts _ _ _ _ _ _ _ ReadB)). }
    pose proof (exact_invoked i policy tau own top ret J T (S (S d)) holds a (exact_pointer d)
      (NativeCxxValue.member b F_type) rs z w s tag H old cs GetT
      (NativeCxxLogic.fetch_here_at _ _ _ [PSome;PSome] _) ltac:(change (d <> a);lia)
      (conj Wide (ex_intro _ D (ex_intro _ m (conj Held Small)))) Ty Away Ok Now) as Done.
    eapply (fit_answer i sigma own h k K M n holds a p ds limits G r St o w s x y
      policy ((pre ++ hist) ++ es) tau _ _ cl L d choice None ret slot gen cq gq xc xg rc rg tag H old cs);
      [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|exact Intro|exact Early|lia|exact I|
       exact GetL|exact LinksL| |exact Path|exact Exit|exact Done].
    eapply copy_join;[exact Full|]. apply followed_copy. exists events.
    exact (conj (physical_client _ _ _ Advance) (eq_trans NoCost (eq_sym Cost))). }
  subst o.
  set (T := exact_heap B d None). set (J := Automatic d::F).
  set (cb := fit_always a p n d). set (test2 := product_start a b cb).
  destruct (response_progress i site (pre ++ hist) policy tau own held (fit_exact a p n) F B d ub_none
    (fun _ => test2) J (State T (S d)) (Normal (RVal VUnit)) [] Through Seen
    (from_nonlinear (actual i) B n a p b d fs F (Ptr None) (Obj' None)))
    as (es & events & top & Cost & NoCost & Advance & Path & Now).
  assert (ToProduct : copy_walk (actual i) first ((pre ++ hist) ++ es) (at_host i tau own top test2 J)).
  { eapply copy_join;[exact Full|]. apply followed_copy. exists events.
    exact (conj (physical_client _ _ _ Advance) (eq_trans NoCost (eq_sym Cost))). }
  assert (ReadT : fetch T b = Some (NativeKernelLinear.enc_prim Syntax.MulFits w s [x;y])).
  { unfold T,exact_heap. rewrite NativeCxxLogic.fetch_there by (change (root p <> d);lia). exact ReadB. }
  destruct (product_invoked i tau own top cb J T (S d) a b ds limits G r U x y w s
    slot gen cq gq xc xg rc rg (extra + 2) St ex ey Ow Fit Now
    ltac:(apply builder_above;[exact AtU|lia]) ltac:(apply links_above;[exact Saved|lia])
    Good Space ltac:(lia) ReadT Away X Y Ok (proj1 Acc) Both)
    as (turns & qs & picks & entry & Q & f & answer & Steps & Calls & BackAt & _ & (item & Updated) & Reply).
  set (pi := combine_turns (tau,Running test2 J (State T (S d))) policy turns).
  set (history := ((pre ++ hist) ++ es) ++ qs).
  pose proof (copy_join _ _ _ _ _ _ ToProduct Steps) as ToAnswer.
  pose proof (join_same _ _ _ _ _ _ _ _ Path Calls
    ltac:(destruct answer;intros [Lost|Lost];discriminate Lost)) as Joined.
  change (through_call i site (table_reply i pi) history (picks,ends cb J (State Q f) answer)) in Joined.
  set (W := update a item L). set (A := primitive_heap W n holds p cl).
  assert (ShapeQ : Q = exact_heap A d None).
  { rewrite Updated. unfold T,exact_heap,B,A,primitive_heap,prim_heap,holds_heap.
    do 3 rewrite update_cons_ne by lia. reflexivity. }
  rewrite ShapeQ in BackAt,Joined,Reply.
  destruct Reply as [Err|((flag & ->) & Model' & Links')].
  { left. exact (fit_declined i sigma own h k K M n holds a p ds limits G r St Syntax.MulFits w s x y
      pi history picks entry cl W f (Some d) answer slot gen cq gq xc xg rc rg
      Ow At Builder Input Away Size Intro ToAnswer Joined BackAt Err). }
  assert (Late : d < f).
  { exact (running_below _ _ _ _ _ _ _ _ BackAt _ _ (NativeCxxHeapLogic.lookup_cons_eq _ _ _)). }
  apply NativeKernelLinearConstraints.builder_at_pop in Model';[|lia].
  apply links_below in Links';[|lia].
  destruct flag.
  2: { right. split;[exact Intro|].
    destruct (response_progress i site history pi picks own entry cb J (exact_heap A d None) f
      (Normal (product_answer false)) (fun _ => fallback_body a p n) F (State A (S f))
      (Normal (RVal VUnit)) [] Joined BackAt (fall_through (actual i) A n a p d f F))
      as (tail & actions & saved & FreeTail & Price & Move & Done & Ready).
    exists pi,(history ++ tail),picks,saved,W,(Some b),(S f),U,(extra + 2).
    split.
    - eapply copy_join;[exact ToAnswer|]. apply followed_copy. exists actions.
      exact (conj (physical_client _ _ _ Move) (eq_trans Price (eq_sym FreeTail))).
    - split;[exact Done|]. split;[exact Ready|]. split;[exact Model'|]. split;[exact Links'|].
      split;[exact Good|]. split;[exact Space|]. split;[lia|].
      unfold prim_heap,holds_heap. do 2 rewrite NativeCxxLogic.fetch_there by lia.
      unfold W,L,fetch. do 2 rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Input. }
  left. set (Z0 := always_heap (exact_heap A d None) f true). set (K0 := Automatic f::J).
  destruct (ready_bounds _ _ _ _ _ _ _ Model') as (g & G0 & ns & xs & GetA).
  assert (GetW : lookup a W = Some (Cell g (around (with_disjunctions G0 ns) xs))).
  { unfold A,primitive_heap,prim_heap,holds_heap in GetA.
    do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne in GetA by lia. exact GetA. }
  assert (GetZ : lookup a Z0 = Some (Cell g (around (with_disjunctions G0 ns) xs))).
  { unfold Z0,always_heap,exact_heap. do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact GetA. }
  destruct (bounds_builder _ _ _ _ _ GetZ) as (fields' & ObjZ).
  assert (Holds : fetch Z0 (at_cell n) = Some (VBool holds)).
  { unfold Z0,always_heap,exact_heap,A,primitive_heap,prim_heap.
    do 3 rewrite NativeCxxLogic.fetch_there by (cbn;lia). apply (NativeCxxLogic.fetch_here _ _ _ [] _). }
  destruct (product_decided (actual i) A n a p d f holds fields' F Holds ObjZ) as (ret & Exit & Text).
  unfold A,primitive_heap,prim_heap,holds_heap in Links'. do 2 (apply links_below in Links';[|lia]).
  eapply (fit_answer i sigma own h k K M n holds a p ds limits G r St Syntax.MulFits w s x y
      pi history picks (picks,Running (cb (product_answer true)) J (State (exact_heap A d None) f))
      (at_host i picks own entry (cb (product_answer true)) J) cl W d None (Some f) ret
      slot gen cq gq xc xg rc rg g G0 ns xs);
     [exact Ow|exact At|exact Builder|exact Input|exact Away|exact Size|exact Intro|exact Early|lia|exact Late|
      exact GetW|exact Links'|exact ToAnswer|exact Joined|exact Exit|].
  destruct holds.
  - destruct (reads_client i pi picks own (cb (product_answer true)) J (State (exact_heap A d None) f)
      (ret (accepted VUnit)) K0 (State Z0 (S f)) Text entry BackAt)
      as (tail & events' & front & Move & Free' & Charge' & Done & Seen').
    exists tail,front,Z0,(S f),(Normal (accepted VUnit)).
    split;[exists events';exact (conj Move (eq_trans Charge' (eq_sym Free')))|].
    split;[exact Done|]. split;[exact Seen'|]. split;[now exists true,VUnit|].
    exists g,ns,xs. symmetry. now apply NativeUnrTableSites.update_same.
  - destruct (reads_client i pi picks own (cb (product_answer true)) J (State (exact_heap A d None) f)
      (impossible_call a ret) K0 (State Z0 (S (S f))) Text entry BackAt)
      as (tail & events' & front & Move & Free' & Charge' & Done & Seen').
    destruct (impossible_invoked i pi picks own front ret K0 Z0 (S (S f)) a g G0 ns xs GetZ Seen')
      as (last & saved & Final & stop & ans & Trace & Call & AtEnd & Unit & Effect).
    exists (tail ++ last),saved,Final,stop,ans.
    split;[destruct Trace as (actions & Steps' & Price);eapply follow_part;
      [exists events';exact (conj Move (eq_trans Charge' (eq_sym Free')))|exact Steps'|exact Price]|].
    split;[|exact (conj AtEnd (conj Unit Effect))].
    apply keep_course;[eapply course_app;[exact (proj1 Done)|exact (proj1 Call)]|].
    destruct ans;intros [Lost|Lost];discriminate Lost.
Qed.
