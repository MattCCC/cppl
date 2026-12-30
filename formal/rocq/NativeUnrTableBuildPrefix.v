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
From CppL Require Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput NativeUnrTableClientCalls.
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

Lemma builder_above : forall N a ds limits G r St n c,
  NativeKernelLinear.builder_at N a ds limits G r St -> a < n ->
  NativeKernelLinear.builder_at ((n,c) :: N) a ds limits G r St.
Proof.
  intros * (g & b & pc & pl & lv & revision & q & first & t & before & after &
    At & Obj & Pc & Ctx & Fits & Pl & Lim & Limits & Env & Q & Size & Read & Rest) Later.
  exists g,b,pc,pl,lv,revision,q,first,t,before,after.
  rewrite NativeCxxHeapLogic.lookup_cons_ne, !NativeCxxLogic.fetch_there by lia.
  exact (conj At (conj Obj (conj Pc (conj Ctx (conj Fits (conj Pl (conj Lim (conj Limits
    (conj Env (conj Q (conj Size (conj Read Rest)))))))))))).
Qed.

Lemma builder_scope : forall M a ds limits G r St n N,
  NativeKernelLinear.builder_at M a ds limits G r St -> a < S n ->
  took_level a M r N ->
  NativeKernelLinear.builder_at (memory (frame_at a N n (has_level r))) a ds limits G (Nat.pred r) St.
Proof.
  intros * Current Earlier Put.
  apply builder_above; [|exact Earlier]. destruct r as [|r].
  - now rewrite (Put : N = M).
  - pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Current))) as Bound.
    exact (proj1 (NativeKernelLinearRanges.builder_fuel_set _ _ _ _ _ _ _ r N Current ltac:(lia) Put)).
Qed.

Definition builder_value a term ty k :=
  Invoke 440 [RLoc (at_cell a); RLoc term; RLoc ty] k.
Definition frame_env a term ty n :=
  [("frame",LObj (RClass 9%positive) (at_cell (S n)));
   ("type",LRef (RClass C_IntType) ty); ("term",LRef (RClass C_Term) term);
   ("this",LRef RAny (at_cell a))].
Definition framed_exit n c :=
  Leave (quiet (close_scope n) (fun _ =>
    Leave (then_ (done c) (done CNext) (fun u => NativeUnrSource.returned subtract_kind u Return)))).
Definition frame_tail := Eval vm_compute in match kernel_function 440 with
  | Some f => match fn_body f with Some (SBlock (SSeq _ (SSeq _ t))) => t | _ => SSkip end
  | _ => SSkip end.
Definition normal_code a term ty n :=
  run_statement subtract_kind None (frame_env a term ty n) frame_tail
    (fun _ => done CNext) (framed_exit n).
Definition limit_after a term ty n result :=
  NativeUnrSource.finish kernel_layout subtract_kind result
    (fun c => then_ (done c) (run_statement subtract_kind None (frame_env a term ty n) frame_tail
       (fun _ => done CNext)) (framed_exit n)).
Definition checked_tail := Eval vm_compute in match frame_tail with SSeq _ body => body | _ => SSkip end.
Definition normalized_type env :=
  declared_type kernel_names kernel_global kernel_tables division_scope
    (NativeUnrSource.declared env) RAny (IEq (ECall (EMethod EThis true 89 438) [EId "term" []])).
Definition normalized_after a term ty n result :=
  let env := frame_env a term ty n in
  NativeUnrLibrary.into kernel_layout RAny result (fun v =>
    NativeUnrSource.with_object kernel_tables kernel_marks None RAny v
      (fun p => run_statement subtract_kind None (("normalized",LObj (normalized_type env) p)::env)
                  checked_tail (fun _ => done CNext)) (framed_exit n)).
Definition normal_call a term ty n :=
  Invoke 438 [RLoc (at_cell a); RLoc term] (normalized_after a term ty n).

Local Ltac body_at n args :=
  let decl := eval vm_compute in (kernel_function n) in
  let code := match decl with Some ?f => f end in
  let Decl := fresh "Decl" in
  let Entry := fresh "Entry" in
  assert (Decl : kernel_function n = Some code) by (vm_compute; reflexivity);
  pose proof (NativeUnrRunWithin.entered_function n code 0%N args Decl) as Entry;
  cbn [NativeUnrMarks.variant] in Entry;
  rewrite Entry; clear Entry Decl.
Local Ltac head_command :=
  lazymatch goal with |- paired ?c ?K ?s ?last ?F ?u =>
    let cmd := eval hnf in c in change (paired cmd K s last F u)
  end.
Local Ltac control_step :=
  refine (paired_step _ _ _ (Action Control) _ _ _ _ _ _ _ _ eq_refl _);
    [split; [reflexivity|intros; split; first [exact I|reflexivity]]
    |intros E pick; reflexivity|].

Lemma enter_value : forall a term ty M n r N k K x w s,
  a < n -> (Z.of_nat r < 4294967296)%Z -> fetch M (fuel_place a) = Some (enc_fuel r) ->
  took_level a M r N ->
  fetch M term = Some (enc_of_term x) ->
  fetch M ty = Some (type_value w s) ->
  paired (builder_value a term ty k) K (State M n)
    (if has_level r then normal_code a term ty n else report_limit (limit_after a term ty n))
    (division_stack n k K) (frame_at a N n (has_level r)).
Proof.
  intros * Low Bound Read Store Arg Ty.
  unfold builder_value. control_step. body_at 440%positive [RLoc (at_cell a);RLoc term;RLoc ty].
  head_command. eapply paired_peek; [exact Arg|intros; discriminate|].
  head_command. eapply paired_peek; [exact Ty|intros; discriminate|].
  head_command. eapply paired_peek; [exact Read|intros; discriminate|].
  head_command. refine (checked_scope a M n r N _ _ _ _ _ Low Bound Read Store _).
  head_command. apply paired_begin. control_step.
  head_command. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  head_command. cbn [born memory next]. control_step.
  body_at 28%positive [RLoc (at_cell (S n))]. control_step.
  head_command. eapply paired_load;
    [unfold fetch; cbn [born memory next root at_cell member lookup]; rewrite Nat.eqb_refl; reflexivity
    |reflexivity|intros; discriminate|].
  control_step. control_step.
  destruct r; apply paired_rest.
Qed.

Lemma call_normal : forall E a term ty n K M f fields,
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  passage E [] (Running (normal_code a term ty n) K (State M f))
     (Running (normal_call a term ty n) K (State M f)).
Proof.
  intros * Obj. expose_source.
  eapply pass_peek; [exact Obj|reflexivity|expose_source]. apply resting.
Qed.

Definition after_frame a term ty n r :=
  if has_level r then normal_call a term ty n else report_limit (limit_after a term ty n).
Local Abbreviation prefix_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Lemma activate_client : forall i u sigma own a term ty k K M n ds limits G r St x w s,
  NativeCxxLogic.below n M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> fetch M ty = Some (type_value w s) ->
  exists N,
    let st := frame_at a N n (has_level r) in
    took_level a M r N /\ NativeKernelLinear.builder_at (memory st) a ds limits G (Nat.pred r) St /\
    NativeKernelLinearMembers.away a M (memory st) /\
    forall h, let run := builder_value a term ty k in
      let F := division_stack n k K in let cmd := after_frame a term ty n r in
      let origin := (sigma,Running run K (State M n)) in
      client_at i (at_host i sigma own h run K) origin ->
      exists es events held,
        prefix_walk (at_host i sigma own h run K) events (at_host i sigma own held cmd F) /\
        requests es = [] /\ requests events = [] /\
        through_call i origin (table_reply i u) es (sigma,Running cmd F st) /\
        client_at i (at_host i sigma own held cmd F) (sigma,Running cmd F st).
Proof.
  intros * Below Model Arg Ty.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model) as (Fuel & Level & Bound).
  assert (Low : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Fuel Below).
  assert (Small : (Z.of_nat r < 4294967296)%Z) by (unfold fuel_bound in Bound; lia).
  assert (Take : exists N, took_level a M r N).
  { destruct r; [now exists M|].
    exact (NativeKernelLinearRanges.assign_fetched false M (fuel_place a) F_remaining_ _
      (V_index r) ltac:(repeat constructor) Level). }
  destruct Take as [N Put].
  pose proof (builder_scope M a ds limits G r St n N Model ltac:(lia) Put)
    as Current.
  pose proof (enter_value a term ty M n r N k K x w s Low Small Fuel Put Arg Ty) as Steps.
  exists N. split; [exact Put|]. split; [exact Current|]. split.
  - intros p v Apart Read.
    cbn [frame_at born memory next]. rewrite NativeCxxLogic.fetch_there.
    + destruct r; [now rewrite (Put : N = M)|].
      unfold fetch. rewrite (NativeCxxHeapLogic.assign_other _ _ _ _ _ Put Apart). exact Read.
    + pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Below). lia.
  - intros h run F cmd origin At.
    destruct (Steps i sigma own h At) as (es & saved & No & Walk & All & Back).
    set (body := if has_level r then normal_code a term ty n else report_limit (limit_after a term ty n)).
    set (st := frame_at a N n (has_level r)).
    assert (Move : passage (actual i) [] (Running body F st) (Running cmd F st)).
    { unfold body,cmd,after_frame. destruct (has_level r); [|apply resting].
      destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Current) as (fields & Obj).
      exact (call_normal _ _ _ _ _ _ _ _ _ Obj). }
    destruct (client_progress i origin es u sigma own saved body F (memory st) (next st)
      (fun _ => cmd) F st (Normal (RVal VUnit)) []
      ltac:(apply keep_course;[apply All|intros [Bad|Bad];discriminate]) Back Move)
      as (pre & out & live & Free & Empty & More & Path & Seen).
    exists (es ++ pre),(es ++ out),live.
    split;[exact (walks_together _ _ _ Walk _ _ More)|].
    split;[unfold requests in *;now rewrite flat_map_app,No,Free|].
    split;[unfold requests in *;now rewrite flat_map_app,No,Empty|exact (conj Path Seen)].
Qed.

Lemma activate_value : forall i u sigma own a term ty k K M n ds limits G r St x w s,
  NativeCxxLogic.below n M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> fetch M ty = Some (type_value w s) ->
  exists N,
    let st := frame_at a N n (has_level r) in
    took_level a M r N /\ NativeKernelLinear.builder_at (memory st) a ds limits G (Nat.pred r) St /\
    NativeKernelLinearMembers.away a M (memory st) /\
    reads_to i u sigma own (builder_value a term ty k) K (State M n)
      (after_frame a term ty n r) (division_stack n k K) st.
Proof.
  intros * Below Model Arg Ty.
  destruct (activate_client i u sigma own a term ty k K M n ds limits G r St x w s Below Model Arg Ty)
    as (N & Take & Current & Away & Steps).
  exists N. split;[exact Take|]. split;[exact Current|]. split;[exact Away|].
  intros h At. destruct (Steps h At) as (es & out & held & Walk & Rest).
  exists es,out,held. exact (conj (physical_client _ _ _ Walk) Rest).
Qed.

Definition normal_reply ds limits x v := expects (RClass C_Term) enc_of_term
  (fun t => NativeKernelTrees.term_fits t /\
     t = Normalize.norm (signature_of ds) (body_of ds) (S (max_term_depth limits)) x) v.

Lemma normal_client : forall i u sigma own h a term k K M c ds limits G r St x,
  let cmd := Invoke 438 [RLoc (at_cell a);RLoc term] k in
  let origin := (sigma,Running cmd K (State M c)) in
  client_at i (at_host i sigma own h cmd K) origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> NativeKernelTrees.term_fits x ->
  exists es tau f result held,
    let target := (tau,ends k K (State M f) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    through_call i origin (table_reply i u) es target /\ client_at i final target /\
    (owed i -> fit (environment i) -> u = turn (actual i) ->
      prefix_walk (at_host i sigma own h cmd K) es final) /\
    c <= f /\ charged (actual i) result (requests es) /\
    match result with
    | Normal v => normal_reply ds limits x v
    | Thrown e => NativeCxxLogic.only_allocation e
    end.
Proof.
  intros * At Model Read Fit.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Model) as Same.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
  set (pi := table_reply i u). set (E := replying (environment i) pi).
  pose proof (NativeKernelLinearTranslation.normal_at ds limits G M c a r St (RLoc term) x
    (NativeUnrRun.choosing_as E) NativeKernelCheckRefinement.normalizer Low Earlier Model Read Fit) as Method.
  destruct Method as ([[N f] v|[N f] e| |] & (depth & Stop) & Post); try contradiction.
  all: destruct Post as (Eq & Later & Good); change (N = M) in Eq; subst N.
  - pose proof (evaluated_report E 438 [RLoc (at_cell a);RLoc term] depth (State M c)
       (State M f) (Normal v) (Stop depth (le_n depth))) as Report.
    destruct (project_local i pi sigma own h 438 _ k K M c _ a _ _ M f _
       At Obj Same Later (conj eq_refl eq_refl) (normal_entry a term) Report)
      as (es & tau & cl & Cost & Run & Back & Moves).
    exists es,tau,f,(Normal v),(replaced a cl f h).
    split; [exact Run|]. split; [exact Back|]. split; [|exact (conj Later (conj Cost Good))].
    intros Ow Ready ->. apply Moves; [exact Ow|exact Ready|reflexivity].
  - pose proof (evaluated_report E 438 [RLoc (at_cell a);RLoc term] depth (State M c)
       (State M f) (Thrown e) (Stop depth (le_n depth))) as Report.
    destruct (project_local i pi sigma own h 438 _ k K M c _ a _ _ M f _
       At Obj Same Later (conj eq_refl eq_refl) (normal_entry a term) Report)
      as (es & tau & cl & Cost & Run & Back & Moves).
    exists es,tau,f,(Thrown e),(replaced a cl f h).
    split; [exact Run|]. split; [exact Back|]. split; [|exact (conj Later (conj Cost Good))].
    intros Ow Ready ->. apply Moves; [exact Ow|exact Ready|reflexivity].
Qed.

Lemma normal_response : forall i u sigma own h a term ty n K M c ds limits G r St x,
  let cmd := normal_call a term ty n in let k := normalized_after a term ty n in
  let origin := (sigma,Running cmd K (State M c)) in
  client_at i (at_host i sigma own h cmd K) origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M term = Some (enc_of_term x) -> NativeKernelTrees.term_fits x ->
  exists es tau f result held,
    let target := (tau,ends k K (State M f) result) in
    let final := response_point (actual i) tau own held k K result 0 in
    through_call i origin (table_reply i u) es target /\ client_at i final target /\
    (owed i -> fit (environment i) -> u = turn (actual i) ->
      physical_path (at_host i sigma own h cmd K) es final) /\
    c <= f /\ charged (actual i) result (requests es) /\
    match result with
    | Normal v => normal_reply ds limits x v
    | Thrown e => NativeCxxLogic.only_allocation e
    end.
Proof.
  intros * At Model Read Fit.
  destruct (normal_client i u sigma own h a term k K M c ds limits G r St x At Model Read Fit)
    as (es & tau & f & result & held & Run & Seen & Walk & Rest).
  exists es,tau,f,result,held.
  split;[exact Run|]. split;[exact Seen|]. split;[|exact Rest].
  intros Ow Ready Turn. exact (physical_client _ _ _ (Walk Ow Ready Turn)).
Qed.
