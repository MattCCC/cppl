(* Retain the actual guard path until the enclosing division returns. *)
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
From CppL Require Import NativeUnrTablePathConversion NativeUnrTablePathBound NativeUnrTableRangeSteps
  NativeUnrTablePathRank NativeUnrTablePathReturn.
From CppL Require Import NativeUnrTablePathPrepared NativeUnrTablePathGuard NativeUnrTablePathContinuation.
From CppL Require Import NativeUnrTablePathConvertScope NativeUnrTablePathOutcome.
From CppL Require Import NativeUnrTablePathConvertReturn NativeUnrTablePathQuotient NativeUnrTablePathQuotientExit.
From CppL Require Import NativeUnrTablePathConvertValue NativeUnrTablePathConvertInsert NativeUnrTablePathConvertDispatch.
From CppL Require Import NativeUnrTablePathRemainder.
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

Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation run_open := NativeUnrRun.kernel_open.

Local Definition fuel_place a := NativeCxxValue.member (at_cell a) F_fuel_.

(* Remove a common prefix after the factory and comparator have each
   chosen turns. Neither choice can affect the earlier interval. *)
Lemma earlier_turns : forall i origin pre base entry plan tail target,
  through_call i origin (table_reply i base) pre entry ->
  (forall j, j < count entry -> plan j = base j) ->
  through_call i origin (table_reply i plan) (pre ++ tail) target -> ~ lost target ->
  through_call i entry (table_reply i plan) tail target.
Proof.
  intros * First Agree Full Safe.
  assert (Before : source i (table_reply i plan) origin pre entry).
  { refine (proj1 (proj2 (proj2 First) (table_reply i plan) _)).
    intros j Range. unfold table_reply,reply_at. cbn [NativeCxxOrderBridge.turning turn].
    rewrite Agree by exact (proj2 Range). reflexivity. }
  apply keep_course; [|exact Safe].
  exact (source_suffix _ _ _ _ _ Before _ _ (proj1 Full)).
Qed.

Lemma local_use : forall i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending,
  let site := (sigma,Running (division_entry a p k) K (State M n)) in
  through_call i origin (table_reply i base) pre site ->
  division_use i origin pre base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending ->
  division_use i site [] base sigma own h M n K a p k r w s x y
    cq A B method j gq tree dt g pending.
Proof.
  intros * First (N & cmd & es & saved & Put & Quiet & Walk & Run & At & Link & Count & Case).
  exists N,cmd,es,saved. split; [exact Put|]. split; [exact Quiet|]. split; [exact Walk|]. split.
  { exact (earlier_turns _ _ _ _ _ _ _ _ First (fun _ _ => eq_refl) Run
      ltac:(intros [Lost|Lost]; discriminate)). }
  split; [exact At|]. split; [exact Link|]. split; [exact Count|].
  destruct r as [|r]; [exact Case|].
  destruct Case as (yes & no & rest & Decl & -> & After).
  exists yes,no,rest. split; [exact Decl|]. split; [reflexivity|].
  unfold division_after in *. cbv zeta in After |- *.
  change (next (frame_at a N n (has_level (S r)))) with (S (S n)) in After |- *.
  assert (Agree : forall t, t < count site -> factory_plan i (S (S n)) base t = base t).
  { intros t Below. change (t < n) in Below. unfold factory_plan.
    rewrite (proj2 (Nat.eqb_neq t (S (S n))) ltac:(lia)). reflexivity. }
  destruct (serve (actual i) (S (S (S n))) 0 (vector_copy x y)).
  2: destruct (serve (actual i) (key_clock (S (S n))) 0 (quotient_copy w s x y)).
  1,2: destruct After as (trail & held & Cost & Steps & Full & Good);
    exists trail,held; split; [exact Cost|]; split; [exact Steps|]; split; [|exact Good];
    rewrite <- app_assoc in Full;
    exact (earlier_turns _ _ _ _ _ _ _ _ First Agree Full ltac:(intros [Lost|Lost]; discriminate)).
  destruct After as (trail & held & ns & res & d & q & result & t & dt' & L & g' &
    f & answer & plan & tau & fs & events & last & Prefix & Cost & Member & Back & Full & Outside & Good).
  exists trail,held,ns,res,d,q,result,t,dt',L,g',f,answer,plan,tau,fs,events,last.
  split; [exact Prefix|]. split; [exact Cost|]. split; [exact Member|]. split; [exact Back|].
  split; [|exact (conj Outside Good)].
  rewrite <- app_assoc in Full. refine (earlier_turns _ _ _ _ _ _ _ _ First _ Full _).
  - intros z Below. rewrite Outside; [exact (Agree _ Below)|].
    change (z < n) in Below. left. unfold key_clock, quotient_cell, arg_cell. lia.
  - destruct answer; intros [Lost|Lost]; discriminate.
Qed.

Local Ltac first_command :=
  lazymatch goal with |- goes _ _ _ _ (Running ?cmd ?K ?s) ?z =>
    let next := eval hnf in cmd in change cmd with next end.

Lemma division_clock : forall i pi sigma a p k K M n op w s x y r es tau u outcome,
  NativeCxxLogic.below n M ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  source i pi (sigma,Running (division_entry a p k) K (State M n)) es (tau, ends k K u outcome) ->
  S n < next u.
Proof.
  intros * Low Prim Fuel Small Full. unfold fuel_place in Fuel.
  destruct (constructor_report i pi M n a r Low Fuel Small) as (N & f & live & Time & Run).
  set (q0 := fuel_place a). set (E := replying (environment i) pi).
  set (args := [RLoc (at_cell a);RLoc p]).
  set (start := Running (run_entry 449 args) [] (State M n)).
  assert (ToCall : exists h, goes E run_entry run_open [] start
    (Running (Invoke 24 [RLoc q0] h) [] (State M n)) /\
    exists body, h (RVal (NativeKernelLinearRanges.scope_object q0 live)) =
        Begin (NativeKernelLinearRanges.scope_object q0 live) body).
  { destruct division_method_site as (yes & no & rest & Site).
    pose proof (NativeUnrRunWithin.entered_function _ _ 0%N args Site) as Entry.
    cbn [NativeUnrMarks.variant] in Entry. unfold start. rewrite Entry.
    eexists. split.
    - first_command. eapply goes_step with (e := Action Access) (rs := []);
        [intros; cbn [step NativeUnrMachine.perform memory]; rewrite Prim; reflexivity|].
      first_command. eapply goes_step with (e := Action Access) (rs := []);
        [intros; cbn [step NativeUnrMachine.perform memory]; rewrite Fuel; reflexivity|].
      first_command. apply goes_here.
    - eexists; reflexivity. }
  destruct ToCall as (h & Read & body & StartScope).
  destruct (leads_course i pi _ _ _ Read sigma) as (head & rho & First & _).
  destruct (leads_course i pi _ _ _ (Run h []) rho) as (steps & picks & Second & _).
  cbn [ends] in Second. unfold q0,fuel_place in StartScope. rewrite StartScope in Second.
  set (v := NativeKernelLinearRanges.scope_object q0 live).
  assert (Declare : source i pi (picks,Running (Begin v body) [] (State N f)) [BeginCell v]
      (picks,Running (body (at_cell f)) [Automatic f] (born v (State N f)))).
  { econstructor; [reflexivity|constructor]. }
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ First
    (course_app _ _ _ _ _ _ _ _ _ _ _ Second Declare)) as Prefix.
  destruct (invocation_prefix i pi sigma 449 args k K (State M n) es tau u outcome _ _
    Full Prefix ltac:(intros [Lost|Lost]; discriminate)) as (rest & _ & Suffix).
  pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Suffix
    ltac:(destruct outcome; intros [Lost|Lost]; discriminate)))) as Later.
  destruct outcome; change (S f <= next u) in Later; lia.
Qed.

Definition division_done i origin pre base sigma own h k K M n a p w s x y ds limits G fuel St close :=
  unit_tail i origin pre base sigma own h k K M n a 449
    [RLoc p] ds limits G fuel (division_post ds limits G St w s x y) close.

Lemma division_resume : forall i origin pre base sigma own h k K M n a p fuel op w s x y
    ds limits G St close,
  let c := division_entry a p k in let node := at_host i sigma own h c K in
  let site := (sigma,Running c K (State M n)) in
  let done := division_done i origin pre base sigma own h k K M n a p w s x y ds limits G fuel St close in
  owed i -> client_at i node site ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) ->
  fetch M (fuel_place a) = Some (enc_fuel fuel) -> (Z.of_nat fuel < 4294967296)%Z ->
  unit_response i origin pre base sigma own h M n a 449 [RLoc p] k K
    ds limits G fuel (division_post ds limits G St w s x y) close ->
  resumes i site n done.
Proof.
  intros * Ow Seen Prim Fuel Small Reply policy prefix z Full Active.
  refine (suspended_unit i origin pre base sigma own h k K M n a 449 [RLoc p]
    ds limits G fuel _ close _ _ _ n Ow Seen Reply Full (Nat.le_succ_diag_r n) Active _).
  intros * Run. exact (division_clock i _ sigma a p k K M n op w s x y fuel _ _ _ _
    (running_below _ _ _ _ _ _ _ _ Seen) Prim Fuel Small Run).
Qed.

Lemma landing_kept : forall (kept : NativeCxxLogic.heap -> Prop) i site first own prior done k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St,
  resumes i site n done ->
  landed_with kept i site first own prior k K a p n fuel w s x y cq gq tree D m slot gen vt ds limits G St ->
  landed_with kept i site first own done k K a p n fuel w s x y cq gq tree D m slot gen vt ds limits G St.
Proof.
  intros * Finish
    (r & L & plan & opening & rho & entry & f & ret & policy & es & tau & saved & N & d & z &
     Eq & Model & Callback & Retained & Put & Walk & Before & Local & Full & At & _ & Route).
  exists r,L,plan,opening,rho,entry,f,ret,policy,es,tau,saved,N,d,z.
  split; [exact Eq|]. split; [exact Model|].
  split; [exact Callback|]. split; [exact Retained|]. split; [exact Put|].
  split; [exact Walk|]. split; [exact Before|].
  split; [exact Local|]. split; [exact Full|]. split; [exact At|]. split; [|exact Route].
  apply (Finish _ _ _ Full).
  destruct z; exact (or_intror (or_introl eq_refl)).
Qed.

Lemma landing_return : forall i site first own prior done k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St,
  resumes i site n done ->
  landed i site first own prior k K a p n fuel w s x y cq gq tree D m slot gen vt ds limits G St ->
  landed i site first own done k K a p n fuel w s x y cq gq tree D m slot gen vt ds limits G St.
Proof. exact (landing_kept (fun _ => True)). Qed.

Definition prefix_return i origin pre base site : closing :=
  fun policy es z => through_call i origin (table_reply i (combine_turns site base policy)) (pre ++ es) z.

Definition division_control i origin pre base sigma own h k K M n a p fuel w s x y
    cq gq tree D m slot gen vt ds limits G St close :=
  let c := division_entry a p k in let node := at_host i sigma own h c K in
  let site := (sigma,Running c K (State M n)) in
  let done := division_done i origin pre base sigma own h k K M n a p w s x y ds limits G fuel St close in
  let prior := prefix_return i origin pre base site in
  (fuel = 0 /\ at_limit i site (node,[]) own done) \/
  division_exit i site (node,[]) own prior k K a fuel \/
  landed_through (rest_step i site own done k K a p n w s x y ds limits G cq gq D m slot gen vt)
    (kept_input a p n w s x y) i site (node,[]) own done k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St.

Lemma division_start : forall i origin pre base sigma own h k K M n a p fuel op w s x y
    cq A B method j gq tree dt g D m slot gen vt ds limits G St close stamp,
  let c := division_entry a p k in let node := at_host i sigma own h c K in
  let site := (sigma,Running c K (State M n)) in
  owed i -> through_call i origin (table_reply i base) pre site ->
  client_at i node site -> variable_link a M D m slot gen vt ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) -> root p <> a ->
  NativeKernelLinear.builder_at M a ds limits G fuel St -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  In (S stamp) (NativeUnrBufferStack.automatics K) ->
  division_use i origin pre base sigma own h M n K a p k fuel w s x y
    cq A B method j gq tree dt g 0 ->
  unit_response i origin pre base sigma own h M n a 449 [RLoc p] k K
    ds limits G fuel (division_post ds limits G St w s x y) close ->
  let prior := prefix_return i origin pre base site in
  let done := division_done i origin pre base sigma own h k K M n a p w s x y ds limits G fuel St close in
  (fuel = 0 /\ at_limit i site (node,[]) own done) \/
  division_released i site (node,[]) own prior k K a fuel (refunded a fuel M) \/
  (exists u es rho saved Z clock err,
     gate_end i site (node,[]) own prior u es rho saved k K Z clock (Thrown err) /\
     NativeKernelLinear.level_at Z a fuel) \/
  (resumes i site n done /\
   first_recursive i site (node,[]) own prior k K a p n fuel w s x y cq gq tree 0 D m slot gen vt
     (fun u L => division_model ds limits G St a w s x y u L /\ kept_input a p n w s x y L)).
Proof.
  intros * Ow Before At Vars Prim Away Model OK Fit Slot Use Reply.
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model) as (Read & _ & Budget).
  assert (Small : (Z.of_nat fuel < 4294967296)%Z) by (unfold fuel_bound in Budget; lia).
  pose proof (division_resume i origin pre base sigma own h k K M n a p fuel op w s x y ds limits G St
    close Ow At Prim Read Small Reply) as Finish.
  pose proof (local_use i origin pre base sigma own h M n K a p k fuel w s x y cq A B method j gq tree
    dt g 0 Before Use) as Local.
  destruct fuel as [|r].
  { left. split; [reflexivity|].
    destruct Local as (N & cmd & es & held & _ & _ & Walk & Run & Seen & _ & _ & fail & ->).
    eapply limit_path; [exact (extend_client _ _ _ _ _ (follow_here node []) Walk)|exact Run|
      exact Seen|exact Finish|exact (or_introl eq_refl)]. }
  right. set (prior := prefix_return i origin pre base site).
  assert (Resume : resumes i site stamp prior).
  { intros policy es z Run Alive. unfold prior,prefix_return.
    refine (join_same _ _ _ _ _ _ _ _ Before Run _).
    destruct z as [rho [cmd F mem|err F mem|o]]; [| |contradiction].
    all: intros [Bad|Bad]; discriminate. }
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  pose proof (guard_matched i site prior [] base sigma own h M n K a p k (S r) w s x y
    cq A B method j gq tree dt g 0 D m slot gen vt fields stamp Vars
    (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) Obj (proj1 (primitive_parts _ _ _ _ _ _ _ Prim)) Away
    (NativeCxxLogic.fetch_root _ _ _ _ Prim Below) Read Small Local Resume Slot) as Walk.
  destruct Walk as [[Empty _]|[[End|(L & _ & Refused)]|(u & L & Eq & (Insert & Original & Frame) & New)]].
  - discriminate.
  - now left.
  - now right; left.
  - right; right. split; [exact Finish|].
    injection Eq as <-. exists r,L. split; [reflexivity|]. split; [|exact New].
    split; [exact (Insert _ _ _ _ Model Fit)|].
    split; [exact (NativeCxxLogic.fetch_root _ _ _ _ Obj Below)|]. split; [exact Frame|].
    split; [exact Away|]. split; [exists op; now rewrite Original|exact (conj OK Fit)].
Qed.

Lemma division_local : forall i origin pre base sigma own h k K M n a p fuel op w s x y
    cq A B method j gq tree dt g D m slot gen vt ds limits G St close stamp,
  let c := division_entry a p k in let node := at_host i sigma own h c K in
  let site := (sigma,Running c K (State M n)) in
  owed i -> through_call i origin (table_reply i base) pre site ->
  client_at i node site -> variable_link a M D m slot gen vt ->
  fetch M p = Some (NativeKernelLinear.enc_prim op w s [x;y]) -> root p <> a ->
  NativeKernelLinear.builder_at M a ds limits G fuel St -> Syntax.int_ty_ok w s = true ->
  NativeKernelLinearValues.key_fits (quotient_key w s x y) ->
  In (S stamp) (NativeUnrBufferStack.automatics K) ->
  division_use i origin pre base sigma own h M n K a p k fuel w s x y
    cq A B method j gq tree dt g 0 ->
  unit_response i origin pre base sigma own h M n a 449 [RLoc p] k K
    ds limits G fuel (division_post ds limits G St w s x y) close ->
  division_control i origin pre base sigma own h k K M n a p fuel w s x y
    cq gq tree D m slot gen vt ds limits G St close.
Proof.
  intros * Ow Before At Vars Prim Away Model OK Fit Slot Use Reply.
  destruct (division_start i origin pre base sigma own h k K M n a p fuel op w s x y
    cq A B method j gq tree dt g D m slot gen vt ds limits G St close stamp
    Ow Before At Vars Prim Away Model OK Fit Slot Use Reply)
    as [Bad|[Done|[(u & es & rho & saved & Z & clock & err & Ready & Live)|[Finish Fresh]]]].
  - now left.
  - right; left. exact (released_exit _ _ _ _ _ _ _ _ _ _ Done).
  - right; left. exists u,es,rho,saved,Z,clock,(Thrown err).
    split; [exact Ready|]. split; [exact Live|now right;exists err].
  - right; right. eapply resume_first; [exact Finish|].
    eapply landing_kept; [exact Finish|].
    eapply terminal_kept; [exact Ow|].
    eapply register_kept; [exact Ow|exact OK|exact Fit|exact Fresh].
Qed.

Definition divided i origin pre base sigma own h H d K a b c op w s x y fuel
    cq gq tree D m slot gen vt ds limits G St first past close :=
  exists cl k es saved,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (d,Cell 0 (VPtr (Some p))) :: H in
    let n := selector_clock d op in let L := Automatic d :: K in
    let call := division_entry a p k in let node := at_host i sigma own saved call L in
    lookup b H = Some cl /\ requests es = [] /\
    host_walk (at_host i sigma own h c K) es node /\ followed first (past ++ es) node /\
    through_call i origin (table_reply i base) (pre ++ es) (sigma,Running call L (State N n)) /\
    division_control i origin (pre ++ es) base sigma own saved k L N n a p fuel w s x y
      cq gq tree D m slot gen vt ds limits G St close.

Lemma selected_division : forall i origin pre base sigma own h H d K a b c
    op w s x y fuel cq A B method j gq tree dt D m slot gen vt ds limits G St first past close,
  owed i -> NativeCxxLogic.below (S d) H ->
  NativeKernelLinear.builder_at H a ds limits G fuel St -> variable_link a H D m slot gen vt ->
  division_returned i origin pre base sigma own h H (S d) K a b c
    op w s x y fuel cq A B method j gq tree dt 0 D m slot gen vt ds limits G St first past close ->
  divided i origin pre base sigma own h H (S d) K a b c op w s x y fuel
    cq gq tree D m slot gen vt ds limits G St first past close.
Proof.
  intros * Ow Below Builder (Table & Low & Vars) (cl & k & es & saved & g & Look & Quiet & Walk &
     Before & Site & _ & (_ & Term & _) & Use & Path & Model & OK & Fit & _ & Response).
  exists cl,k,es,saved. split; [exact Look|]. split; [exact Quiet|].
  split; [exact Walk|]. split; [exact Path|]. split; [exact Before|].
  rewrite NativeCxxLogic.fetch_there in Term by exact (Nat.lt_neq _ _ (Below _ _ Look)).
  destruct (pointed_builder H (S d) a b cl ds limits G fuel St op w s [x;y] Below Builder Term Look)
    as (_ & Apart & Prim).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) as Earlier.
  refine (division_local i origin (pre ++ es) base sigma own saved k _ _ _ a _ fuel op w s x y
    cq A B method j gq tree dt g D m slot gen vt ds limits G St close d
    Ow Before Site _ Prim Apart Model OK Fit (or_introl eq_refl) Use Response).
  split; [exact Table|]. split; [exact Low|].
  now rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Earlier).
Qed.

Definition completed_choice i origin pre base sigma own h H d K a b c factors ix w s parts fuel
    cq A B method j gq tree dt D m slot gen vt ds limits G St first past (close : closing) :=
  match branch w s parts with
  | Direct => exists g, carrying i origin base pre sigma own h c K H d
      a 1 D m slot gen vt cq gq tree dt g A B method j /\
      fetch H factors = Some (factor_vector parts) /\
      fetch H (fuel_place a) = Some (enc_fuel fuel) /\
      close base pre (sigma,Running c K (State H d))
  | Convert x =>
      exists cl k es events saved g,
        let p := prim_at (at_cell b) (generation cl) in
        let N := (d,Cell 0 (VPtr (Some p))) :: H in
        let n := S (conversion_clock d) in let L := Automatic d :: K in
        let call := convert_entry a ix p k in let node := at_host i sigma own saved call L in
        lookup b H = Some cl /\ requests es = [] /\ requests events = [] /\
        host_walk (at_host i sigma own h c K) events node /\ followed first (past ++ es) node /\
        through_call i origin (table_reply i base) (pre ++ es) (sigma,Running call L (State N n)) /\
        conversion_visit i origin (pre ++ es) base sigma own saved k L N n a ix p w s x fuel
          1 D m slot gen vt cq gq tree dt g A B method j ds limits G St close /\
        conversion_operand i origin (pre ++ es) base sigma own saved k L N n a ix p w s x fuel
          1 D m slot gen vt cq gq tree dt g A B method j ds limits G St close /\
        conversion_trace i origin (pre ++ es) base sigma own saved k L N n a ix p w s x fuel
          1 D m slot gen vt cq gq tree dt g A B method j ds limits G St close /\
        conversion_result w s i origin (pre ++ es) base sigma own saved k L N n a ix p w s x fuel
          1 D m slot gen vt cq gq tree dt g A B method j ds limits G St close
  | Divide op x y => NativeUnrBufferHost.whole own factors = false /\
      divided i origin pre base sigma own h H d K a b c op w s x y fuel
        cq gq tree D m slot gen vt ds limits G St first past close
  end.

Definition product_result i origin opening first a slot gen w s parts ix fuel
    cq A B method j gq tree dt ds limits G St close :=
  let U := NativeKernelLinearVariable.variable_registered St w s (Normalize.rfactors w s parts) in
  (exists own, stopped_quotient i origin (first,opening) own close) \/
  rejected_bound i origin (first,opening) close \/
  exists past plan sigma own held H d K b c factors D m vt,
    let trace := opening ++ past in
    let node := at_host i sigma own held c K in
    let site := (sigma,Running c K (State H (S d))) in
    followed first past node /\ through_call i origin (table_reply i plan) trace site /\
    client_at i node site /\ NativeKernelLinear.builder_at H a ds limits G fuel U /\
    ix < List.length (Linear.svars U) /\ variable_link a H D m slot gen vt /\
    completed_choice i origin trace plan sigma own held H (S d) K a b c factors ix w s parts fuel
      cq A B method j gq tree dt D m slot gen vt ds limits G U first past close.

Lemma bound_result : forall i origin opening base first past sigma own held M f ix a b h K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts fuel cq A B method j gq tree dt D m slot gen vt
    ds limits G St close,
  owed i ->
  bound_transition i origin (opening ++ past) base first past sigma own held M f ix a b h K index key frame t ty factors
    kind cur test ok bad result yes no rest cont ret w s parts fuel cq A B method j gq tree dt 0 D m slot gen vt
    ds limits G St close ->
  product_result i origin opening first a slot gen w s parts ix fuel
    cq A B method j gq tree dt ds limits G St close.
Proof.
  intros * Ow (k & es & entry & ns & tau & H & d & r & cl & _ & _ & _ & _ & _ & _ & Vars & _ &
    Through & At & _ & _ & _ & Walk & Closed & _ & Case).
  destruct r as [v|err].
  2: { left. exists own,base,(((opening ++ past) ++ es) ++ ns),tau,(replaced a cl d entry),K,H,d,err.
       split; [|exact (conj Through (conj At Closed))].
       exists ((past ++ es) ++ ns). split; [now rewrite !app_assoc|exact Walk]. }
  right. destruct Case as (fs & saved & _ & [(-> & _ & Path & Run & Seen & Model & Low & Select)|
    (err & -> & Core & _)]).
  - right. exists (((past ++ es) ++ ns) ++ fs),base,tau,own,saved,H,d,K,b.
    eexists. exists factors,D,m,vt. split; [exact Path|].
    rewrite !(app_assoc opening). split; [exact Run|]. split; [exact Seen|].
    split; [exact Model|]. split; [exact Low|]. split; [exact Vars|].
    unfold completed_choice, selected_call in *. destruct (branch _ _ _) as [|x|op x y].
    + exact Select.
    + destruct (conversion_walk i origin _ base tau own saved H (S d) K a b _ ix w s x fuel
        cq A B method j gq tree dt 0 D m slot gen vt ds limits G _ first _ close Ow Select)
        as (stamp & call & path & events & kept & tag & Look & Quiet & Free & Walk0 & Prefix & Through0 & Visit).
      exists stamp,call,path,events,kept,tag.
      split; [exact Look|]. split; [exact Quiet|]. split; [exact Free|].
      split; [exact Walk0|]. split; [exact Prefix|]. split; [exact Through0|].
      split; [exact Visit|].
      pose proof (conversion_values i origin _ base tau own kept call _ _ _ a ix _ w s x fuel
        1 D m slot gen vt cq gq tree dt tag A B method j ds limits G _ close Visit) as Query.
      split; [exact Query|].
      pose proof (conversion_writes i origin _ base tau own kept call _ _ _ a ix _ w s x fuel
        1 D m slot gen vt cq gq tree dt tag A B method j ds limits G _ close Low Visit Query) as Written.
      split; [exact Written|].
      exact (registered_conversion i origin _ base tau own kept call _ _ _ a ix _ w s x fuel
        1 D m slot gen vt cq gq tree dt tag A B method j ds limits G St (Normalize.rfactors w s parts)
        close Low Visit Written).
    + split; [exact (proj1 Select)|].
      eapply selected_division; [exact Ow|exact (running_below _ _ _ _ _ _ _ _ Seen)|
        exact Model|exact Vars|exact (proj2 Select)].
  - left. exists own,base,(((opening ++ past) ++ es) ++ ns),tau,(replaced a cl d entry),k,K,H,d,err.
    split; [exact Core|]. split; [|exact (conj Through (conj At Closed))].
    exists ((past ++ es) ++ ns). split; [now rewrite !app_assoc|exact Walk].
Qed.

(* This is the caller reached before the map write. It supplies neither
   an entry witness at the selector nor a second policy at the guard. *)
Theorem written_result : forall i origin pre start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St close,
  owed i ->
  written_product i origin pre start initial a D m action part slot gen vt addr idx w s parts ix
    fuel cq A B method j gq tree dt ds limits G St close ->
  product_result i origin pre initial a slot gen w s parts ix fuel
    cq A B method j gq tree dt ds limits G St close.
Proof.
  intros * Ow (sigma & own & entry & K & M & c & b & frame & t & ty & factors & kind & cur &
    test & ok & bad & result & yes & no & rest & cont & ret & trail & policy & es & tau & saved &
    N & f & r & final & vt' & physical & events & _ & _ & _ & _ & Run & Delivered & Steps & _ & Closed & Return).
  destruct r as [v|err].
  2: { left. exists own,policy,((pre ++ trail) ++ es),tau,(at_clock saved f),K,N,f,err.
       destruct (Delivered A) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & At & _).
       split; [|exact (conj Run (conj At Closed))].
       exists (trail ++ es). split; [now rewrite app_assoc|exact Steps]. }
  destruct Return as (_ & _ & h & ns & entered & more & held & paid & prior & answer &
    _ & _ & _ & _ & Suffix).
  destruct (single_result i N f ix) as [[P d] [value|err]] eqn:One.
  - destruct Suffix as (_ & _ & _ & _ & _ & _ & Bound & _).
    rewrite <- !app_assoc in Bound.
    refine (bound_result i origin pre policy initial (trail ++ es ++ ns ++ more)
      tau own held N f ix a b h (Automatic f :: K) (at_cell idx) (at_cell addr) frame t ty factors
      kind cur test ok bad result yes no rest cont ret w s parts fuel cq A B method j gq tree dt
      (memory (blocks final)) (next (blocks final)) slot gen vt' ds limits G St close Ow Bound).
  - destruct Suffix as ((_ & _ & At & _) & _ & Walk & Through & _ & Done & _).
    left. exists own,policy,((((pre ++ trail) ++ es) ++ ns) ++ more),tau,held,(Automatic f :: K),P,d,err.
    split; [|exact (conj Through (conj At Done))].
    exists (((trail ++ es) ++ ns) ++ more). split; [now rewrite !app_assoc|exact Walk].
Qed.
