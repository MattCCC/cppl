(* Carry the quotient reply to the second recursive variable call.
   Include the release of the enclosing scope on all early exits. *)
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
From CppL Require Import NativeUnrTablePathConversion NativeUnrTableRangeSteps NativeUnrTablePathSingleton
  NativeUnrTablePathReturn NativeUnrTablePathRank.
From CppL Require Import NativeUnrTablePathQuotient NativeUnrTablePathQuotientExit
  NativeUnrTablePathRemainderText NativeUnrTablePathConvertReturn.
From CppL Require Import NativeUnrTablePathGuard NativeUnrTablePathWrapPush
  NativeUnrTablePathConvertText NativeUnrTablePathConverted.
Import BodySteps.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).

Definition kept_input a p n w s x y L :=
  a < n /\ (exists H, L = division_heap a H n w s x y) /\ root p <> a /\
  (exists op, fetch L p = Some (NativeKernelLinear.enc_prim op w s [x;y])) /\
  Syntax.int_ty_ok w s = true /\ NativeKernelLinearValues.key_fits (quotient_key w s x y).

Lemma repeated_input : forall a p n w s x y L N,
  kept_input a p n w s x y L -> (exists cl, N = update a cl L) ->
  kept_input a p n w s x y N.
Proof.
  intros * (Low & (H & ->) & Apart & (op & Prim) & Other) (cl & ->).
  split; [exact Low|]. split.
  - exists (update a cl H). unfold division_heap,quotient_in,frame_at.
    cbn [born memory next].
    rewrite !NativeUnrTableTree.update_cons_ne by (unfold quotient_cell,arg_cell;lia). reflexivity.
  - split; [exact Apart|]. split; [exists op|exact Other].
    unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Apart. exact Prim.
Qed.

(* Disposal is common to a rejected expected, an exception from variable,
   and either refusal while preparing the following temporary. *)
Lemma dispose_quotient : forall i entry plan head sigma own h ret F M d prior k K a r costs finish result
    H n w s x y,
  let site := (sigma,ends ret F (State M d) prior) in
  let node := response_point (actual i) sigma own h ret F prior 0 in
  let N := division_heap a H n w s x y in
  a < n -> NativeKernelLinear.level_at N a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  through_call i entry (table_reply i plan) head site ->
  client_at i node site ->
  passage (actual i) costs (snd site)
    (ends (finish_quotient n) (quotient_stack n k K) (State N finish) result) ->
  operand_exit i entry plan head sigma own h ret F M d prior k K a r costs finish result.
Proof.
  intros * Low Level Small Before At Text.
  destruct (finish_division (actual i) a H n w s x y r finish k K result Low Level Small)
    as (L & Restored & End).
  assert (ToCaller : passage (actual i) costs (snd site) (ends k K (State L finish) result)).
  { rewrite <- (app_nil_r costs). eapply passage_join; [exact Text|exact End]. }
  destruct (response_progress i entry head plan sigma own h ret F M d prior k K
    (State L finish) result costs Before At ToCaller) as (es & events & held & Cost & Paid & Walk & Full & Back).
  exists es,events,held,L. split; [exact Cost|]. split; [exact Paid|]. split; [exact Walk|]. split.
  { apply keep_course; [|destruct result; intros [Bad|Bad]; discriminate].
    exact (source_suffix _ _ _ _ _ (proj1 Before) _ _ (proj1 Full)). }
  exact (conj Full (conj Back Restored)).
Qed.

Definition quotient_tables (hit : bool) a cq gq D m slot gen vt held M :=
  if hit then
    exists t dt g A B op j,
      linked (Site (divisions_field a) cq A B op j) held gq t dt g /\
      registered a t M 0 /\ variable_link a M D (S m) slot gen vt
  else True.

Definition refused_rest i entry first plan sigma own k K a n r N d v (done : closing) c err :=
  let H := quotient_store N d v in let J := Automatic d :: quotient_stack n k K in
  exists history held,
    gate_end i entry first own done plan history sigma held Return J H c (Thrown err) /\
    operand_exit i entry plan history sigma own held Return J H c (Thrown err)
      k K a r [] c (Thrown err).

Definition rest_trace i entry first plan sigma own k K a p n r N d v tail w s x y
    ds limits G U hit cq gq D m slot gen vt (done : closing) :=
  let H := quotient_store N d v in let J := Automatic d :: quotient_stack n k K in
  let c := remainder_order d in let t := Factory.return_slot (S c) in
  let call := Invoke 443 (remainder_arguments a p w s x y) (remainder_callback a p n d tail) in
  match serve (actual i) c 0 (vector_copy x y) with
  | Some err => refused_rest i entry first plan sigma own k K a n r N d v done (S c) err
  | None =>
      match serve (actual i) t 0 (copy_needs (remainder_vector w s x y)) with
      | Some err => refused_rest i entry first plan sigma own k K a n r N d v done (S t) err
      | None =>
          exists history held,
            gate_end i entry first own done plan history sigma held (fun _ => call) J H (S t) (Normal (RVal VUnit)) /\
            NativeKernelLinear.builder_at H a ds limits G r U /\
            (exists op, fetch H p = Some (NativeKernelLinear.enc_prim op w s [x;y])) /\
            NativeUnrTablePathOutcome.member_result i entry history plan sigma own held H (S t) a 443
              [RLoc (NativeCxxValue.member p F_type);RVal (remainder_vector w s x y)]
              (remainder_callback a p n d tail) J ds limits G r (RInt (KU 32))
              (NativeKernelLinearMembers.variable_good ds limits G U w s [remainder_term w s x y]) done /\
            quotient_tables hit a cq gq D m slot gen vt held H
      end
  end.

Definition rest_step i entry own (done : closing) k K a p n w s x y
    ds limits G cq gq D m slot gen vt : landing_step :=
  fun hit r plan head sigma h ret N d prior =>
    let F := quotient_stack n k K in
    let first := (response_point (actual i) sigma own h ret F prior 0,head) in
    match prior with
    | Thrown e => operand_exit i entry plan head sigma own h ret F N d prior k K a r [] d (Thrown e)
    | Normal (RVal (VExp _ _ false err)) =>
        operand_exit i entry plan head sigma own h ret F N d prior k K a r
          (rejection_cost d err) (rejection_clock d err) (rejected_type (actual i) d err)
    | Normal (RVal (VExp _ _ true v)) =>
        exists U tail, NativeKernelLinear.builder_at N a ds limits G r U /\
          remainder_site tail /\ ret = checked_callback a p n tail /\
          rest_trace i entry first plan sigma own k K a p n r N d v tail w s x y
            ds limits G U hit cq gq D m slot gen vt done
    | _ => False
    end.

Lemma refuse_rest : forall i entry first plan sigma own k K a n r N d v done c err H w s x y history held,
  let M := quotient_store N d v in let J := Automatic d :: quotient_stack n k K in
  a < n -> N = division_heap a H n w s x y ->
  NativeKernelLinear.level_at N a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  gate_end i entry first own done plan history sigma held Return J M c (Thrown err) ->
  refused_rest i entry first plan sigma own k K a n r N d v done c err.
Proof.
  intros * Low -> Level Small End. exists history,held. split; [exact End|].
  destruct End as (_ & Full & At & _).
  eapply dispose_quotient; [exact Low|exact Level|exact Small|exact Full|exact At|].
  apply pass_drop. apply resting.
Qed.

Lemma ready_rest : forall i entry plan head sigma own h k K a p n d v tail w s x y
    ds limits G U hit cq gq D m slot gen vt done r,
  let F := quotient_stack n k K in let ret := checked_callback a p n tail in
  let c := ret (quotient_result true v) in
  let first := (at_host i sigma own h c F,head) in
  forall N,
    kept_input a p n w s x y N -> NativeKernelLinear.builder_at N a ds limits G r U ->
    quotient_tables hit a cq gq D m slot gen vt h N ->
    through_call i entry (table_reply i plan) head (sigma,Running c F (State N d)) ->
    client_at i (fst first) (sigma,Running c F (State N d)) ->
    resumes i entry n done ->
    rest_trace i entry first plan sigma own k K a p n r N d v tail w s x y
      ds limits G U hit cq gq D m slot gen vt done.
Proof.
  intros i entry plan head sigma own h k K a p n d v tail w s x y
    ds limits G U hit cq gq D m slot gen vt done r F ret c first N
    (Low & (L & Shape) & Apart & (op & Prim) & Valid & Fit) Model Maps Before At Finish.
  set (H := quotient_store N d v). set (J := Automatic d :: F).
  set (read := quotient_code a p n tail d).
  set (cost := remainder_order d). set (t := Factory.return_slot (S cost)).
  set (call := Invoke 443 (remainder_arguments a p w s x y) (remainder_callback a p n d tail)).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  assert (Fresh : a < d) by exact (NativeCxxLogic.fetch_root _ _ _ _ Obj Below).
  assert (Prior : root p < d) by exact (NativeCxxLogic.fetch_root _ _ _ _ Prim Below).
  assert (Get : fetch H p = Some (NativeKernelLinear.enc_prim op w s [x;y])).
  { unfold H,quotient_store. rewrite NativeCxxLogic.fetch_there; [exact Prim|lia]. }
  assert (Read : fetch H (at_cell a) = Some (VObj C_Builder fields)).
  { unfold H,quotient_store. rewrite NativeCxxLogic.fetch_there; [exact Obj|exact (Nat.lt_neq _ _ Fresh)]. }
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model) as (_ & Level & Bound).
  assert (Small : (Z.of_nat (S r) < 4294967296)%Z) by (unfold fuel_bound in Bound; lia).
  assert (Scope : In (S n) (NativeUnrBufferStack.automatics J))
    by exact (or_intror (or_intror (or_introl eq_refl))).
  destruct (client_progress i entry head plan sigma own h c F N d (fun _ => read) J
    (State H (S d)) (Normal (RVal VUnit)) [] Before At (quotient_begin _ _ _ _ _ _ _ _ _))
    as (es & seen & saved & Quiet & Free & Walk & Through & Begin).
  pose proof (extend_part _ _ _ _ _ _ (follow_here _ head) (physical_client _ _ _ Walk)
    (eq_trans Free (eq_sym Quiet))) as Start.
  assert (Term : NativeKernelTrees.term_fits (remainder_term w s x y)) by exact (proj2 Fit).
  destruct Fit as (_ & _ & _ & X & Y & _).
  destruct (remainder_factory i a p n tail d N F v w s x y fields op Get Read X Y Valid)
    as (resume & Text & Back).
  set (invoke := Invoke 235 (Factory.primitive_args Syntax.ORem w s [x;y]) resume).
  destruct (client_progress i entry (head ++ es) plan sigma own saved read J H (S d)
    (fun _ => invoke) J (State H (S cost)) (granted i cost (vector_copy x y)) _ Through Begin Text)
    as (fs & observed & paid & Price & Cost & Copy & Passed & Ready).
  pose proof (extend_part _ _ _ _ _ _ Start (physical_client _ _ _ Copy)
    (eq_trans Cost (eq_sym Price))) as Prefix.
  unfold rest_trace,granted in Prefix,Passed,Ready |- *.
  change (remainder_order d) with cost.
  destruct (serve (actual i) cost 0 (vector_copy x y)) as [err|].
  - refine (refuse_rest i entry first plan sigma own k K a n r N d v done (S cost) err
      L w s x y ((head ++ es) ++ fs) paid Low Shape Level Small _).
    exact (conj Prefix (conj Passed (conj Ready (Finish _ _ _ Passed Scope)))).
  - destruct (Factory.build_primitive H (S cost) J resume Syntax.ORem w s [x;y] i sigma own paid Ready)
      as (gs & moved & Silent & FactoryPath & Action & Made).
    pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ (proj1 Passed) (Action _)) as Course.
    pose proof (keep_course _ _ _ _ _ Course ltac:(intros [Lost|Lost]; discriminate)) as Whole.
    pose proof (extend_client _ _ _ _ _ Prefix FactoryPath) as FactoryDone.
    destruct (client_progress i entry (((head ++ es) ++ fs) ++ gs) plan sigma own moved
      (resume (RVal (enc_of_term (remainder_term w s x y)))) J H t (fun _ => call) J
      (State H (S t)) (granted i t (copy_needs (remainder_vector w s x y))) _ Whole Made Back)
      as (hs & events & last & Amount & Bill & Body & Run & End).
    pose proof (extend_part _ _ _ _ _ _ FactoryDone (physical_client _ _ _ Body)
      (eq_trans Bill (eq_sym Amount))) as Final.
    unfold granted in Run,End,Final.
    change (Factory.return_slot (S cost)) with t.
    destruct (serve (actual i) t 0 (copy_needs (remainder_vector w s x y))) as [err|].
    + refine (refuse_rest i entry first plan sigma own k K a n r N d v done (S t) err
        L w s x y ((((head ++ es) ++ fs) ++ gs) ++ hs) last Low Shape Level Small _).
      exact (conj Final (conj Run (conj End (Finish _ _ _ Run Scope)))).
    + exists ((((head ++ es) ++ fs) ++ gs) ++ hs),last. split.
      { exact (conj Final (conj Run (conj End (Finish _ _ _ Run Scope)))). }
      assert (Active : NativeKernelLinear.builder_at H a ds limits G r U)
        by exact (builder_above _ _ _ _ _ _ _ _ _ Model Fresh).
      split; [exact Active|]. split; [now exists op|]. split.
      { eapply NativeUnrTablePathOutcome.project_member;
          [exact Run|exact End|exact Active|exact Finish|exact Scope|].
        intro E.
        pose proof (running_below _ _ _ _ _ _ _ _ End) as Young.
        exact (NativeKernelLinearLevels.variable_at ds limits G (NativeUnrRun.choosing_as E)
          NativeKernelCheckRefinement.type_of_ok NativeKernelCheckRefinement.normalizer r
          H (S t) a U (RLoc (NativeCxxValue.member p F_type)) (RVal (remainder_vector w s x y))
          w s [remainder_term w s x y] Young (NativeCxxLogic.fetch_root _ _ _ _ Read Young)
          Active (proj1 (primitive_parts _ _ _ _ _ _ _ Get)) Apart Valid (or_introl eq_refl) I
          ltac:(discriminate) ltac:(vm_compute; reflexivity) (conj Term I)). }
      destruct hit; [|exact I].
      destruct Maps as (t0 & dt & g & A & B & method & j & Link & Count & Live).
      destruct (fresh_client i entry plan head sigma own h F N d c a 0 D (S m) slot gen vt
        cq gq t0 dt g A B method j es sigma saved read J d (index_box true v)
        At Link Count Live (le_n _) Through Begin) as (_ & _ & Here & Credit & Vars).
      destruct (registration_link i sigma own saved H (S d) read J a last H (S t)
        (fun _ => call) (Normal (RVal VUnit)) cq A B method j gq t0 dt g Begin End
        (or_introl eq_refl) Here) as (g' & LinkAt).
      exists t0,dt,g',A,B,method,j. exact (conj LinkAt (conj Credit Vars)).
Qed.

(* Both the observed hit and an exact WP return arrive at this very
   callback. On the observed hit, also pass on the two private maps. *)
Theorem resume_first : forall i entry first own done k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St,
  resumes i entry n done ->
  landed_with (kept_input a p n w s x y) i entry first own done k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St ->
  landed_through (rest_step i entry own done k K a p n w s x y ds limits G cq gq D m slot gen vt)
    (kept_input a p n w s x y) i entry first own done k K a p n fuel
    w s x y cq gq tree D m slot gen vt ds limits G St.
Proof.
  intros * Finish
    (r & M & plan & opening & sigma & h & f & ret & policy & es & tau & saved & N & d & z &
     Eq & Model & Callback & Kept & Put & Walk & Before & Local & Full & At & Closed & Route).
  exists r,M,plan,opening,sigma,h,f,ret,policy,es,tau,saved,N,d,z.
  split; [exact Eq|]. split; [exact Model|]. split; [exact Callback|]. split; [exact Kept|].
  split; [exact Put|]. split; [exact Walk|]. split; [exact Before|]. split; [exact Local|].
  split; [exact Full|]. split; [exact At|]. split; [exact Closed|].
  pose proof (repeated_input _ _ _ _ _ _ _ _ _ Kept Put) as Input.
  destruct (checked_site _ _ _ _ Callback) as (tail & Site & ->).
  set (initial := Linear.with_div St w s (quotient w s x y)).
  destruct Route as [Hit|Miss].
  - destruct Hit as (ix & j & node & t & pos & dt & g & A & B & method & tick & -> & Paid &
      Search & Row & Here & Read & Level & Builder & Added & Link & Count & Live & _).
    left. exists ix,j,node,t,pos,dt,g,A,B,method,tick.
    split; [reflexivity|]. split; [exact Paid|]. split; [exact Search|].
    split; [exact Row|]. split; [exact Here|]. split; [exact Read|]. split; [exact Level|].
    split; [exact Builder|]. split; [exact Added|]. split; [exact Link|].
    split; [exact Count|]. split; [exact Live|].
    exists initial,tail. split; [exact Builder|]. split; [exact Site|]. split; [reflexivity|].
    eapply ready_rest; [exact Input|exact Builder| |exact Full|exact At|exact Finish].
    exists t,dt,g,A,B,method,tick. exact (conj Link (conj Count Live)).
  - destruct Miss as (prefix & suffix & other & rho & held & call & J & L & c & result &
      Trace & Paid & Enter & Seen & End & Status & Changed & Later & Good & _).
    right. exists prefix,suffix,other,rho,held,call,J,L,c,result.
    split; [exact Trace|]. split; [exact Paid|]. split; [exact Enter|]. split; [exact Seen|].
    split; [exact End|]. split; [exact Status|]. split; [exact Changed|].
    split; [exact Later|]. split; [exact Good|].
    pose proof Input as (Low & (H & Shape) & _).
    pose proof (proj2 (proj2 (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ (proj2 Model)))) as Bound.
    assert (Small : (Z.of_nat (S r) < 4294967296)%Z) by (unfold fuel_bound in Bound; lia).
    destruct z as [v|err].
    + destruct Good as [(index & U & -> & Builder & _)|(err & -> & Core & Level)].
      * exists U,tail. split; [exact Builder|]. split; [exact Site|]. split; [reflexivity|].
        eapply ready_rest; [exact Input|exact Builder|exact I|exact Full|exact At|exact Finish].
      * subst N. unfold rest_step.
        eapply dispose_quotient; [exact Low|exact Level|exact Small|exact Full|exact At|].
        exact (quotient_rejected _ _ _ _ _ _ _ _ _ Core).
    + subst N. destruct Good as (_ & _ & Level). unfold rest_step.
      eapply dispose_quotient; [exact Low|exact Level|exact Small|exact Full|exact At|apply resting].
Qed.
