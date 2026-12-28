(* The prepared quotient is bound by reference to a temporary. Its lifetime
   selects a unique suffix of the same invocation, including unwinding. *)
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

Lemma prepared_clock : forall i pi sigma a p w s x y k K M n es tau u r,
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) ->
  source i pi (sigma,Running (Invoke 443 (prepared_args a p w s x y) k) K (State M (S n)))
    es (tau, ends k K u r) -> S n < next u.
Proof.
  intros * Ty Run. set (args := prepared_args a p w s x y).
  assert (ToCell : exists body, goes (replying (environment i) pi) run_entry run_open []
    (Running (run_entry 443 args) [] (State M (S n)))
    (Running body [Automatic (S n)] (State (singleton_heap M n w s x y) (S (S n))))).
  { destruct variable_method_site as [rest Site].
    pose proof (NativeUnrRunWithin.entered_function _ _ 0%N args Site) as Entry.
    cbn [NativeUnrMarks.variant] in Entry. rewrite Entry.
    eexists. lazymatch goal with |- goes _ _ _ _ (Running ?cmd _ _) _ =>
      let code := eval hnf in cmd in change cmd with code end.
    eapply goes_step with (e := Action Access) (rs := []);
      [intros; cbn [step NativeUnrMachine.perform memory]; rewrite Ty; reflexivity|].
    lazymatch goal with |- goes _ _ _ _ (Running ?cmd _ _) _ =>
      let code := eval hnf in cmd in change cmd with code end.
    eapply goes_begin. apply goes_here. }
  destruct ToCell as (body & Start).
  destruct (leads_course i pi _ _ _ Start sigma) as (head & rho & Prefix & _).
  destruct (invocation_prefix i pi sigma 443 args k K (State M (S n)) es tau u r _ _
    Run Prefix ltac:(intros [Lost|Lost]; discriminate)) as (rest & _ & Suffix).
  pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Suffix
    ltac:(destruct r; intros [Lost|Lost]; discriminate)))) as Later.
  destruct r; exact Later.
Qed.

Definition quotient_post ds limits G St w s x y :=
  NativeKernelLinearMembers.variable_good ds limits G St w s [quotient w s x y].

Definition quotient_completed i origin opening plan site own h k K a M n
    ds limits G budget St w s x y (close : closing) : closing :=
  fun policy prefix z =>
    exists suffix tau N f r cl,
      let full := prefix ++ suffix in
      let target := (tau, ends k K (State N f) r) in
      let turns := combine_turns site plan policy in
      through_call i z (table_reply i policy) suffix target /\
      through_call i site (table_reply i policy) full target /\
      through_call i origin (table_reply i turns) (opening ++ full) target /\
      client_at i (response_point (actual i) tau own (replaced a cl f h) k K r 0) target /\
      (exists cell, N = update a cell M) /\ S n < f /\
      member_outcome i a ds limits G budget (RInt (KU 32))
        (quotient_post ds limits G St w s x y) full N r /\
      close turns (opening ++ full) target.

Lemma prepared_resume : forall i origin opening plan sigma own h k K M n a p ds limits G budget St
    w s x y stamp close,
  let c := Invoke 443 (prepared_args a p w s x y) k in
  let site := (sigma,Running c K (State M (S n))) in
  owed i -> through_call i origin (table_reply i plan) opening site ->
  client_at i (at_host i sigma own h c K) site ->
  NativeKernelLinear.builder_at M a ds limits G budget St ->
  fetch M (NativeCxxValue.member p F_type) = Some (type_value w s) -> root p <> a ->
  Syntax.int_ty_ok w s = true -> NativeKernelTrees.term_fits (quotient w s x y) ->
  resumes i origin stamp close -> In (S stamp) (NativeUnrBufferStack.automatics K) ->
  resumes i site n (quotient_completed i origin opening plan site own h k K a M n
    ds limits G budget St w s x y close).
Proof.
  intros * Ow Before At Builder Ty Away OK Fit Finish Slot policy prefix z Live Scope.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Obj].
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Low) as Earlier.
  set (args := [RLoc (NativeCxxValue.member p F_type);RVal (singleton w s x y)]).
  set (ty := RInt (KU 32)).
  set (Q := quotient_post ds limits G St w s x y).
  assert (Method : forall E, NativeKernelLinear.member_call_at ds limits G (NativeUnrRun.choosing_as E)
    443 args M (S n) a budget ty Q).
  { intro E.
    exact (NativeKernelLinearLevels.variable_at ds limits G (NativeUnrRun.choosing_as E)
      NativeKernelCheckRefinement.type_of_ok NativeKernelCheckRefinement.normalizer budget
      M (S n) a St (RLoc (NativeCxxValue.member p F_type)) (RVal (singleton w s x y))
      w s [quotient w s x y] Low Earlier Builder Ty Away OK (or_introl eq_refl) I
      ltac:(discriminate) ltac:(vm_compute; reflexivity) (conj Fit I)). }
  destruct (project_member i origin opening plan sigma own h M (S n) a 443 args k K ds limits G budget
    ty Q St stamp close Before At Builder Finish Slot Method policy)
    as (full & tau & N & f & r & cl & Run & Whole & Back & Put & Later & Good & Done).
  pose proof (prepared_clock i (table_reply i policy) sigma a p w s x y k K M n full tau (State N f) r
    Ty (proj1 Run)) as Time.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & _ & _ & G0 & Led & _).
  assert (Gone : NativeUnrTableStable.retired (S n) (snd (tau,ends k K (State N f) r))).
  { assert (Old : NativeUnrTableStable.past (S n) (State N f)).
    { split; [exact Time|].
      destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (ghost & (_ & _ & Below & _) & _).
      destruct Put as [cell Eq]. cbn [memory]. rewrite Eq,NativeUnrBufferAgreement.keys_update.
      intro InUse. specialize (Below (S n) InUse). change (S n < S n) in Below. lia. }
    destruct r; exact Old. }
  assert (Alive : ~lost (tau,ends k K (State N f) r)) by (destruct r; intros [Bad|Bad]; discriminate).
  destruct (finish_prefix _ _ _ _ _ _ _ _ _ Ow Led Live Scope Run Gone Alive) as (suffix & -> & End).
  exists suffix,tau,N,f,r,cl.
  split; [exact End|]. split; [exact Run|]. split; [exact Whole|]. split; [exact Back|].
  split; [exact Put|]. split; [exact Time|]. exact (conj Good Done).
Qed.
