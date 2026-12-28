(* A reached selection or nested definition is still inside the live
   Builder::variable invocation. Its scope cell cannot be recovered
   after the method returns, even when it leaves by an exception. *)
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
Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).

(* Both the constructor temporary and the scope object have a lifetime.
   The outer clock passes both before the continuation can be entered. *)
Lemma constructor_clock : forall i pi M n a P u v,
  reports (replying (environment i) pi) (Invoke 24 [RLoc (fuel_place a)])
    (State M n) P u (Normal v) -> n < next u.
Proof.
  intros * Run. set (sigma := fun _ : nat => 0).
  set (entry := run_entry 24 [RLoc (fuel_place a)]).
  assert (First : exists cmd F N,
      goes (replying (environment i) pi) run_entry run_open []
        (Running entry [] (State M n)) (Running cmd F (State N (S n)))).
  { unfold entry.
    let f := eval vm_compute in (kernel_function 24) in
    let code := match f with Some ?fn => fn end in
    assert (Decl : kernel_function 24 = Some code) by (vm_compute; reflexivity);
    pose proof (NativeUnrRunWithin.entered_function _ _ 0%N [RLoc (fuel_place a)] Decl) as Step;
    cbn [NativeUnrMarks.variant] in Step; rewrite Step; clear Step Decl.
    do 3 eexists.
    refine (goes_step _ _ _ _ (Action Control) _ _ [] _ _); [intros; reflexivity|].
    lazymatch goal with |- goes _ _ _ _ (Running ?cmd _ _) _ =>
      let code := eval hnf in cmd in change cmd with code end.
    eapply goes_begin. apply goes_here. }
  destruct First as (cmd & F & N & Begin).
  destruct (leads_course i pi _ _ _ Begin sigma) as (es & rho & Start & _).
  destruct (leads_course i pi _ _ _ (Run Return []) sigma) as (fs & tau & Full & _).
  destruct (invocation_prefix i pi sigma 24 _ Return [] (State M n) fs tau u (Normal v)
    es _ Full Start ltac:(intros [Lost|Lost]; discriminate)) as (rest & _ & Suffix).
  exact (proj1 (proj2 (course_interval _ _ _ _ _ Suffix ltac:(intros [Lost|Lost]; discriminate)))).
Qed.

Lemma constructor_report : forall i pi M n a r,
  NativeCxxLogic.below n M -> fetch M (fuel_place a) = Some (enc_fuel r) ->
  (Z.of_nat r < 4294967296)%Z ->
  exists N f live, n < f /\
    reports (replying (environment i) pi) (Invoke 24 [RLoc (fuel_place a)])
      (State M n) (NativeUnrTableStack.charged (replying (environment i) pi)
        (Normal (RVal (NativeKernelLinearRanges.scope_object (fuel_place a) live))))
      (State N f) (Normal (RVal (NativeKernelLinearRanges.scope_object (fuel_place a) live))).
Proof.
  intros * Low Read Small.
  set (E := replying (environment i) pi).
  pose proof (NativeKernelLinearRanges.scope_enter_spec (NativeUnrRun.choosing_as E)
    (fuel_place a) M n r
    (fun _ res => exists live, res = RVal (NativeKernelLinearRanges.scope_object (fuel_place a) live))
    (fun _ _ => False) Low ltac:(repeat constructor) Read Small
    (fun _ _ _ => ex_intro _ false eq_refl) (fun _ _ _ _ _ _ => ex_intro _ true eq_refl)) as WP.
  destruct WP as ([[N f] v| | |] & (depth & Stop) & Post); try contradiction.
  destruct Post as [live ->].
  pose proof (evaluated_report E 24 [RLoc (fuel_place a)] depth (State M n) (State N f)
    (Normal (RVal (NativeKernelLinearRanges.scope_object (fuel_place a) live)))
    (Stop depth (le_n depth))) as Report.
  exists N,f,live. split; [exact (constructor_clock _ _ _ _ _ _ _ _ Report)|exact Report].
Qed.

Local Ltac first_command :=
  lazymatch goal with |- goes _ _ _ _ (Running ?cmd ?K ?s) ?z =>
    let next := eval hnf in cmd in change cmd with next end.

Lemma variable_clock : forall i pi sigma a ty q k K M n w s fs r es tau u outcome,
  NativeCxxLogic.below n M ->
  fetch M ty = Some (type_value w s) -> fetch M q = Some (factor_vector fs) ->
  fetch M (fuel_place a) = Some (enc_fuel r) -> (Z.of_nat r < 4294967296)%Z ->
  source i pi (sigma,Running (borrow_call a ty q k) K (State M n)) es (tau, ends k K u outcome) ->
  S n < next u.
Proof.
  intros * Low Ty Factors Fuel Small Full.
  destruct (constructor_report i pi M n a r Low Fuel Small) as (N & f & live & Time & Run).
  set (q0 := fuel_place a). set (E := replying (environment i) pi).
  set (args := [RLoc (at_cell a);RLoc ty;RLoc q]).
  set (start := Running (run_entry 443 args) [] (State M n)).
  assert (ToCall : exists h, goes E run_entry run_open [] start
    (Running (Invoke 24 [RLoc q0] h) [] (State M n)) /\
    exists body, h (RVal (NativeKernelLinearRanges.scope_object q0 live)) =
        Begin (NativeKernelLinearRanges.scope_object q0 live) body).
  { destruct variable_method_site as [rest Site].
    pose proof (NativeUnrRunWithin.entered_function _ _ 0%N args Site) as Entry.
    cbn [NativeUnrMarks.variant] in Entry. unfold start. rewrite Entry.
    eexists. split.
    - first_command. eapply goes_step with (e := Action Access) (rs := []);
        [intros; cbn [step NativeUnrMachine.perform memory]; rewrite Ty; reflexivity|].
      first_command. eapply goes_step with (e := Action Access) (rs := []);
        [intros; cbn [step NativeUnrMachine.perform memory]; rewrite Factors; reflexivity|].
      first_command. eapply goes_step with (e := Action Access) (rs := []);
        [intros; cbn [step NativeUnrMachine.perform memory]; rewrite Fuel; reflexivity|].
      first_command. apply goes_here.
    - eexists; reflexivity. }
  destruct ToCall as (h & Read & body & StartScope).
  destruct (leads_course i pi _ _ _ Read sigma) as (head & rho & First & _).
  destruct (leads_course i pi _ _ _ (Run h []) rho) as (steps & picks & Second & _).
  cbn [ends] in Second. unfold q0 in StartScope. rewrite StartScope in Second.
  set (v := NativeKernelLinearRanges.scope_object q0 live).
  assert (Declare : source i pi (picks,Running (Begin v body) [] (State N f)) [BeginCell v]
      (picks,Running (body (at_cell f)) [Automatic f] (born v (State N f)))).
  { econstructor; [reflexivity|constructor]. }
  pose proof (course_app _ _ _ _ _ _ _ _ _ _ _ First
    (course_app _ _ _ _ _ _ _ _ _ _ _ Second Declare)) as Prefix.
  destruct (invocation_prefix i pi sigma 443 args k K (State M n) es tau u outcome _ _
    Full Prefix ltac:(intros [Lost|Lost]; discriminate)) as (rest & _ & Suffix).
  pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Suffix
    ltac:(destruct outcome; intros [Lost|Lost]; discriminate)))) as Later.
  destruct outcome; change (S f <= next u) in Later; lia.
Qed.

Lemma common_prefix : forall i pi d es z,
  source i pi d es z -> forall fs y, source i pi d fs y ->
  (exists qs, fs = es ++ qs /\ source i pi z qs y) \/
  (exists qs, es = fs ++ qs /\ source i pi y qs z).
Proof.
  intros i pi d es z Run. induction Run as [d|d e v es z Step Run IH].
  - intros fs y Later. left. exists fs. now split.
  - intros fs y Later. inversion Later as [|? f t fs' ? One Rest]; subst.
    + right. exists (e :: es). split; [reflexivity|econstructor; eassumption].
    + rewrite Step in One. injection One as <- <-.
      destruct (IH _ _ Rest) as [(qs & -> & End)|(qs & -> & End)].
      * left. exists qs. now split.
      * right. exists qs. now split.
Qed.

Definition scope_on n x :=
  match x with
  | Running _ K _ | Unwound _ K _ => In (S n) (NativeUnrBufferStack.automatics K)
  | Stopped _ => False
  end.

Lemma not_past : forall i G z n, owed i -> NativeUnrBufferJoin.led i G z ->
  scope_on n (snd z) -> ~ NativeUnrTableStable.retired (S n) (snd z).
Proof.
  intros * Ow Run InStack.
  pose proof (NativeUnrBufferClosures.frames_along _ _ _ Ow Run) as [ghost Frame].
  destruct (snd z) as [cmd K s|err K s|o]; [| |contradiction].
  - destruct Frame as ((_ & (rest & Cell) & _) & _).
    intros [_ Gone]. apply Gone. rewrite Cell. apply in_or_app. now left.
  - destruct Frame as (_ & (rest & Cell) & _).
    intros [_ Gone]. apply Gone. rewrite Cell. apply in_or_app. now left.
Qed.

Lemma finish_prefix : forall i pi d es z fs y n G,
  owed i -> NativeUnrBufferJoin.led i G d ->
  through_call i d pi es z -> scope_on n (snd z) ->
  through_call i d pi fs y -> NativeUnrTableStable.retired (S n) (snd y) -> ~lost y ->
  exists qs, fs = es ++ qs /\ through_call i z pi qs y.
Proof.
  intros * Ow Led Early Scope Full Past Safe.
  destruct (common_prefix _ _ _ _ _ (proj1 Early) _ _ (proj1 Full))
    as [(qs & -> & Tail)|(qs & _ & Tail)].
  - exists qs. exact (conj eq_refl (keep_course _ _ _ _ _ Tail Safe)).
  - destruct (proj1 (proj2 Full) _ Led) as [next Visit].
    destruct (proj1 (proj2 Early) _ Led) as [prior Before].
    exact (False_rect _ (not_past _ _ _ _ Ow Before Scope
      (NativeUnrTableStable.retired_along _ _ _ _ _ Tail _ _ Ow Visit (or_intror Past)))).
Qed.

Definition closing := (nat -> nat) -> list event -> drawing -> Prop.
Definition resumes i site n (close : closing) :=
  forall policy prefix z,
    through_call i site (table_reply i policy) prefix z ->
    scope_on n (snd z) -> close policy prefix z.

(* As in Builder::value, the returned term extends the gathering
   invariant only on the accepted branch. On either failure the
   original level is restored before the caller resumes. *)
Definition variable_completed i origin opening plan site own h k K a M n
    ds L G budget St prior w s ms index fs coefficient ts terms : closing :=
  fun policy prefix z =>
    exists suffix tau u r cl,
      let full := prefix ++ suffix in
      let target := (tau, ends k K u r) in
      through_call i z (table_reply i policy) suffix target /\
      through_call i site (table_reply i policy) full target /\
      through_call i origin (table_reply i (combine_turns site plan policy)) (opening ++ full) target /\
      client_at i (response_point (actual i) tau own (replaced a cl (next u) h) k K r 0) target /\
      NativeUnrTablePathValue.variable_result i ds L G budget St prior w s ms index fs coefficient ts terms
        a M n full u r.

Theorem variable_resume : forall i origin opening plan sigma own h k K M n a ty p ds L G budget St prior w s
    poly index fs coefficient ts terms,
  let cmd := borrow_call a ty (factor_slot p) k in
  let site := (sigma,Running cmd K (State M n)) in
  owed i -> through_call i origin (table_reply i plan) opening site ->
  client_at i (at_host i sigma own h cmd K) site ->
  NativeKernelLinear.builder_at M a ds L G budget St ->
  accounted prior ->
  NativeKernelLinearValueModel.gathered (signature_of ds) (body_of ds) G (S (max_term_depth L))
    prior w s (fst poly) index St ts terms ->
  NativeKernelLinear.polynomial_fits w s poly ->
  nth_error (fst poly) index = Some (fs,coefficient) -> fs <> [] ->
  fetch M ty = Some (type_value w s) -> root ty <> a ->
  fetch M p = Some (NativeKernelLinear.enc_monomial (fs,coefficient)) -> root p <> a ->
  Syntax.int_ty_ok w s = true ->
  resumes i site n (variable_completed i origin opening plan site own h k K a M n ds L G
    budget St prior w s (fst poly) index fs coefficient ts terms).
Proof.
  intros * Ow Start At Builder Before Past Fit Position Nonempty Ty Away Mono Far OK policy prefix z Live Scope.
  destruct (NativeUnrTablePathValue.variable_response i policy sigma own h k K M n a ty p
    ds L G budget St prior w s poly index fs coefficient ts terms
    At Builder Before Past Fit Position Nonempty Ty Away Mono Far OK)
    as (full & tau & u & r & Run & (cl & Back) & Post).
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & _ & _ & G0 & Led & _).
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Builder) as (Value & _ & Bound).
  assert (Arg : fetch M (factor_slot p) = Some (factor_vector fs))
    by (eapply NativeCxxLogic.fetch_member; [exact Mono|reflexivity]).
  assert (Small : (Z.of_nat budget < 4294967296)%Z) by (change (budget <= 4096) in Bound; lia).
  pose proof (variable_clock i (table_reply i policy) sigma a ty (factor_slot p) k K M n
    w s fs budget full tau u r (running_below _ _ _ _ _ _ _ _ At) Ty Arg Value Small (proj1 Run)) as Time.
  assert (Gone : NativeUnrTableStable.retired (S n) (snd (tau,ends k K u r))).
  { assert (Old : NativeUnrTableStable.past (S n) u).
    { split; [exact Time|].
      destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (ghost & (_ & _ & Below & _) & _).
      destruct (proj1 Post) as [cell Put]. rewrite Put,NativeUnrBufferAgreement.keys_update.
      intro InUse. specialize (Below (S n) InUse). change (S n < n) in Below. lia. }
    destruct r; exact Old. }
  assert (Alive : ~lost (tau,ends k K u r)) by (destruct r; intros [Bad|Bad]; discriminate).
  destruct (finish_prefix _ _ _ _ _ _ _ _ _ Ow Led Live Scope Run Gone Alive) as (suffix & -> & End).
  exists suffix,tau,u,r,cl. split; [exact End|]. split; [exact Run|].
  split; [exact (join_same _ _ _ _ _ _ _ _ Start Run Alive)|]. exact (conj Back Post).
Qed.
