(* Relate type_of and its enclosing conversion on a single call. *)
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

Lemma source_suffix : forall i pi start head here,
  source i pi start head here ->
  forall rest final, source i pi start (head ++ rest) final -> source i pi here rest final.
Proof.
  intros * Run. induction Run as [x|x e y es z First Tail IH].
  - intros * More. exact More.
  - intros * More. inversion More as [|? f v fs ? At Later]; subst.
    rewrite First in At. injection At as ->. exact (IH _ _ Later).
Qed.

(* Only the later policy supplies turns at and after the nested call. *)
Lemma nested_turns : forall i origin pre base entry head site policy tail target,
  through_call i origin (table_reply i base) pre entry ->
  through_call i origin (table_reply i base) (pre ++ head) site ->
  through_call i site (table_reply i policy) tail target ->
  ~ lost site -> ~ lost target ->
  through_call i entry (table_reply i (combine_turns site base policy)) (head ++ tail) target.
Proof.
  intros * First Next End Safe Live.
  pose proof (source_suffix _ _ _ _ _ (proj1 First) _ _ (proj1 Next)) as Since.
  exact (join_same _ _ _ _ _ _ _ _ (keep_course _ _ _ _ _ Since Safe) End Live).
Qed.

Lemma index_clock : forall i pi sigma a ix p k K M n es tau u r,
  source i pi (sigma,Running (convert_entry a ix p k) K (State M n))
    es (tau, ends k K u r) -> n < next u.
Proof.
  intros * Run. set (args := [RLoc (at_cell a);RVal (V_index ix);RLoc p]).
  assert (ToCell : exists body v, goes (replying (environment i) pi) run_entry run_open []
    (Running (run_entry 448 args) [] (State M n))
    (Running body [Automatic n] (born v (State M n)))).
  { destruct conversion_site as [rest Site].
    unfold args. rewrite (conversion_binds _ _ _ _ _ Site).
    eexists. eexists. lazymatch goal with |- goes _ _ _ _ (Running ?cmd _ _) _ =>
      let code := eval hnf in cmd in change cmd with code end.
    eapply goes_begin. apply goes_here. }
  destruct ToCell as (body & v & Start).
  destruct (leads_course i pi _ _ _ Start sigma) as (head & rho & Prefix & _).
  destruct (invocation_prefix i pi sigma 448 args k K (State M n) es tau u r _ _
    Run Prefix ltac:(intros [Lost|Lost]; discriminate)) as (rest & _ & Suffix).
  pose proof (proj1 (proj2 (course_interval _ _ _ _ _ Suffix
    ltac:(destruct r; intros [Lost|Lost]; discriminate)))) as Later.
  destruct r; exact Later.
Qed.

Definition unit_tail i origin pre base sigma own h k K M n a id args
    ds limits G fuel post (close : closing) policy prefix z :=
  let entry := (sigma,Running (Invoke id (RLoc (at_cell a) :: args) k) K (State M n)) in
  exists suffix tau N f r cl,
    let target := (tau,ends k K (State N f) r) in
    let es := prefix ++ suffix in
    let turns := combine_turns entry base policy in
    through_call i z (table_reply i policy) suffix target /\
    through_call i entry (table_reply i policy) es target /\
    through_call i origin (table_reply i turns) (pre ++ es) target /\
    client_at i (response_point (actual i) tau own (replaced a cl f h) k K r 0) target /\
    (exists cell, N = update a cell M) /\ n <= f /\
    unit_outcome i a ds limits G fuel post es N r /\
    close turns (pre ++ es) target.

Lemma suspended_unit : forall i origin pre base sigma own h k K M n a id args
    ds limits G fuel post close policy prefix z mark,
  let c := Invoke id (RLoc (at_cell a) :: args) k in
  let entry := (sigma,Running c K (State M n)) in
  owed i -> client_at i (at_host i sigma own h c K) entry ->
  unit_response i origin pre base sigma own h M n a id args k K ds limits G fuel post close ->
  through_call i entry (table_reply i policy) prefix z ->
  n <= S mark -> scope_on mark (snd z) ->
  (forall es tau u r, source i (table_reply i policy) entry es (tau,ends k K u r) -> S mark < next u) ->
  unit_tail i origin pre base sigma own h k K M n a id args ds limits G fuel post close policy prefix z.
Proof.
  intros * Ow At Reply Prefix Low Slot Clock.
  destruct (Reply policy) as (es & tau & N & f & r & cl & Run & Full & Back & Put & Later & Good & Closed).
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & _ & _ & G0 & Led & _).
  assert (Gone : NativeUnrTableStable.retired (S mark) (snd (tau,ends k K (State N f) r))).
  { assert (Old : NativeUnrTableStable.past (S mark) (State N f)).
    { split; [exact (Clock _ _ _ _ (proj1 Run))|].
      destruct (NativeUnrBufferClosures.frames_along _ _ _ Ow Led) as (ghost & (_ & _ & Below & _) & _).
      destruct Put as [cell Eq]. cbn [memory]. rewrite Eq,NativeUnrBufferAgreement.keys_update.
      intro InUse. specialize (Below (S mark) InUse). change (S mark < n) in Below. lia. }
    destruct r; exact Old. }
  assert (Live : ~lost (tau,ends k K (State N f) r)) by (destruct r; intros [Bad|Bad]; discriminate).
  destruct (finish_prefix _ _ _ _ _ _ _ _ _ Ow Led Prefix Slot Run Gone Live) as (suffix & -> & End).
  exists suffix,tau,N,f,r,cl.
  exact (conj End (conj Run (conj Full (conj Back (conj Put (conj Later (conj Good Closed))))))).
Qed.

(* The destructor restores the level before either automatic dies. *)
Lemma conversion_raised : forall E a M n ix N r f k K e,
  a < n -> NativeKernelLinear.level_at M a r ->
  assign false M (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some N ->
  passage E [] (Unwound e (conversion_stack n k K)
    (State (memory (conversion_frame a M n ix (S r))) f)) (Unwound e K (State N f)).
Proof.
  intros * Low Level Put.
  set (B := (n,index_cell ix) :: M). set (C := (n,index_cell ix) :: N).
  assert (Read : NativeKernelLinear.level_at B a r).
  { unfold NativeKernelLinear.level_at, B.
    rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low). exact Level. }
  assert (Saved : assign false B (NativeKernelLinearRanges.fuel_place a) (raised_fuel r) = Some C).
  { eapply NativeCxxLogic.assign_there; [exact (Nat.lt_neq _ _ Low)|exact Put]. }
  unfold conversion_stack, short_stack.
  refine (crossing E _ (Action Destroy) _ _ [] _ _ _); [exact I|intros; reflexivity|].
  refine (passage_join E [] _ _ [] _ (release_fuel E a B (S n) C r f _ _ ltac:(lia) Read Saved) _).
  refine (crossing E _ (Action Destroy) _ _ [] _ _ _).
  - split; [reflexivity|intros; exact (conj I eq_refl)].
  - intros; reflexivity.
  - unfold frame_at,C. cbn [born memory next]. apply pass_drop. apply pass_drop.
    refine (crossing E _ (Action Unwind) _ _ [] _ _ _); [exact I|intros; reflexivity|apply resting].
Qed.

Definition conversion_unwind i origin history policy tau own h f e a M n ix r k K :=
  let stack := conversion_stack n k K in
  let node := response_point (actual i) tau own h Return stack (Thrown e) 0 in
  let Z := memory (conversion_frame a M n ix (S r)) in
  let entry := (tau,Unwound e stack (State Z f)) in
  exists es events saved N,
    let target := (tau,Unwound e K (State N f)) in
    requests es = [] /\ requests events = [] /\
    host_walk node events (response_point (actual i) tau own saved k K (Thrown e) 0) /\
    through_call i entry (table_reply i policy) es target /\
    through_call i origin (table_reply i policy) (history ++ es) target /\
    client_at i (response_point (actual i) tau own saved k K (Thrown e) 0) target /\
    NativeKernelLinear.level_at N a (S r).

Lemma type_exception : forall i origin history policy tau own h f e a M n ix r k K,
  let stack := conversion_stack n k K in
  let node := response_point (actual i) tau own h Return stack (Thrown e) 0 in
  let Z := memory (conversion_frame a M n ix (S r)) in
  let entry := (tau,Unwound e stack (State Z f)) in
  a < n -> NativeKernelLinear.level_at M a r -> (Z.of_nat (S r) < 4294967296)%Z ->
  through_call i origin (table_reply i policy) history entry ->
  client_at i node entry ->
  conversion_unwind i origin history policy tau own h f e a M n ix r k K.
Proof.
  intros * Low Level Small Run At.
  destruct (level_raise _ _ _ Level) as (N & Raise).
  destruct (response_progress i origin history policy tau own h Return stack Z f (Thrown e) k K
    (State N f) (Thrown e) [] Run At
    (conversion_raised _ _ _ _ _ _ _ _ _ _ _ Low Level Raise))
    as (es & events & saved & Cost & Paid & Walk & Full & Back).
  rewrite (fuel_restored _ Small) in Raise.
  exists es,events,saved,N. split; [exact Cost|]. split; [exact Paid|]. split; [exact Walk|].
  split.
  - apply keep_course; [|intros [Lost|Lost]; discriminate].
    exact (source_suffix _ _ _ _ _ (proj1 Run) _ _ (proj1 Full)).
  - exact (conj Full (conj Back (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Raise)))).
Qed.

Definition convert_done i origin pre base sigma own h k K M n a ix p w s x ds limits G fuel St close :=
  unit_tail i origin pre base sigma own h k K M n a convert_index_call
    [RVal (V_index ix);RLoc p] ds limits G fuel (conversion_post ds limits G St ix w s x) close.

Lemma index_present : forall n k K t (r : ending rv),
  let F := conversion_stack (S n) k K in
  forall call, scope_on n (ends call F t r).
Proof.
  intros *. destruct r; exact (or_intror (or_introl eq_refl)).
Qed.

Definition conversion_visit i origin pre base sigma own h k K M n a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close :=
  let first := at_host i sigma own h (convert_entry a ix p k) K in
  let entry := (sigma,Running (convert_entry a ix p k) K (State M n)) in
  let stack := conversion_stack n k K in
  let done := convert_done i origin pre base sigma own h k K M n a ix p w s x ds limits G fuel St close in
  exists N,
    let frame := conversion_frame a N n ix fuel in let L := memory frame in
    resumes i entry (Nat.pred n) done /\
    a < n /\ (Z.of_nat fuel < 4294967296)%Z /\
    NativeKernelTrees.term_fits x /\ root p <> a /\ took_level a M fuel N /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel) St /\
    fetch L p = Some (NativeKernelLinear.enc_prim Syntax.OConvert w s [x]) /\
    fetch L (at_cell n) = Some (V_index ix) /\
    match fuel with
    | 0 => exists fail es events held,
        let answer := diagnostic_result (actual i) (next frame) exhausted in
        let tick := diagnostic_clock (actual i) (next frame) exhausted in
        let endpoint := response_point (actual i) sigma own held fail stack answer 0 in
        let dst := (sigma,ends fail stack (State L tick) answer) in
        requests es = diagnostic_cost (next frame) exhausted /\ requests events = requests es /\
        host_walk first events endpoint /\ through_call i entry (table_reply i base) es dst /\
        client_at i endpoint dst /\ done base es dst
    | S r => exists call pc q addr pl operand head events saved,
        let args := convert_inputs pc q addr (List.length G) operand pl in
        let cmd := Invoke type_of_call args call in
        let site := (sigma,Running cmd stack (State L (S (next frame)))) in
        let point := at_host i sigma own saved cmd stack in
        requests head = [] /\ requests events = [] /\
        host_walk first events point /\ through_call i entry (table_reply i base) head site /\
        client_at i point site /\
        (exists rest, kernel_function 448 = Some (conversion_method type_of_call rest) /\
          source_callback a n p rest call) /\
        NativeKernelInterface.context_at L (RLoc pc) ds /\
        NativeKernelInterface.locals_at L (RVal (VSpan q addr (List.length G))) G /\
        fetch L operand = Some (enc_of_term x) /\ NativeKernelInterface.limits_at L (RLoc pl) limits /\
        forall policy, exists fs tau f answer held,
          let target := (tau,ends call stack (State L f) answer) in
          let final := response_point (actual i) tau own held call stack answer 0 in
          let picks := combine_turns site base policy in
          through_call i site (table_reply i policy) fs target /\
          through_call i entry (table_reply i picks) (head ++ fs) target /\
          through_call i origin (table_reply i picks) ((pre ++ head) ++ fs) target /\
          client_at i final target /\ S (next frame) <= f /\
          done picks (head ++ fs) target /\
          match answer with
          | Normal v => type_reply ds G x v /\
              carrying i origin picks ((pre ++ head) ++ fs) tau own held (call v) stack L f
                a pending D m slot gen vt cq gq t dt g A B method j
          | Thrown e => NativeCxxLogic.only_allocation e /\ caused (actual i) fs e /\
              conversion_unwind i origin ((pre ++ head) ++ fs) picks tau own held f e a N n ix r k K
          end
    end.

Lemma convert_visit : forall i origin pre base sigma own h k K M n a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close,
  let c := convert_entry a ix p k in let entry := (sigma,Running c K (State M (S n))) in
  owed i ->
  through_call i origin (table_reply i base) pre entry ->
  client_at i (at_host i sigma own h c K) entry ->
  NativeKernelLinear.builder_at M a ds limits G fuel St ->
  entered_conversion i origin pre base sigma own h k K M (S n) a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close ->
  unit_response i origin pre base sigma own h M (S n) a convert_index_call
    [RVal (V_index ix);RLoc p] k K ds limits G fuel (conversion_post ds limits G St ix w s x) close ->
  conversion_visit i origin pre base sigma own h k K M (S n) a ix p w s x fuel
    pending D m slot gen vt cq gq t dt g A B method j ds limits G St close.
Proof.
  intros * Ow First Seen Model (N & es & saved & cmd & rest & Decl & Fit & Apart & Put & Quiet & Walk &
    Current & Builder & Prim & Index & _ & Case) Reply.
  set (stack := conversion_stack (S n) k K).
  set (frame := conversion_frame a N (S n) ix fuel).
  set (L := memory frame).
  assert (Finish : resumes i entry n (convert_done i origin pre base sigma own h k K M (S n) a ix p w s x
      ds limits G fuel St close)).
  { intros policy head dst Steps Slot. refine (suspended_unit i origin pre base sigma own h k K M (S n) a
      convert_index_call [RVal (V_index ix);RLoc p] ds limits G fuel _ close policy head dst n
      Ow Seen Reply Steps (le_n _) Slot _).
    exact (index_clock i (table_reply i policy) sigma a ix p k K M (S n)). }
  destruct (NativeKernelLinearRanges.builder_fuel _ _ _ _ _ _ _ Model) as (Read & _ & Budget).
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Low.
  assert (Earlier : a < S n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Read Low).
  assert (Small : (Z.of_nat fuel < 4294967296)%Z) by (unfold fuel_bound in Budget; lia).
  exists N. split; [exact Finish|]. split; [exact Earlier|]. split; [exact Small|]. split; [exact Fit|]. split; [exact Apart|]. split; [exact Put|]. split; [exact Builder|]. split; [exact Prim|]. split; [exact Index|].
  destruct fuel as [|r].
  - destruct Case as (fail & -> & _).
    set (tick := diagnostic_clock (actual i) (next frame) exhausted).
    set (answer := diagnostic_result (actual i) (next frame) exhausted).
    destruct (client_progress i origin (pre ++ es) base sigma own saved (report_limit fail) stack L (next frame)
      fail stack (State L tick) answer _ (proj1 Current) (proj1 (proj2 Current))
      (report_passage _ _ _ _ _ _)) as (fs & events & held & Cost & Paid & Path & Full & At).
    exists fail,(es ++ fs),(es ++ events),held. split.
    { unfold requests in *. rewrite flat_map_app,Quiet. exact Cost. }
    split.
    { unfold requests in *. rewrite !flat_map_app,Cost,Paid. reflexivity. }
    split; [exact (walks_together _ _ _ Walk _ _ Path)|].
    rewrite <- app_assoc in Full.
    assert (Run : through_call i entry (table_reply i base) (es ++ fs)
      (sigma,ends fail stack (State L tick) answer)).
    { apply keep_course; [|destruct answer; intros [Bad|Bad]; discriminate].
      exact (source_suffix _ _ _ _ _ (proj1 First) _ _ (proj1 Full)). }
    exact (conj Run (conj At (Finish _ _ _ Run (index_present n k K (State L tick) answer fail)))).
  - destruct Case as (-> & call & pc & q & addr & pl & operand & ns & events & held &
      Free & Paid & Steps & AtCall & _ & Callback & Ctx & Loc & Operand & Limits & Response).
    set (args := convert_inputs pc q addr (List.length G) operand pl).
    set (invoke := Invoke type_of_call args call).
    set (site := (sigma,Running invoke stack (State L (S (next frame))))).
    destruct AtCall as (Prefix & At & Link & Count & Vars).
    rewrite <- app_assoc in Prefix.
    exists call,pc,q,addr,pl,operand,(es ++ ns),(es ++ events),held.
    split; [unfold requests in *; now rewrite flat_map_app,Quiet,Free|].
    split; [unfold requests in *; now rewrite flat_map_app,Quiet,Paid|].
    split; [exact (walks_together _ _ _ Walk _ _ Steps)|]. split.
    { apply keep_course; [|intros [Bad|Bad]; discriminate].
      exact (source_suffix _ _ _ _ _ (proj1 First) _ _ (proj1 Prefix)). }
    split; [exact At|]. split; [exists rest; exact (conj Decl Callback)|].
    split; [exact Ctx|]. split; [exact Loc|]. split; [exact Operand|]. split; [exact Limits|].
    intro policy. destruct (Response policy) as (fs & tau & f & answer & final & Local &
      Whole & End & Later & _ & Good).
    set (picks := combine_turns site base policy).
    assert (Safe : ~ lost (tau, ends call stack (State L f) answer))
      by (destruct answer; intros [Bad|Bad]; discriminate).
    pose proof (nested_turns _ _ _ _ _ _ _ _ _ _ First Prefix Local
      ltac:(intros [Bad|Bad]; discriminate) Safe) as Inside.
    rewrite <- (app_assoc pre es ns) in Whole.
    exists fs,tau,f,answer,final.
    split; [exact Local|]. split; [exact Inside|]. split; [exact Whole|]. split; [exact End|].
    split; [exact Later|]. split; [exact (Finish _ _ _ Inside (index_present n k K (State L f) answer call))|].
    destruct answer as [v|e].
    + split; [exact Good|]. split; [exact Whole|]. split; [exact End|].
      split; [|exact (conj Count Vars)].
      pose proof (projected_view i sigma (fun _ => invoke) stack own held L (S (next frame))
        (Normal (RVal VUnit)) At) as View.
      assert (Clean : NativeUnrBufferHost.tidy (actual i) own held)
        by (destruct At as ([_ ObjectView] & _); inversion ObjectView; assumption).
      pose proof (linked_view _ _ _ _ _ _ _ _ _ Link Clean View) as Map.
      exact (running_link _ _ _ _ _ _ _ _ _ _ _ _ _ _ Link End (map_clock _ _ _ _ _ f Map)).
    + split; [exact (proj1 Good)|]. split; [exact (proj2 Good)|].
      eapply type_exception; [exact Earlier| |exact Small|exact Whole|exact End].
      exact (proj2 (NativeKernelLinearMembers.level_assigned _ _ _ _ Put)).
Qed.

Theorem conversion_walk : forall i origin pre base sigma own h H d K a b c ix w s x fuel
    cq A B method j gq tree dt pending D m slot gen vt ds limits G St first past close,
  owed i ->
  conversion_returned i origin pre base sigma own h H d K a b c ix w s x fuel
    cq A B method j gq tree dt pending D m slot gen vt ds limits G St first past close ->
  exists cl k es events saved g,
    let p := prim_at (at_cell b) (generation cl) in
    let N := (d,Cell 0 (VPtr (Some p))) :: H in
    let n := S (conversion_clock d) in let L := Automatic d :: K in
    let call := convert_entry a ix p k in let node := at_host i sigma own saved call L in
    lookup b H = Some cl /\ requests es = [] /\ requests events = [] /\
    host_walk (at_host i sigma own h c K) events node /\ followed first (past ++ es) node /\
    through_call i origin (table_reply i base) (pre ++ es) (sigma,Running call L (State N n)) /\
    conversion_visit i origin (pre ++ es) base sigma own saved k L N n a ix p w s x fuel
      (S pending) D m slot gen vt cq gq tree dt g A B method j ds limits G St close.
Proof.
  intros * Ow (cl & k & es & events & saved & g & Look & Quiet & Free & Walk & Current & _ & _ &
    Full & Model & Scope & Response).
  exists cl,k,es,events,saved,g. split; [exact Look|]. split; [exact Quiet|].
  split; [exact Free|]. split; [exact Walk|]. split; [exact Full|]. split; [exact (proj1 Current)|].
  eapply convert_visit; [exact Ow|exact (proj1 Current)|exact (proj1 (proj2 Current))|
    exact Model|exact Scope|exact Response].
Qed.
