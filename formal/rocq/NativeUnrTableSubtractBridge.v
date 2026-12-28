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
  NativeUnrTableBirth NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation term_need := ([Row (i_key T_terms) (i_value T_terms)]).

Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).

Lemma reference_reply : forall i u sigma s rs g p j,
  map_at T_terms rs g s p ->
  carries i u sigma (Running (Part p (PRow j)
    (fun q => Return (RLoc (NativeCxxValue.member q s_second)))) [] s)
    [] (sigma,Stopped (Returned s (RLoc (referenced_term p g j)))).
Proof.
  intros * Map. destruct (map_current _ _ _ _ _ Map) as (cl & Look & Cur & Gen).
  eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|].
  - cbn [NativeUnrMachine.step NativeUnrMachine.perform].
    rewrite Look,Cur,Gen,(row_extended _ _ _ _ _ j Map). reflexivity.
  - eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
Qed.

Definition row_written U M N p g g' t' :=
  if Nat.eqb g' g then N = M
  else assign true M p (map_value U (rows t')) = Some N.

Definition term_write M N p g g' t' := row_written T_terms M N p g g' t'.

Lemma term_body : forall i u sigma M c p g t keys v q erase f t' keys' g' physical r reqs,
  map_at T_terms (rows t) g (State M c) p -> own_object p ->
  fetch M q = Some (V_index v) -> fits_index v -> indexed t keys ->
  term_change (actual i) c p g t keys v erase f t' keys' g' physical r reqs ->
  exists N,
    carries i u sigma (Running (entry (term_id erase) [RLoc p;RLoc q]) [] (State M c)) reqs
      (sigma,at_exit N f r) /\
    term_write M N p g g' t' /\
    map_at T_terms (rows t') g' (State N f) p.
Proof.
  intros * Map Own Key Fit Indexed Change.
  assert (New : Nat.eqb (S g) g = false) by (apply Nat.eqb_neq; lia).
  destruct Change as [j b Rank At |j b t' Rank Serve Rows Cells At|j e Rank Serve|
                       j Rank|j b t' Rank At Rows Cells].
  - exists M. split.
    + eapply scheduled_rank; [exact Map|exact Key|exact Fit|exact Indexed|exact Rank|].
      exact (reference_reply i u sigma _ _ _ _ _ Map).
    + unfold term_write,row_written. rewrite Nat.eqb_refl. now split.
  - destruct (map_written _ _ _ _ _ Map Own (rows t')) as (N & Put & Next).
    exists N. split.
    + eapply scheduled_rank; [exact Map|exact Key|exact Fit|exact Indexed|exact Rank|].
      cbn [term_cont fst snd]. rewrite <- Rows. apply scheduled_acquire. rewrite Serve.
      eapply (carries_step _ _ _ _ (ChangeCell true p (map_value T_terms (rows t'))));
        [reflexivity| |reflexivity|exact (reference_reply i u sigma _ _ _ _ _ (Next (S c)))].
      cbn [NativeUnrMachine.step NativeUnrMachine.perform memory]. cbn [memory] in Put. rewrite Put. reflexivity.
    + unfold term_write,row_written. rewrite New. exact (conj Put (Next (S c))).
  - exists M. split.
    + eapply scheduled_rank; [exact Map|exact Key|exact Fit|exact Indexed|exact Rank|].
      cbn [term_cont fst snd]. apply scheduled_acquire. rewrite Serve.
      eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
    + unfold term_write,row_written. rewrite Nat.eqb_refl. now split.
  - exists M. split.
    + eapply scheduled_rank; [exact Map|exact Key|exact Fit|exact Indexed|exact Rank|].
      eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
    + unfold term_write,row_written. rewrite Nat.eqb_refl. now split.
  - destruct (map_written _ _ _ _ _ Map Own (rows t')) as (N & Put & Next).
    exists N. split.
    + eapply scheduled_rank; [exact Map|exact Key|exact Fit|exact Indexed|exact Rank|].
      cbn [term_cont fst snd]. rewrite <- Rows.
      eapply (carries_step _ _ _ _ (ChangeCell true p (map_value T_terms (rows t'))));
        [reflexivity| |reflexivity|].
      * cbn [NativeUnrMachine.step NativeUnrMachine.perform memory]. cbn [memory] in Put. rewrite Put. reflexivity.
      * eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here].
    + unfold term_write,row_written. rewrite New. exact (conj Put (Next c)).
Qed.

Lemma term_delivery : forall E c p g t keys v erase f t' keys' g' physical r reqs,
  term_change E c p g t keys v erase f t' keys' g' physical r reqs ->
  c <= f /\ ends_alike t' (stamped g' p) physical r /\ NativeUnrTableStack.charged E r reqs.
Proof.
  intros * Change. destruct Change.
  all: split; [lia|]; split.
  - now apply HandedMapped.
  - intros e Bad. discriminate.
  - now apply HandedMapped.
  - intros e Bad. discriminate.
  - reflexivity.
  - intros err Eq _. injection Eq as <-. exists c,0,term_need. split; [now left|assumption].
  - exact (HandedErased _ _ false).
  - intros e Bad. discriminate.
  - exact (HandedErased _ _ true).
  - intros e Bad. discriminate.
Qed.

Definition row_saved U own h saved M N p g g' t' :=
  if Nat.eqb g' g then saved = h /\ N = M
  else NativeUnrBufferClient.assigned own true h p (map_value U (rows t')) = Some saved /\
       assign true M p (map_value U (rows t')) = Some N.

Definition term_saved own h saved M N p g g' t' := row_saved T_terms own h saved M N p g g' t'.

Local Abbreviation client_view := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).

Lemma write_rows_at : forall U E own h M c N f p g g' t',
  NativeUnrBufferHost.tidy E own h -> client_view own h = State M c ->
  NativeUnrBufferTags.tagged own M -> own (root p) = false ->
  row_written U M N p g g' t' -> c <= f ->
  exists saved, row_saved U own h saved M N p g g' t' /\
    NativeUnrBufferHost.tidy E own (at_clock saved f) /\
    client_view own (at_clock saved f) = State N f /\ NativeUnrBufferTags.tagged own N.
Proof.
  intros * T View Tags Free Update Time.
  assert (Write : exists saved, row_saved U own h saved M N p g g' t' /\
      NativeUnrBufferHost.tidy E own saved /\ client_view own saved = State N c /\
      NativeUnrBufferTags.tagged own N).
  { unfold row_saved, row_written in *. destruct (Nat.eqb g' g).
    - subst N. exists h. exact (conj (conj eq_refl eq_refl) (conj T (conj View Tags))).
    - destruct (plain_store _ _ _ _ _ _ _ _ _ T View Tags Free Update) as (saved & Written & Done).
      exists saved. exact (conj (conj Written Update) Done). }
  destruct Write as (saved & Change & Ready & Same & Marked).
  destruct (digits_preserve saved (f-c)) as (_ & End & Last).
  specialize (End E own Ready). specialize (Last own). rewrite digits_store in End, Last.
  assert (Clock : next (client saved) + (f-c) = f).
  { rewrite <- (NativeUnrBufferHost.view_next own saved), Same. cbn [next]. lia. }
  rewrite Clock in End, Last. rewrite Same in Last.
  exists saved. exact (conj Change (conj End (conj Last Marked))).
Qed.

Lemma write_term : forall E own h M c N f p g g' t',
  NativeUnrBufferHost.tidy E own h -> client_view own h = State M c ->
  NativeUnrBufferTags.tagged own M -> own (root p) = false ->
  term_write M N p g g' t' -> c <= f ->
  exists saved, term_saved own h saved M N p g g' t' /\
    NativeUnrBufferHost.tidy E own (at_clock saved f) /\
    client_view own (at_clock saved f) = State N f /\ NativeUnrBufferTags.tagged own N.
Proof. exact (write_rows_at T_terms). Qed.

(* Natural order leaves the source's stream of argument choices intact.
   A missing coefficient requests precisely one new row. *)
Theorem term_call : forall i u sigma own h k K M c B m op part cq gq t keys g p q ix erase,
  let stored := HStore (State [] c) (State M c) (State B m) op part in
  let cmd := Invoke (term_id erase) [RLoc p;RLoc q] k in
  let start := (sigma,Running cmd K (State M c)) in
  natural_table T_terms stored cq gq t keys ->
  map_at T_terms (rows t) g (State M c) p -> own_object p ->
  fetch M q = Some (V_index ix) -> fits_index ix -> (erase = true -> rows_inert (actual i) t) ->
  client_at i (at_host i sigma own h cmd K) start ->
  exists full physical es fs saved N f r t' keys' g',
    let called := term_start erase M c B m op part cq q in
    let target := (sigma,ends k K (State N f) r) in
    (forall ctx, walk cursor event (table_step (actual i) ctx)
      (InTable c sigma called) fs (InTable c sigma (lands TReturn [] full physical))) /\
    Forall defined fs /\ requests es = requests fs /\
    ends_alike t' (stamped g' p) physical r /\
    memory (autos full) = M /\ c <= next (autos full) /\
    operation full = op /\ asked full = part /\ next (client full) = f /\ c <= f /\
    NativeUnrTableStack.charged (actual i) r (requests fs) /\
    through_call i start (table_reply i u) es target /\
    client_at i (response_point (actual i) sigma own (at_clock saved f) k K r 0) target /\
    natural_table T_terms full cq gq t' keys' /\
    map_at T_terms (rows t') g' (State N f) p /\
    term_saved own h saved M N p g g' t' /\
    term_change (actual i) c p g t keys ix erase f t' keys' g' physical r (requests fs).
Proof.
  intros i u sigma own h k K M c B m op part cq gq t keys g p q ix erase stored cmd start
    Table Map Own Key Fit Inert At.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (T & View & Tags & G & Led & Accounts).
  destruct (term_physical (actual i) erase M c B m op part cq gq t keys ix p g q Table
    (running_below _ _ _ _ _ _ _ _ At) Key Fit Inert)
    as (fs & ns & full & physical & Run & Safe & Autos & Later & Op & Part &
        f & t' & keys' & g' & r & Clock & Tbl & Result).
  assert (Bill : requests fs = wanted ns) by exact (truns_questions _ _ _ _ _ _ Run).
  rewrite <- Bill in Result.
  destruct (term_body i u sigma M c p g t keys ix q erase f t' keys' g' physical r _
    Map Own Key Fit (proj1 (proj1 (proj2 (proj2 (proj2 Table))))) Result)
    as (N & (events & Steps & Price) & Put & Next).
  destruct (term_delivery _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Result) as (Time & Same & Paid).
  destruct (scheduled_invocation _ _ _ _ _ _ _ _ _ _ Steps k K) as [Through Restore].
  destruct (write_term _ _ _ _ _ _ _ _ _ _ _ T View Tags
    (separate_map _ _ _ _ _ _ _ Tags Map Own) Put Time)
    as (saved & Written & Ready & New & Marked).
  pose proof (returning _ _ _ _ _ _ _ _ _ Ready New Marked (Restore own G Led Accounts)) as Back.
  exists full,physical,(Action Control :: events),fs,saved,N,f,r,t',keys',g'.
  split; [intros ctx; exact (runs_table_text _ _ _ _ _ Run ctx c sigma)|].
  split; [exact Safe|]. split; [exact Price|]. split; [exact Same|].
  split; [exact Autos|]. split; [exact Later|]. split; [exact Op|]. split; [exact Part|].
  split; [exact Clock|]. split; [exact Time|]. split; [exact Paid|].
  split; [exact Through|]. split; [exact Back|].
  exact (conj Tbl (conj Next (conj Written Result))).
Qed.
