From Stdlib Require Import List String Bool ZArith Arith Lia.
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
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathMove.
From CppL Require Import NativeUnrTableIterators NativeUnrTablePathWrite NativeUnrTableRangeSteps NativeUnrTableValuesClient NativeUnrTablePathEmplace.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

From CppL Require Import NativeUnrTableRecorded NativeUnrTableDelivery.
From CppL Require NativeUnrTableEndpoint.
Module B := NativeUnrBufferEndpoint.
Module Host := NativeUnrTableEndpoint.

Lemma variable_posted : forall E M a addr vt kv ix vg res d extra N f r
    own h saved vt' physical b,
  variable_result E M a addr vt kv ix vg res d extra N f r ->
  variable_outcome own h saved a addr kv vg vt vt' physical f b r ->
  d <= b /\ forall base, variable_turns E (posted base b (f - b)) M (at_cell addr) vt kv res d f.
Proof.
  intros * Change Written.
  set (width := digits (List.length (rows vt))).
  assert (End : forall p j made, r = Normal (put_answer p j made) ->
      f = b + (if made then width else 0)).
  { intros p j made. destruct physical as [v|e].
    - destruct Written as (k & [|] & Read & -> & _ & Done);destruct made;try discriminate;
        [exact (fun _ => Done)|now rewrite Nat.add_0_r].
    - destruct Written as (-> & _). discriminate. }
  assert (Raised : forall e, r = Thrown e -> f = b).
  { intros e. destruct physical as [v|x].
    - destruct Written as (k & [|] & Read & -> & _);discriminate.
    - destruct Written as (_ & _ & Done). exact (fun _ => Done). }
  destruct res as [[j [|]]|e];cbn [variable_result] in Change.
  - destruct Change as (_ & _ & Time & ->). specialize (End _ _ _ eq_refl). cbn in End.
    split;[lia|intros ? ? ? Bad;discriminate].
  - destruct Change as (_ & Change). destruct (serve E d 0 _) as [e|] eqn:Serve.
    + destruct Change as (_ & Time & ->). specialize (Raised _ eq_refl).
      split;[lia|intros ? ? ? _ Good;congruence].
    + destruct Change as (Time & -> & _). specialize (End _ _ _ eq_refl). change (f = b + width) in End.
      change (f = S d + width) in Time. assert (Eq : b = S d) by lia. subst b.
      split;[lia|]. intros base j' P _ _ _. rewrite Time, Nat.add_comm, Nat.add_sub,Nat.add_comm.
      exact (posted_quiet E base (S d) (List.length (rows vt)) P).
  - destruct Change as (_ & _ & Time & ->). specialize (Raised _ eq_refl).
    split;[lia|intros ? ? ? Bad;discriminate].
Qed.

Theorem variables_return : forall i sigma own h k K M c
    a A D m op part slot gen vt addr idx ix w s u budget fields init old,
  let key := at_cell addr in let index := at_cell idx in let kv := enc_typed w s u in
  let p := vars a in let current := Invoke 137 [RLoc p;RMove key;RLoc index] k in
  let start := (sigma,Running current K (State M c)) in
  let here := at_host i sigma own h current K in
  let site := Site p slot A (State D m) op part in
  ready i -> B.observes i here start ->
  reaches drawing reply event count (stepping i) old (begun i init) start ->
  variable_link a M D m slot gen vt ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) -> fetch M key = Some kv ->
  fetch M index = Some (V_index ix) -> fits_index ix ->
  variable_budget vt budget -> NativeKernelLinearValues.key_fits (w,s,u) ->
  exists saved N f r final vt' tau es fs,
    let target := (tau, ends k K (State N f) r) in
    let b := next (client final) in
    let plan := answers site here es in
    let emitted := es ++ List.repeat Tick (f - b) in
    let last := response_point (actual i) tau own (at_clock saved f) k K r 0 in
    let after := Site p slot A (blocks final) (operation final) (asked final) in
    through_call i start (table_reply i plan) fs target /\
    receipt (AtSite site here) es (f - b) /\
    (let back := response_point (actual i) tau own (at_clock saved b) k K r (f - b) in
      walk segment event segment_step (AtSite site here) es (AtClient after back) /\
      walk B.point event non_table_step back (List.repeat Tick (f - b)) last) /\
    requests fs = requests emitted /\ NativeUnrTableStack.charged (actual i) r (requests emitted) /\
    variable_link a N (memory (blocks final)) (next (blocks final)) slot gen vt' /\
    Host.returns_to i (Host.outside false site here) emitted after last target.
Proof.
  intros * Ready Observed Past Link Builder Key Index Fit Budget Good.
  assert (At : client_at i here start).
  { destruct Observed as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (variables_emplace i (turn (actual i)) sigma own h k K M c a D m slot gen vt addr idx ix w s u []
    op part TReturn [] budget fields At Link Builder Key Index Fit Budget Good)
    as (g & marks & earlier & notes & res & d & policy & qs & last & extra & N & f & r & es & tau &
      saved & final & vt' & physical & version & events & clock & Map & Split & Result & Script & Taken & CostNotes &
      Out & Le & Cost & Paid & Change & Written & Steps & Equal & InvokeCall & Back & Marked & Next & Run & Safe &
      Price & Nonempty & More).
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & View & Tags & _).
  pose proof (projected_view _ _ _ _ _ _ _ _ _ Back) as New.
  pose proof (variable_response (actual i) own h saved M c N f a addr fields w s u ix vt vt' g
    res d extra r physical version D m slot gen final View Tags New Builder Key (proj2 (proj2 Link))
    Change Written Equal Next More) as Outcome.
  destruct (variable_posted _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Change Outcome) as [Order Post].
  set (b := next (client final)) in *.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 (proj1 Link)))))) as Unique.
  pose proof (dispatch_variable (actual i) sigma p slot A (State D m) op part g addr idx k K own h M c vt Map View) as Send.
  assert (Setup : context_at site (waiting_variable p slot g vt A addr idx k K own h) =
    Some (Context addr vt M p key g)).
  { unfold context_at,waiting_variable,site.
    cbn [node_store NativeUnrTableProjection.slot memory saved_call NativeUnrBufferHost.p_store NativeUnrBufferHost.p_args
         NativeUnrBufferHost.p_held at_cell].
    rewrite (read_table_exact _ _ _ _ (proj1 Link)),View. reflexivity. }
  destruct (search_answers i addr vt _ _ _ _ _ _ _ _ Steps _ _ earlier notes qs last d policy sigma
    Unique Low Map Split Script Taken) as (first & picks & z & Initial & Cut & Replay).
  pose proof (answers_member site here _ _ _ _ _ _ _ _ _ _ _ Send Setup Initial) as Digest.
  set (plan := posted (answers site here (first ++ [exit_event physical])) b (f - b)).
  assert (Take : taken_script (actual i) plan M (List.length (cells vt)) p key g c qs last d).
  { unfold plan. rewrite Digest. exact (Replay b (f - b) Order). }
  assert (Apart : a <> addr).
  { intros ->. change (fetch M (at_cell addr) = Some kv) in Key. rewrite Builder in Key. discriminate. }
  destruct (scheduled_variables i plan vt a addr idx c M w s u ix g _ marks _ Steps earlier notes qs last
    res d extra N f r Unique Low Apart Key Index Fit Map Split CostNotes Result Script Take Change (Post _) sigma)
    as (ev & body & rho & cursor & Path & _ & Invoice & Call).
  destruct (scheduled_invocation _ _ _ _ _ _ _ _ _ _ Call k K) as [Through _].
  pose proof (fun pick => receive_variable (actual i) pick a slot A g vt addr idx k K own h M c kv saved f
    final physical gen vt' r View Key (proj1 Next) Outcome) as Return.
  pose proof (member_complete site here _ _ _ _ _ _ _ _ _ _ _ Send Setup Initial _ _ (proj1 (proj2 (Return picks)))) as Base.
  pose proof (member_complete site here _ _ _ _ _ _ _ _ _ _ _ Send Setup Run _ _ (proj1 (proj2 (Return tau)))) as Actual.
  pose proof (member_complete site here _ _ _ _ _ _ _ _ _ _ _ Send Setup Path _ _ (proj1 (proj2 (Return rho)))) as Picked.
  pose proof (proj1 (one_receipt _ _ _ Base eq_refl _ _ Actual eq_refl)) as Same.
  destruct (one_receipt _ _ _ Picked eq_refl _ _ Actual eq_refl) as (Eq & Who).
  apply app_inv_tail in Eq. subst ev.
  assert (Id : rho = tau) by (injection Who;intros;assumption).
  subst rho. unfold plan in Through. rewrite Digest in Through.
  apply recorded_call in Through;[|exact (Nat.le_trans _ _ _ Cut Order)].
  rewrite <- Digest, Same in Through.
  set (src := Action Control :: body).
  assert (Bill : requests src = requests es) by (change (requests body = requests es); now rewrite <- Invoice).
  assert (Rest : requests src = requests ((events ++ [exit_event physical]) ++ List.repeat Tick (f - b))).
  { rewrite <- app_assoc. exact (eq_sym (eq_trans (exit_requests events physical (f - b)) Invoice)). }
  exists saved,N,f,r,final,vt',tau,(events ++ [exit_event physical]),src.
  split;[exact Through|]. split.
  { rewrite <- Same. exact (receipt_member site here _ _ _ _ _ _ _ _ _ _ _ Send Setup Initial _ _ _ (proj1 (Return tau))). }
  split;[exact (conj Actual (proj2 (proj2 (Return tau))))|]. split;[exact Rest|].
  split;[rewrite <- Bill,Rest in Paid;exact Paid|]. split;[exact Next|].
  eapply inserted_return;[exact Ready|exact Observed|exact Past|reflexivity|exact Actual|
    exact (proj2 (proj2 (Return tau)))| |exact Through|exact Back|change (NativeUnrTableStack.charged (actual i) r (requests src));now rewrite Bill].
  exists (requests src),[]. cbn [flat_map]. rewrite app_nil_r. exact (conj eq_refl (eq_sym Rest)).
Qed.
