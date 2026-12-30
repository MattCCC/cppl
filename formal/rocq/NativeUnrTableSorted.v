From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeKernelObjects NativeKernelEncoding NativeUnrTableMachine
  NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree NativeUnrSpecialSource NativeUnrSpecialGoals
  NativeUnrSpecialCode NativeUnrSpecialAcceptanceStorage NativeUnrSpecialAcceptance
  NativeUnrSpecialReturn NativeUnrSpecialRecovery.
From CppL Require NativeUnrBufferLength.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrAnswering
  NativeUnrRealize NativeUnrSortedHost NativeUnrSortedAnswering NativeUnrBufferMachine
  NativeUnrBufferSource NativeUnrBufferHost NativeUnrKernelMembers NativeUnrTableProjection
  NativeUnrBufferJoin NativeUnrBufferContracts NativeUnrBufferPush
  NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAllocation NativeUnrTableRowAccess.
From CppL Require NativeUnrBufferSorted.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Local Abbreviation plain := NativeUnrTableRouting.host.

(* Inspect the suspended client, including while its table method is
   running. A posted comparison digit cannot itself request an inspection. *)
Definition valid (s : stage point) :=
  match s with
  | Calling _ _ _ _ => True
  | Within _ (_, (y,_)) => NativeUnrBufferSorted.valid (Within B.point (A.client_point y))
  end.
Definition fail (s : stage point) :=
  match s with
  | Calling _ _ _ _ => s
  | Within _ (r, (y,_)) =>
      let '(E,(tau,_)) := A.client_point y in
      let stop := ((E,(tau,PStopped Undefined)) : B.point) in
      Within point (r, launch (Site (at_cell 0) 0 (State nil 0) (space (fst r))
        (calls (fst r)) (claims (fst r))) stop)
  end.
Definition sorted_table := guarded plain valid fail.

Lemma observed_client : forall i r y d, observes i (r,(y,0)) d ->
  B.observes i (A.client_point y) d.
Proof.
  intros * [View _]. change (if P.duration y then P.returning i y d else A.observes i y d) in View.
  destruct (P.duration y); exact (proj1 View).
Qed.

Lemma live_table : m7 plain -> forall x, live plain x -> valid x.
Proof.
  intros Ref [i sigma pi|[r [y n]]] L; [exact I|].
  destruct (answering_prefix point stepP exitP initial observes clock policy below reflects fit
    Ref _ L) as (i & [rho x] & View & Checks).
  destruct n as [|n].
  - destruct (observed_client _ _ _ _ View) as (Here & _ & _ & [Time Seen] & _).
    cbn [valid]. destruct (A.client_point y) as [E [tau p]]. destruct p as [c K own h| | |];try exact I.
    cbn [fst snd] in Time, Seen, Here. subst rho E.
    inversion Seen as [cmd stack holds st T| | |]; subst.
    exact (Checks (reply_at (allocator (environment i)))).
  - destruct View as [View _]. cbn [snd P.observes] in View.
    destruct (snd (A.active y)) as [| |start p]; try contradiction.
    destruct View as [Eq (E & sigma & own & h & cmd & K & bits & -> & _)].
    cbn [valid]. rewrite Eq. exact I.
Qed.

Lemma sorted_from_host : m7 plain -> m7 sorted_table.
Proof. intro Ref. exact (guarded_m7 plain valid fail (live_table Ref) Ref). Qed.

Theorem sorted_table_refined : row_origins -> m7 sorted_table.
Proof. intro Rows. exact (sorted_from_host (table_refined_from_rows Rows)). Qed.

Theorem same_table_paths : row_origins -> forall f s, start plain source_octets f s -> forall es t,
  NativeUnrTarget.path sorted_table s es t <-> NativeUnrTarget.path plain s es t.
Proof.
  intros Rows f s St es t.
  exact (same_paths plain valid fail (live_table (table_refined_from_rows Rows)) s es t
    (live_start plain f s St)).
Qed.

Lemma live_invocation : row_origins -> forall r y n E tau j args k K own h,
  live sorted_table (Within point (r,(y,n))) ->
  A.client_point y = (E,(tau,PRunning (Invoke j args k) K own h)) ->
  exists i d, B.observes i (E,(tau,PRunning (Invoke j args k) K own h)) d.
Proof.
  intros Rows r y n E tau j args k K own h (f & s & es & St & Path) Caller.
  pose proof (proj1 (same_table_paths Rows f s St es _) Path) as Run.
  destruct (answering_prefix point stepP exitP initial observes clock policy below reflects fit
    (table_refined_from_rows Rows) (r,(y,n)) (ex_intro _ f (ex_intro _ s (ex_intro _ es (conj St Run)))))
    as (i & d & View & _).
  destruct n as [|n].
  - exists i,d. rewrite <- Caller. exact (observed_client _ _ _ _ View).
  - destruct View as [View _]. cbn [snd P.observes] in View.
    destruct (snd (A.active y)) as [| |start p]; try contradiction.
    destruct View as [Eq (E' & sigma & own' & h' & cmd & K' & bits & -> & _)].
    rewrite Eq in Caller. discriminate Caller.
Qed.

Theorem table_reserve : row_origins -> forall r y n E tau p count k K own h,
  live sorted_table (Within point (r,(y,n))) ->
  A.client_point y = (E,(tau,PRunning (Invoke 95 (RLoc p :: count :: nil) k) K own h)) ->
  join own 95 (RLoc p :: count :: nil) = JMember ->
  exists t g data xs cap, buffer_at E t (root p) g data xs cap h /\
    (Z.of_nat (count_at own h count) <= max_size E t)%Z.
Proof.
  intros Rows * Live Client Join.
  destruct (live_invocation Rows _ _ _ _ _ _ _ _ _ _ _ Live Client) as (i & draw & View).
  eapply NativeUnrBufferLength.reserve_bound_at; eassumption.
Qed.

Theorem table_append : row_origins -> forall r y n E tau j p arg d k K own h,
  live sorted_table (Within point (r,(y,n))) ->
  A.client_point y = (E,(tau,PRunning (Invoke j (RLoc p :: arg :: nil) k) K own h)) ->
  join own j (RLoc p :: arg :: nil) = JMember -> push j arg d ->
  exists t g data xs cap, buffer_at E t (root p) g data xs cap h /\
    (Z.of_nat (S (List.length xs)) <= max_size E t)%Z.
Proof.
  intros Rows * Live Client Join Push.
  destruct (live_invocation Rows _ _ _ _ _ _ _ _ _ _ _ Live Client) as (i & draw & View).
  eapply NativeUnrBufferLength.append_bound_at; eassumption.
Qed.

(* Use the physical store and counters at the actual return. Blocks
   belonging to unrelated objects survive both conversion and cleanup. *)
Theorem table_recovery : row_origins -> forall c im s es r q t result v,
  start sorted_table source_octets entry_point s ->
  observe_arguments sorted_table s = Some (Check c im) ->
  NativeUnrTarget.path sorted_table s es (Within point (r,q)) ->
  observe_exit sorted_table (Within point (r,q)) = Some (Returned t result) -> verdict_of result = Publishes v ->
  publication c result v /\
  forall a, let R := fst r in let h := HStore t a (space R) (calls R) (claims R) in
  exists P n z p,
    result = RVal (wrapped true (payload P (revision c) true)) /\
    C.claim (payload P (revision c) true) = Some (v, revision c) /\
    enlarged n h z /\
    let w := C.acceptance_object p (revision c) true in
    let init := HStore (client h) (autos h) (blocks z) (operation h) (asked h) in
    forall k K, reach (machine c) kernel_special (TRunning (into_expected w k) K init)
      (fun ns y => ns = nil /\ exists d,
        y = TRunning (k (wrapped true w)) K d /\ aged init d /\
        caller (machine c) h n P p (revision c) d).
Proof.
  intros Rows c im s es r q t result v St Args Path Exit Verdict.
  destruct (checked_recovery_at sorted_table (sorted_table_refined Rows)
    _ _ _ _ _ _ _ _ St Args Path Exit Verdict) as [Pub Convert].
  split;[exact Pub|]. intros a R h.
  apply (Convert a (space R) (calls R) (claims R)).
  pose proof (proj1 (same_table_paths Rows _ _ St _ _) Path) as Run.
  destruct St as (checker & i & sigma & pi & _ & _ & _ & _ & _ & _ & ->).
  remember (Calling point i sigma pi) as start eqn:A in Run.
  remember (Within point (r,q)) as stop eqn:B in Run.
  destruct Run as [s|s u t' e rest Step Run];subst s;[discriminate B|].
  destruct Step as [_ ->]. destruct (walking point stepP exitP initial observes clock policy below reflects fit
    _ _ _ Run) as (z & Eq & Walk).
  rewrite B in Eq. injection Eq as <-. exact (numbered_run i sigma rest r q Walk).
Qed.

From CppL Require Import NativeCxxSemantics NativeUnrTarget NativeUnrMachine NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrTableAlive
  NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableChecking NativeUnrTableRevisit NativeUnrTablePickedHost
  NativeUnrTableProjection NativeUnrTablePicks NativeUnrTableLoan NativeUnrTableRouting.
From CppL Require NativeUnrBufferCountOrigin NativeUnrBufferDefinitions.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (NativeUnrTarget.environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Lemma acquiring_load : forall i sigma pi r b site u tau q f K own h z l x ds k,
  let p := at_host i tau own h (Load q f) K in
  let d := (tau,Running (Load q f) K (src own h)) in
  let v := (A.Point (b,AtClient site p) p [] u,0) in
  let after := at_host i tau own h (Acquire ds k) K in
  let w := (A.outside b site after,0) in
  let t := (fst r,Some (l,x)) in
  ready i -> past_to i sigma pi d -> B.observes i p d ->
  fetch (memory (src own h)) q = Some z -> expression_load q z = Some (l,x) -> f z = Acquire ds k ->
  stepP (r,v) = Some (Action Access,(t,w)) /\
  copying t w = Some (actual i,src own h,l,x,ds) /\
  B.observes i after (tau,Running (Acquire ds k) K (src own h)).
Proof.
  intros * Ready Past View Read Expr Continue.
  assert (Move : B.stepP p = Some (Action Access,after)).
  { destruct (read_step (actual i) tau q f K own h z l x Read Expr) as [Move|Fault].
    - rewrite Continue in Move. exact Move.
    - destruct (client_pace i sigma pi p d _ _ Ready Past View eq_refl Fault)
        as (G & last & Led & Step & _).
      unfold d,on,stepping in Step. cbn [pace NativeUnrMachine.step NativeUnrMachine.perform rest_of snd fst] in Step.
      rewrite Read in Step. destruct z;try discriminate Expr;discriminate Step. }
  assert (Step : stepP (r,v) = Some (Action Access,(t,w))).
  { assert (Sel : select (fst r) v = Some v) by reflexivity.
    assert (Do : prepare r v = Some (fst r))
      by (unfold prepare,copying;destruct (snd r) as [[m y]|];reflexivity).
    assert (Save : saved_load v = Some (l,x)).
    { change (match fetch (memory (src own h)) q with
          Some val => expression_load q val | None => None end = Some (l,x)). now rewrite Read. }
    assert (Advance : P.stepP v = Some (Action Access,w)).
    { unfold v,P.stepP,A.stepP,loan_step. cbn [fst snd A.active].
      assert (Off : at_table p = false) by reflexivity. rewrite Off,Move. destruct b;reflexivity. }
    unfold stepP. rewrite Sel,Do,Advance,Save. destruct b;reflexivity. }
  split;[exact Step|]. split;[reflexivity|].
  assert (Observed : P.observes i v d) by (exact (conj View (conj eq_refl eq_refl))).
  destruct (taken _ _ _ _ _ _ _ _ _ Ready Past Observed Step ltac:(intros ? Call;discriminate))
    as (events & finish & _ & Final & _).
  assert (Base : B.observes i after finish) by (exact (proj1 Final)).
  rewrite (running_source _ _ _ _ _ _ _ Base) in Base. exact Base.
Qed.

(* The owner test is needed precisely at a table invocation or at a
   load followed by a real copy demand. All other instructions, including
   ordinary expression reads, are settled by their actual entry step. *)
Definition requests_rows i sigma n R cmd s : Prop :=
  match cmd with
  | Invoke id args _ =>
      table_member id = true /\ NativeUnrBufferDefinitions.checking i /\
      operands id args /\ search_receiver i s id args
  | Load q f =>
      exists z l x ds k es r v t w tau own h K,
        let next := at_host i tau own h (Acquire ds k) K in
        fetch (memory s) q = Some z /\ expression_load q z = Some (l,x) /\ f z = Acquire ds k /\
        (NativeUnrBufferDefinitions.checking i -> ~ NativeUnrBufferCountOrigin.argument_slot i q) /\
        List.length es = n /\ runs (initial i sigma) es (r,v) /\
        stepP (r,v) = Some (Action Access,(t,w)) /\ fst t = R /\
        copying t w = Some (actual i,s,l,x,ds) /\ A.client_point (fst w) = next /\
        B.observes i next (tau,Running (Acquire ds k) K s)
  | _ => False
  end.

Definition row_requests :=
  first_with (fun i sigma n R cmd s => requests_rows i sigma n R cmd s ->
    row_origin i sigma n R cmd s).

Lemma request_if_needed : forall i sigma, ready i ->
  forall pi es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (src own h)) in
  runs (initial i sigma) es (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  past_to i sigma pi d -> B.observes i p d ->
  local_attachment i (fst r) cmd (src own h) \/
  requests_rows i sigma (List.length es) (fst r) cmd (src own h).
Proof.
  intros * Ready. intros * Run Past View.
  destruct cmd;try solve [left;exact I].
  - destruct (reached_read _ _ _ _ _ _ _ _ Ready Past) as (z & Read & After).
    destruct (expression_load p0 z) as [[l x]|] eqn:Expr.
    2: { left. intros val _l _x ds cont Fetch Value. rewrite Read in Fetch.
         injection Fetch as <-. rewrite Expr in Value. discriminate. }
    destruct (k z) eqn:Call;try solve [
      left;intros val _l _x ds cont Fetch Value Ask;
      rewrite Read in Fetch;injection Fetch as <-;rewrite Call in Ask;discriminate].
    right.
    destruct (acquiring_load _ _ _ r b site u _ _ _ _ _ _ _ _ _ _ _ Ready Past View Read Expr Call)
      as (Step & Copy & Seen).
    eexists z,l,x,_,_,es,r,_,_,_,tau,own,h,K.
    split;[exact Read|]. split;[exact Expr|]. split;[exact Call|]. split.
    + intro Check. exact (no_input_copy _ _ _ _ _ _ _ _ _ _ Check View Read Expr).
    + split;[reflexivity|]. split;[exact Run|]. split;[exact Step|]. split;[reflexivity|].
      exact (conj Copy (conj eq_refl Seen)).
  - destruct (table_member i0) eqn:Mark.
    + pose proof (calls_on_checks i p d View Mark) as Check.
      right. exact (conj Mark (conj Check
        (receiver_input _ _ _ _ _ _ _ _ _ _ Ready Past View Mark Check))).
    + left. intros Hit. congruence.
Qed.

Theorem origins_at_requests : row_requests -> row_origins.
Proof.
  intros Resolve i sigma Ready pi es r b site u tau cmd K own h p d Run Past View Earlier Owned First.
  destruct (request_if_needed i sigma Ready pi es r b site u tau cmd K own h Run Past View)
    as [Done|Ask];[left;now left|].
  exact (Resolve i sigma Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Ask).
Qed.

Theorem requested_table_refined : row_requests -> m7 sorted_table.
Proof. intro Requests. exact (sorted_table_refined (origins_at_requests Requests)). Qed.

From Stdlib Require Import Lia.
From CppL Require Import NativeUnrTableBufferFrame NativeUnrTableBuilderFrame NativeUnrTableOrigin
  NativeUnrTableRevisit NativeUnrTableAgreement NativeKernelProgram NativeKernelInterface NativeKernelLinearState
  NativeUnrTableBuildAdmission NativeUnrTableBuildFacts NativeUnrTableBuildSystemCall NativeUnrTableBuildSystem.
From CppL Require NativeUnrTableLastCache NativeUnrTableSearch NativeUnrTableBuilder NativeKernelLinearSystem NativeKernelLinearSystemMain NativeKernelTrees.

Local Opaque NativeUnrTableBuilder.declaring_builder.
Lemma declaration_at_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix x post first tau own h K pc pl ps goal facts kind current k ret q f amount fc fl M n fs
    r b site u rho cmd J held mem,
  let c := NativeUnrTableBuilder.declaring_builder pc pl ps goal facts kind current k ret in
  let here := at_host i tau own h c K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  (exists s, snd (A.active (fst (snd x))) = AtClient s first) ->
  walk B.point event non_table_step first fs here -> B.client_at i here (tau,Running c K (State M n)) ->
  fetch M pc = Some (VObj C_Context fc) -> fetch M ps = Some (VSpan q f amount) ->
  fetch M pl = Some (VObj C_CoreLimits fl) ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) (S (S (S (S n)))) /\
  NativeUnrTableRouting.clock x <= n /\ exists pi, past_to i init pi (tau,Running c K (State M n)).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail Active Walk Here Context Span Limits End Table.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail Active Call)
    as (y & rest & Parts & Skip & Suffix & s & On).
  pose proof (routed_join _ _ _ _ _ Start Skip) as Prefix.
  assert (Equals : es = (prefix ++ fs) ++ rest) by (rewrite Split,Parts,app_assoc;reflexivity).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Equals,!length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  destruct y as [store [[[flag segment] client notes policy] ticks]].
  cbn [snd fst A.active] in On. subst segment.
  destruct ticks as [|m].
  2: { destruct View as [_ (E & sigma & own0 & h0 & command & frames & bits & Pending & _)].
       destruct (NativeUnrTableBuilder.builder_invoke pc pl ps goal facts kind current k ret q f amount)
         as (read & Load & _).
       unfold here,c in Pending.
       rewrite Load in Pending. discriminate Pending. }
  pose proof (P.on_time _ _ _ View) as Clock.
  destruct View as [Base [Eq Empty]]. cbn [snd fst A.client_point A.active A.sent] in Eq,Empty.
  subst client notes.
  assert (Memory : State M n = src own h).
  { assert (StateAt : forall op, B.client_at i (at_host i tau own h op K)
        (tau,Running op K (State M n)) -> State M n = src own h).
    { intros op ([_ Seen] & _). cbn [snd] in Seen. inversion Seen. reflexivity. }
    exact (StateAt c Here). }
  split.
  2: { rewrite (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ Base), <- Memory in Clock.
       split;[|exists pi;rewrite Memory, <- (NativeUnrTableReceivers.running_source _ _ _ _ _ _ _ Base);exact Past].
       refine (Nat.le_trans (NativeUnrTableRouting.clock x) _ n
         (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Skip _ Start _) _).
       - rewrite Equals,!length_app. lia.
       - exact (Nat.eq_le_incl _ _ (eq_sym Clock)). }
  exists (prefix ++ fs),store,flag,s,policy,tau,own,h,k,ret,K,pc,pl,ps,goal,facts,kind,current,
    q,f,amount,fc,fl,rest,r,b,site,u,rho,cmd,J,held,mem.
  split;[exact Equals|]. split;[exact Prefix|]. split;[exact Suffix|].
  cbn zeta. rewrite <- Memory. exact (conj Context (conj Span (conj Limits (conj eq_refl (conj End (conj Table eq_refl)))))).
Qed.

Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).

From CppL Require NativeUnrTableBuildProposition NativeUnrTableBuildLinks NativeUnrTableBirth
  NativeUnrTableArguments NativeCxxLogic NativeKernelLinear Linear.
From CppL Require Import NativeUnrTableBuildBoundary NativeUnrTableBuildSystemExit.
From CppL Require NativeUnrTableStored.

(* The first fact, or the goal when there are no facts, is reached
   on this same routed execution before the observed table operation. *)
Definition first_builder_call_for i init es z a Q :=
  exists prefix mid post tau own h K k pc pl ps goal facts ret q f count M ds limits G Fs P places refute p,
    let N := memory (born (NativeUnrTableBuilder.empty_builder pc pl q f count) (State M a)) in
    let cmd := NativeUnrTableBuildProposition.proposition_call refute a p k in
    let frames := Automatic a :: K in let here := at_host i tau own h cmd frames in
    es = prefix ++ post /\ runs (initial i init) prefix mid /\ runs mid post z /\
    (exists front y start arm site route replies,
       prefix = front ++ route /\ runs (initial i init) front y /\
       snd y = (A.Point (arm,AtClient site start) start [] replies,0) /\
       NativeUnrTableRouting.clock y <= a /\ runs y route mid /\
       walk B.point event non_table_step start route here) /\
    (exists st, snd (A.active (fst (snd mid))) = AtClient st here) /\
    B.client_at i here (tau,Running cmd frames (State N (S a))) /\
    NativeKernelLinear.builder_at N a ds limits G fuel_bound Linear.empty /\
    NativeUnrTableBuildLinks.builder_links a N 1 0 0 0 2 0 3 0 /\
    fetch N p = Some (enc_of_prop Q) /\ root p < a /\
    NativeKernelTrees.prop_fits Q /\ NativeKernelLinearSystem.admitted Q /\
    builder_request a goal places k = cmd /\
    builder_answer a (in_builder pc pl ps goal facts a) places (fun u => Leave (ret u)) k /\
    fetch M goal = Some (enc_of_prop P) /\ root goal < a /\
    NativeKernelTrees.prop_fits P /\ NativeKernelLinearSystem.admitted P /\
    fits_size (List.length Fs) /\ every NativeKernelTrees.prop_fits Fs /\ every NativeKernelLinearSystem.admitted Fs /\
    List.length places = List.length Fs /\
    (forall j l R, nth_error places j = Some l -> nth_error Fs j = Some R ->
       root l < a /\ fetch M l = Some (enc_of_prop R)) /\
    first_operation i here own a /\
    ((places = [] /\ refute = true /\ Q = P) \/
     (exists tail, places = p :: tail /\ refute = false /\ nth_error Fs 0 = Some Q)).

Definition first_builder_call i init es z a := exists Q, first_builder_call_for i init es z a Q.

Definition builder_at_request i init (es : list event) (z : point) held mem cmd :=
  exists a, let s := src held mem in let R := fst (fst z) in
    declaration_path i init es z s a /\
    first_builder_call i init es z a /\
    (In a (map fst (memory s)) ->
      exists base, addresses R (field a F_divisions_) = Some base /\
        addresses R (field a F_variables_) = Some (S base) /\
        addresses R (field a F_values_) = Some (S (S base)) /\
        addresses R (field a F_ranges_) = Some (S (S (S base)))) /\
    (forall f, let p := field a f in
      (~ field_write i init (List.length es) z a f \/
       ~ targeted i init (List.length es) z a f \/ untouched_since i init (List.length es) z a f) ->
      ((other_table f \/ f = F_values_) /\ observed_receiver s cmd = Some p \/
       other_table f /\ exists T rs, fetch (memory s) p = Some (map_value T rs) /\
         (uses_index s cmd p T rs \/ uses_typed s cmd p T rs)) ->
      row_origin i init (List.length es) R cmd s) /\
    (untouched_since i init (List.length es) z a F_values_ ->
      cache_access i init (List.length es) R s a).

(* A Builder that returns before a member operation resumes the actual
   caller. In the remaining branch the first operation is on this path. *)
Theorem system_at_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k K pc pl goal ds limits G Fs P
    q f sp before rest v t r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  (exists fs mid suffix tau out d answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M d) answer) /\
     n < d /\ system_result ds limits G Fs P answer) \/
  builder_at_request i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail End Table Context Limits Locals Origin
    Window Goal Valid Bound Facts.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Split,length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  assert (Base : B.observes i first d) by exact (proj1 View).
  pose proof (NativeUnrTableReceivers.running_source i sigma own h c K d Base) as Eq. subst d.
  assert (Client : B.client_at i first (sigma,Running c K (src own h))).
  { destruct Base as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (checked_system_path i init pi sigma own h k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t Ready Ow Fit Past Client Context Limits Locals Origin Window Goal Valid Bound Facts)
    as (policy & full & tau & out & d & answer & Later & Good & _ & _ & _ & Seen & Branch).
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct Branch as [(fs & Run)|(fs & tau0 & held0 & state0 & frames & context & limit & ps & goal0 &
    facts & ret & addr & offset & count & fc & fl & N & clock & Walk & At & ReadC & ReadS & ReadL)].
  - left.
    destruct (to_next_call _ _ _ Run _ _ _ _ Tail (ex_intro _ entry eq_refl) Call)
      as (mid & suffix & Parts & Skip & Suffix & Arrived).
    exists fs,mid,suffix,tau,out,d,answer.
    exact (conj Parts (conj Skip (conj Suffix (conj Arrived (conj Seen (conj Later Good)))))).
  - set (a := S (S (S (S clock)))).
    destruct ReadL as (ReadL & Owner & Store & Since & ReturnTo & (handler & Frames & Handles) &
      ds0 & lim0 & G0 & Fs0 & P0 & sp0 & before0 & rest0 & v0 & t0 &
      AtContext & AtLimits & Locals0 & Rows & Orig & Window0 & Goal0 & Size & Ok & Limit & Sizes & All).
    destruct (declaration_at_request i init es z Ready Ow Fit Earlier prefix x post first tau0 held0 state0
      frames context limit ps goal0 facts arithmetic_kind None (after_builder arithmetic_kind) ret
      addr offset count fc fl N clock fs r b site u rho cmd J held mem Split Start Tail
      (ex_intro _ entry eq_refl) Walk At ReadC ReadS ReadL End Table) as (Path & Initial & pi0 & Reached0).
    destruct (dispatch_builder i init pi0 (turn (actual i)) tau0 held0 state0 ret frames N clock
      context limit ps goal0 facts addr offset count ds0 lim0 G0 sp0 before0 Fs0 rest0 v0 t0
      Ready Ow Fit Reached0 At AtContext AtLimits Locals0 ReadS Rows Orig Window0)
      as (Builder & Links & places & k0 & _ & h0 & Len & Points & Answer & _ & _ & Here & route & Go).
    assert (Early : root goal0 < a).
    { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Goal0
        (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ At)). unfold a. lia. }
    pose proof (fun j l R A B => proj2 (Points j l R A B)) as Found.
    set (cell := Cell 0 (NativeUnrTableBuilder.empty_builder context limit addr offset count)).
    assert (Empty : fetch ((a,cell)::N) (field a F_values_) = Some (map_value NativeUnrTableStored.T_values [])).
    { unfold cell,fetch. cbn [root NativeCxxValue.member at_cell lookup]. now rewrite Nat.eqb_refl. }
    destruct (facts_before_member i held0 ret frames N a context limit ps goal0 facts
      ds0 lim0 G0 Fs0 P0 cell Ow Fit Goal0 Early Size Ok Sizes All Builder Links Empty
      places 0 tau0 h0 k0 (S a) Len Found (Nat.lt_succ_diag_r a) Answer Here)
      as [(events & picks & finish & L & tick & result & Exit & AtEnd & Late & Only & cl & Cells)|Operation].
    { subst held0 frames N L.
      destruct (leaving_system i init pi sigma own h k K M n pc pl goal ds limits G Fs P
        q f sp before rest v t a ret handler ((fs ++ route) ++ events) picks finish cl tick result
        Ready Ow Fit Past Client Context Limits Locals Origin Window Goal Valid Bound Facts
        ReturnTo Handles (NativeUnrTableArguments.walks_together _ _ _
          (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Go) _ _ Exit) AtEnd Only)
        as (Result & path & final & Back & Last).
      left. destruct (to_next_call _ _ _ Back _ _ _ _ Tail (ex_intro _ entry eq_refl) Call)
        as (mid & suffix & Parts & Skip & Suffix & Arrived).
      exists path,mid,suffix,picks,final,tick,result.
      split;[exact Parts|]. split;[exact Skip|]. split;[exact Suffix|]. split;[exact Arrived|].
      split;[exact Last|]. split;[unfold a in Late;lia|exact Result]. }
    right. exists a.
    destruct (builder_choice N a goal0 Fs0 P0 places 0 k0 Goal0 Early Size Ok Sizes All Len Found)
      as (refute & argument & Q & Choice & Read & Low & FitsQ & OkQ & Which).
    destruct (to_next_call _ _ _ (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Go)
      _ _ _ _ Tail (ex_intro _ entry eq_refl) Call) as (mid & rest1 & Parts & Skip & Suffix & Arrived).
    split;[exact Path|]. split.
    { exists Q,(prefix ++ (fs ++ route)),mid,rest1,tau0,held0,h0,frames,k0,context,limit,ps,goal0,facts,ret,
        addr,offset,count,N,ds0,lim0,G0,Fs0,P0,places,refute,argument.
      split;[now rewrite Split,Parts,app_assoc|].
      split;[exact (routed_join _ _ _ _ _ Start Skip)|]. split;[exact Suffix|].
      rewrite <- Choice. split.
      { exists prefix,x,first,armed,entry,(fs ++ route),replies.
        split;[reflexivity|]. split;[exact Start|]. split;[reflexivity|]. split;[unfold a;lia|].
        exact (conj Skip (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Go)). }
      split;[exact Arrived|]. split;[exact Here|].
      split;[exact Builder|]. split;[exact Links|].
      split;[cbn [born memory next];now rewrite NativeCxxLogic.fetch_there by lia|].
      split;[exact Low|]. split;[exact FitsQ|]. split;[exact OkQ|]. split;[reflexivity|].
      split;[exact Answer|]. split;[exact Goal0|]. split;[exact Early|].
      split;[exact Size|]. split;[exact Ok|]. split;[exact Limit|].
      exact (conj Sizes (conj All (conj Len (conj Found (conj Operation Which))))). }
    split.
    + intro Live. pose proof (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier (conj Path Live)) as Life.
      exact (proj1 (NativeUnrTableLastCache.builder_field _ _ _ _ _ _ Ready Ow Fit Earlier Life)).
    + split.
      * intros field_id p Safe Use. right. right. right. right. right. left.
        exists es,z,a,field_id. exact (conj eq_refl (conj eq_refl (conj (or_intror Path) (conj Safe Use)))).
      * intro Guard. right. exists es,z. exact (conj eq_refl (conj eq_refl (conj Path Guard))).
Qed.

From Stdlib Require Import String Bool.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeUnrLibrary NativeUnrTableArguments.
From CppL Require NativeUnrBufferFactSource NativeUnrBufferAgreement NativeUnrSource NativeUnrRun NativeUnrMarks.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation host_walk := (walk B.point event non_table_step).
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation scope := NativeUnrBufferFactSource.under_scope.
Local Abbreviation text := (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables marks scope).

Definition system_operands :=
  [EId "context" []; EId "facts" []; EId "proposition" []; EId "limits" []; EId "locals" []].
Definition translate_facts := ECall (EFunction 465) system_operands.

Fixpoint translation_sites (s : stmt) : list expr :=
  match s with
  | SSeq a b | SIf _ _ _ a b => translation_sites a ++ translation_sites b
  | SBlock a | STry a _ => translation_sites a
  | SDecl _ "system" (IEq x) => [x]
  | _ => []
  end.
Lemma system_operand_site :
  match kernel_function 321 with
  | Some f => match fn_body f with Some s => translation_sites s | _ => [] end
  | None => []
  end = [translate_facts].
Proof. vm_compute. reflexivity. Qed.

Lemma system_conversion : forall env pc a goal pl l R U V W X k,
  assoc "context" env = Some (LRef R pc) ->
  assoc "facts" env = Some (LObj U (at_cell a)) ->
  assoc "proposition" env = Some (LRef V goal) ->
  assoc "limits" env = Some (LRef W pl) ->
  assoc "locals" env = Some (LRef X (at_cell l)) ->
  text env translate_facts k =
    Invoke 92 [RLoc (at_cell a)] (fun facts => Invoke 92 [RLoc (at_cell l)] (fun locals =>
      Invoke 9681 [RLoc pc;facts;RLoc goal;RLoc pl;locals] k)).
Proof.
  intros * C A G L S. unfold translate_facts,system_operands.
  cbn [NativeUnrSource.eval].
  unfold NativeUnrSource.roles_in,NativeUnrSource.conversion_code,NativeUnrSource.handed.
  cbn [NativeUnrSource.eval
    NativeUnrSource.drops_self NativeUnrSource.object_class NativeUnrSource.resting
    NativeUnrSource.rests NativeUnrSource.variable_named filter].
  rewrite C,A,G,L,S. cbn [negb NativeUnrSource.object_class].
  unfold NativeUnrSource.variable_named,NativeUnrSource.rests. cbn [NativeUnrSource.resting].
  rewrite C,A,G,L,S. reflexivity.
Qed.

From CppL Require NativeUnrBufferBound NativeUnrBufferSimple.
Local Abbreviation returned_view a g xs := (RVal (VSpan (Place a (Some g) []) 0 (List.length xs))).
Lemma inside_restored : forall E sigma m c es ns h r v own out,
  bruns E (kernel_buffer E) c es ns (BStopped (Returned h r)) ->
  H.j_back (H.joint_of (member E) m) h r = Some (v,own,out) ->
  host_walk (E,(sigma,H.inside m c)) (es ++ [Action Control])
    (E,(sigma,H.PRunning (H.p_next m v) (H.p_frames m) own out)).
Proof.
  intros * Run Back. remember (BStopped (Returned h r)) as stop eqn:Final in Run.
  induction Run as [x|x e y fs notes z One Rest IH].
  - subst x. econstructor;[|constructor].
    unfold non_table_step,B.stepP,B.advance,H.ppace.
    cbn [at_table snd fst H.inside H.pstep H.pleave H.parranges]. now rewrite Back.
  - cbn [app]. econstructor;[|exact (IH Final)].
    destruct x;[| |discriminate One];
      unfold non_table_step,B.stepP,B.advance,H.ppace;
      cbn [at_table snd fst H.inside H.pstep H.pleave H.parranges];now rewrite One.
Qed.

Lemma inside_return : forall E sigma m c es ns h r v own,
  bruns E (kernel_buffer E) c es ns (BStopped (Returned h r)) ->
  H.j_back (H.joint_of (member E) m) h r = Some (v,own,h) ->
  host_walk (E,(sigma,H.inside m c)) (es ++ [Action Control])
    (E,(sigma,H.PRunning (H.p_next m v) (H.p_frames m) own h)).
Proof. intros. eapply inside_restored;eassumption. Qed.

Lemma span_route : forall E sigma own h k K a g t data xs cap,
  own a = true -> buffer_at E t a g data xs cap h ->
  exists es, host_walk (E,(sigma,H.PRunning (Invoke 92 [RLoc (at_cell a)] k) K own h)) es
    (E,(sigma,H.PRunning (k (returned_view a g xs)) K own h)).
Proof.
  intros * Own Buffer.
  set (m := H.Pending 92 [RLoc (at_cell a)] k K own h).
  destruct (NativeUnrBufferSimple.simple_marked _ _ _ NativeUnrBufferSimple.Span) as [Mark _].
  assert (Member : join own 92 [RLoc (at_cell a)] = H.JMember).
  { unfold join. rewrite Mark. assert (Whole : H.whole own (at_cell a) = true) by (unfold H.whole;cbn [root at_cell];now rewrite Own).
    cbn [Marks.mark_role]. now rewrite Whole. }
  assert (Joint : H.joint_of (member E) m =
    H.Joint (text_of 92 DSpan own h a t BReturn)
      (room_of (NativeUnrBufferMachine.header kernel_anatomy t data (List.length xs) cap))
      (fun h' r => option_map (fun v => (v,own,h')) (NativeUnrBufferAgreement.handed a g data (List.length xs) r))).
  { unfold H.joint_of,m. cbn [H.p_held H.p_store H.p_index H.p_args]. unfold member.
    rewrite Mark. cbn [root at_cell]. rewrite (proj1 Buffer).
    cbn [Marks.mark_role]. rewrite header_parts_header,Nat2Z.id. reflexivity. }
  destruct (NativeUnrBufferBound.ends _ _ _ _ _
    (NativeUnrBufferAgreement.span_agrees E E own t a g data xs cap h Own Buffer))
    as (gs & ns & h' & result & Run & _ & -> & r & -> & Hand & _).
  assert (Back : H.j_back (H.joint_of (member E) m) h r = Some (returned_view a g xs,own,h)).
  { rewrite Joint. cbn [H.j_back]. now rewrite Hand. }
  exists (Action Control :: gs ++ [Action Control]).
  refine (Move _ _ _ _ _ _ _ _ _ (inside_return E sigma m _ gs ns h r _ _ Run Back)).
  assert (Outside : table_member 92 = false) by (vm_compute;reflexivity).
  unfold non_table_step,B.stepP,B.advance,H.ppace.
  cbn [at_table calls_table snd fst H.inside H.pstep H.pperform H.parranges].
  rewrite Outside,Member. change (member E own h 92 [RLoc (at_cell a)]) with (H.joint_of (member E) m).
  now rewrite Joint.
Qed.

From CppL Require NativeUnrBufferSize NativeUnrBufferCalls NativeUnrBufferClient.

(* An unheld cell takes the ordinary marked entry. Its projection also
   uses the generation of the client cell, including for an empty vector. *)
Lemma ordinary_span : forall E sigma own h k K a g t xs,
  own a = false ->
  lookup a (memory (client h)) = Some (Cell g (VVec t xs)) ->
  host_walk (E,(sigma,H.PRunning (Invoke 92 [RLoc (at_cell a)] k) K own h))
    [Action Control; Action Access; Action Access; Action Control]
    (E,(sigma,H.PRunning (k (returned_view a g xs)) K own h)).
Proof.
  intros * Plain Read.
  destruct (NativeUnrBufferSimple.simple_marked _ _ _ NativeUnrBufferSimple.Span) as [Mark _].
  assert (Whole : H.whole own (at_cell a) = false).
  { unfold H.whole. cbn [root at_cell]. now rewrite Plain. }
  assert (Member : join own 92 [RLoc (at_cell a)] = H.JOutside).
  { unfold join. rewrite Mark. cbn [Marks.mark_role]. now rewrite Whole. }
  assert (Outside : table_member 92 = false) by (vm_compute; reflexivity).
  econstructor.
  { unfold non_table_step,B.stepP,B.advance,H.ppace.
    cbn [at_table calls_table snd fst H.pstep H.pperform H.parranges].
    rewrite Outside,Member. reflexivity. }
  rewrite (NativeUnrBufferCalls.entered_member _ _ _ Mark).
  cbv beta iota zeta delta [NativeUnrSource.member_program Marks.mark_role NativeUnrLibrary.into
    NativeUnrLibrary.sequel NativeUnrLibrary.load NativeUnrLibrary.part NativeUnrLibrary.done].
  econstructor.
  { unfold non_table_step,B.stepP,B.advance,H.ppace.
    cbn [at_table calls_table snd fst H.pstep H.pperform H.parranges].
    rewrite Whole. unfold NativeUnrBufferMachine.resolve.
    cbn [at_cell root]. rewrite Read,Plain.
    cbn [current version at_cell NativeUnrBufferMachine.spot_fetch].
    unfold fetch. cbn [at_cell root]. rewrite Read. reflexivity. }
  econstructor.
  { unfold non_table_step,B.stepP,B.advance,H.ppace.
    cbn [at_table calls_table snd fst H.pstep H.pperform H.parranges].
    cbn [contents calls_table H.pperform root at_cell]. rewrite Read. reflexivity. }
  econstructor; [reflexivity|constructor].
Qed.

Lemma current_span : forall E sigma own h k K a t xs,
  H.tidy E own h ->
  fetch (memory (src own h)) (at_cell a) = Some (VVec t xs) ->
  exists g es,
    let p := Place a (Some g) [] in
    fetch (memory (src own h)) p = Some (VVec t xs) /\
    host_walk (E,(sigma,H.PRunning (Invoke 92 [RLoc (at_cell a)] k) K own h)) es
      (E,(sigma,H.PRunning (k (RVal (VSpan p 0 (List.length xs)))) K own h)).
Proof.
  intros * Tidy Read. destruct (own a) eqn:Own.
  2: { unfold fetch in Read. cbn [root at_cell] in Read.
       rewrite (NativeUnrBufferClient.view_plain _ _ _ Own) in Read.
       destruct (lookup a (memory (client h))) as [[g v]|] eqn:At; [|discriminate].
       change (Some v = Some (VVec t xs)) in Read. injection Read as ->.
       exists g,[Action Control; Action Access; Action Access; Action Control].
       split;[|exact (ordinary_span E sigma own h k K a g t xs Own At)].
       unfold fetch. cbn [root]. rewrite (NativeUnrBufferClient.view_plain _ _ _ Own),At.
       cbn [current version generation]. now rewrite Nat.eqb_refl. }
  assert (Whole : H.whole own (at_cell a) = true) by (unfold H.whole;cbn [root at_cell];now rewrite Own).
  destruct (NativeUnrBufferSize.held_cell _ _ _ _ Tidy Whole)
    as [Bad|(t' & g & data & seq & cap & Buffer & Visible)].
  { rewrite Read in Bad. discriminate. }
  rewrite Read in Visible. injection Visible as <- <-.
  destruct (span_route E sigma own h k K a g t data xs cap Own Buffer) as (es & Steps).
  exists g,es. split;[|exact Steps]. cbn [root at_cell] in Buffer.
  unfold fetch. cbn [root]. rewrite (NativeUnrBufferAgreement.view_buffer _ _ _ _ _ _ _ _ _ Own Buffer).
  cbn [current version generation]. now rewrite Nat.eqb_refl.
Qed.

Lemma ready_client : forall i sigma own h c K d,
  B.observes i (at_host i sigma own h c K) d -> H.tidy (actual i) own h.
Proof.
  intros * (_ & _ & _ & [_ Seen] & _). cbn [snd] in Seen. now inversion Seen.
Qed.

From CppL Require NativeKernelFactObjects NativeKernelCheckLin NativeKernelFactEvidence.

(* The call in check_under passes two buffers by span. Take their live
   generations and sizes from their headers. The two conversion bodies
   preserve the store and do not consume a caller evaluation order. *)
Theorem facts_at_request : forall i init es z,
  ready i -> owed i -> fit (NativeUnrTarget.environment i) -> earlier i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k K env pc a goal pl l R U V W X
      ds limits G assumptions facts proof P t ty r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let c := text env translate_facts k in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  assoc "context" env = Some (LRef R pc) ->
  assoc "facts" env = Some (LObj U (at_cell a)) ->
  assoc "proposition" env = Some (LRef V goal) ->
  assoc "limits" env = Some (LRef W pl) ->
  assoc "locals" env = Some (LRef X (at_cell l)) ->
  fetch M (at_cell a) = Some (VVec t (NativeKernelFactObjects.statements facts)) ->
  fetch M (at_cell l) = Some (VVec ty (map enc_ty (rev G))) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length G) -> every NativeKernelTrees.ty_fits G ->
  fits_evid (NELin facts proof) -> Forall (NativeKernelCheckLin.fact_ok ds limits G assumptions) facts ->
  (exists fs mid suffix tau out d answer Fs,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M d) answer) /\
     n < d /\ map native_of_prop Fs = map fst facts /\ system_result ds limits G Fs P answer) \/
  builder_at_request i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail End Table C A Q L S0
    Values Binders Context Limits Goal Valid Size Types Fits Checked.
  destruct (NativeKernelFactEvidence.decoded_rows _ _ _ _ _ _ Fits Checked)
    as (Fs & Same & Rows & Bound & Each). rewrite Rows in Values.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Split,length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  pose proof (ready_client i sigma own h c K d (proj1 View)) as Tidy.
  set (two := fun rows => Invoke 92 [RLoc (at_cell l)] (fun locals =>
    Invoke 9681 [RLoc pc;rows;RLoc goal;RLoc pl;locals] k)).
  pose proof (system_conversion _ _ _ _ _ _ _ _ _ _ _ k C A Q L S0) as Form.
  destruct (current_span (actual i) sigma own h two K a t (map enc_of_prop Fs)
    Tidy Values) as (g & left & Facts & First).
  rewrite length_map in First.
  set (sp := Place a (Some g) []) in *.
  set (rows := VSpan sp 0 (List.length Fs)).
  set (one := fun locals => Invoke 9681 [RLoc pc;RVal rows;RLoc goal;RLoc pl;locals] k).
  destruct (current_span (actual i) sigma own h one K l ty (map enc_ty (rev G))
    Tidy Binders) as (gen & right & Locals & Second).
  rewrite length_map,length_rev in Second.
  set (q := Place l (Some gen) []) in *.
  set (locals := VSpan q 0 (List.length G)).
  set (op := system_call pc rows goal pl locals k).
  set (call := at_host i sigma own h op K).
  assert (Both : host_walk first (left ++ right) call).
  { unfold first,c. rewrite Form. exact (NativeUnrTableArguments.walks_together _ _ _ First _ _ Second). }
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (to_next_call _ _ _ Both _ _ _ _ Tail (ex_intro _ entry eq_refl) Call)
    as (y & rest & Parts & Skip & Suffix & s & On).
  pose proof (routed_join _ _ _ _ _ Start Skip) as Prefix.
  assert (Equals : es = (prefix ++ left ++ right) ++ rest) by (rewrite Split,Parts,app_assoc;reflexivity).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Equals,!length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi' & d' & _ & Present & _).
  destruct y as [store [[[flag segment] client notes policy] ticks]].
  cbn [snd fst A.active] in On. subst segment.
  destruct ticks as [|m].
  2: { destruct Present as [_ (? & ? & ? & ? & ? & ? & ? & Pending & _)]. discriminate Pending. }
  destruct Present as [_ [Eq Empty]]. cbn [snd fst A.client_point A.active A.sent] in Eq,Empty.
  subst client notes.
  assert (Loc : NativeKernelLinearSystem.span_argument M (RVal locals) G).
  { exists q,0,ty,[],[]. cbn [app]. rewrite app_nil_r. exact (conj eq_refl (conj eq_refl (conj Locals (conj Size Types)))). }
  assert (Window : NativeKernelLinearSystemMain.fact_window True sp (VVec t (map enc_of_prop Fs))
    t [] (map enc_of_prop Fs) []).
  { left. unfold NativeKernelLinearSystemMain.window. now rewrite app_nil_r. }
  assert (Origin : NativeKernelLinearSystemMain.fact_origin M sp (VVec t (map enc_of_prop Fs))) by now left.
  destruct (system_at_request i init es z Ready Ow Fit Earlier (prefix ++ left ++ right) rest
    store flag s policy sigma own h k K pc pl goal ds limits G Fs P q 0 sp [] [] _ t
    r b site u rho cmd J held mem Equals Prefix Suffix End Table Context Limits Loc Origin Window
    Goal Valid Bound Each) as [(fs & mid & suffix & tau & out & last & answer & Cut & Trace & After &
      Returned & Seen & Later & Good)|Here];[|now right].
  left. exists ((left ++ right) ++ fs),mid,suffix,tau,out,last,answer,Fs.
  split;[now rewrite Parts,Cut,app_assoc|].
  exact (conj (routed_join _ _ _ _ _ Skip Trace) (conj After (conj Returned
    (conj Seen (conj Later (conj Same Good)))))).
Qed.

From CppL Require Import NativeKernelCertificate NativeArithmeticCertificate Certificate
  NativeKernelContradiction NativeUnrTableCheckSum NativeUnrTableSumRequest.
Local Open Scope nat_scope.
Local Abbreviation on_client y p :=
  (exists site, snd (A.active (fst (snd y))) = AtClient site p).

(* A source witness for the first table access in a live Farkas
   branch. No receiver, physical address or table image is supplied. *)
Definition sum_caller i init len R cmd current :=
  exists pre post x tau own h k K M0 a q g ps pl act nodes L kind d ms r b s u rho J held mem,
  let first := at_host i tau own h (depth_call a q kind d k) K in
  let n := next (src own h) in let M := memory (src own h) in
  let dest := at_host i rho held mem cmd J in
  let z := (r,(A.Point (b,AtClient s dest) dest [] u,0)) in
  len = List.length (pre ++ post) /\ R = fst r /\ current = src held mem /\
  runs (initial i init) pre x /\ on_client x first /\ runs x post z /\ at_table dest = true /\
  NativeCxxLogic.extends M0 M /\ NativeCxxLogic.below a M0 /\
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) /\
  fetch M0 pl = Some (enc_limits L) /\ limits_fit L /\
  fetch M0 q = Some (enc_certificate (FarkasSum ms)) /\ fits_certificate (FarkasSum ms) /\
  every constraint_fits act /\ fits_size (List.length act) /\
  nodes <= max_certificate_nodes L /\ (Z.of_nat d < 4294967296)%Z /\
  before_dispatch x post /\ In n (map fst (memory current)).

Lemma sum_origin : forall i init len R cmd current,
  ready i -> owed i -> fit (NativeUnrTarget.environment i) -> earlier i init len ->
  receivers_before i init len -> sum_caller i init len R cmd current ->
  row_origin i init len R cmd current.
Proof.
  intros * Ready Ow Fit Earlier Prior
    (pre & post & x & tau & own & h & k & K & M0 & a & q & g & ps & pl & act & nodes & L & kind & d & ms &
     r & b & s & u & rho & J & held & mem & Eq & -> & State & Start & Here & Tail & Table & Ext & Below &
     Obj & Limits & Fits & Cert & Size & Valid & Len & Count & Safe & First & Live).
  subst len current.
  exact (active_farkas _ _ _ _ Ready Ow Fit Earlier Prior pre post x tau own h k K M0 a q g ps pl
    act nodes L kind d ms r b s u rho cmd J held mem eq_refl Start Here Tail eq_refl Table Ext Below
    Obj Limits Fits Cert Size Valid Len Count Safe First Live).
Qed.

Definition source_requests :=
  first_with (fun i init n R cmd s => requests_rows i init n R cmd s ->
    row_origin i init n R cmd s \/ sum_caller i init n R cmd s \/ after_payment i init n R cmd s).

Theorem source_table_induction :
  first_with (fun i init n R cmd s => requests_rows i init n R cmd s ->
    receivers_before i init n ->
    row_origin i init n R cmd s \/ sum_caller i init n R cmd s \/ after_payment i init n R cmd s) ->
  m7 sorted_table.
Proof.
  intro Sites.
  assert (Ref : m7 host).
  { apply NativeUnrTableCacheTag.table_refined_from_ownership.
    pose proof NativeUnrTableCacheTag.launched_cache as Empty.
    refine (attached_from_cases (fun i init n R cmd s =>
      receivers_before i init n -> row_origin i init n R cmd s \/ sum_caller i init n R cmd s \/ after_payment i init n R cmd s) Empty _ _).
    - intros i init n Ready Ow Fit Earlier Prior pi tau K R s cmd Past Case.
      refine (receive_row Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ Past _).
      destruct (Case Prior) as [Known|[Live|Paid]];[exact Known| |].
      + exact (sum_origin _ _ _ _ _ _ Ready Ow Fit Earlier Prior Live).
      + exact (payment_origin _ _ _ _ _ _ Ready Ow Fit Earlier Prior Paid).
    - intros i init Ready pi es r b site u tau cmd K own h p d Run Past View Earlier Owned First.
      destruct (request_if_needed i init Ready pi es r b site u tau cmd K own h Run Past View)
        as [Done|Ask].
      + intro Prior. left;left;now left.
      + exact (Sites i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Ask). }
  exact (sorted_from_host Ref).
Qed.

Theorem source_table_refined : source_requests -> m7 sorted_table.
Proof.
  intro Sites. apply source_table_induction.
  intros i init Ready pi es r b site u tau cmd K own h p d Run Past View Earlier Owned First Ask Prior.
  exact (Sites i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Ask).
Qed.
