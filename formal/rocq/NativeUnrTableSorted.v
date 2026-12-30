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

Theorem sorted_table_refined : row_origins -> m7 sorted_table.
Proof.
  intro Rows. pose proof (table_refined_from_rows Rows) as Ref.
  exact (guarded_m7 plain valid fail (live_table Ref) Ref).
Qed.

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

Theorem origins_at_requests : row_requests -> row_origins.
Proof.
  intros Resolve i sigma Ready pi es r b site u tau cmd K own h p d Run Past View Earlier Owned First.
  pose proof (Resolve i sigma Ready pi es r b site u tau cmd K own h
    Run Past View Earlier Owned First) as Active.
  destruct cmd;try solve [left;left;exact I].
  - destruct (reached_read _ _ _ _ _ _ _ _ Ready Past) as (z & Read & After).
    destruct (expression_load p0 z) as [[l x]|] eqn:Expr.
    2: { left;left. intros val _l _x ds cont Fetch Value. rewrite Read in Fetch.
         injection Fetch as <-. rewrite Expr in Value. discriminate. }
    destruct (k z) eqn:Call;try solve [
      left;left;intros val _l _x ds cont Fetch Value Ask;
      rewrite Read in Fetch;injection Fetch as <-;rewrite Call in Ask;discriminate].
    apply Active.
    destruct (acquiring_load _ _ _ r b site u _ _ _ _ _ _ _ _ _ _ _ Ready Past View Read Expr Call)
      as (Step & Copy & Seen).
    eexists z,l,x,_,_,es,r,_,_,_,tau,own,h,K.
    split;[exact Read|]. split;[exact Expr|]. split;[exact Call|]. split.
    + intro Check. exact (no_input_copy _ _ _ _ _ _ _ _ _ _ Check View Read Expr).
    + split;[reflexivity|]. split;[exact Run|]. split;[exact Step|]. split;[reflexivity|].
      exact (conj Copy (conj eq_refl Seen)).
  - destruct (table_member i0) eqn:Mark.
    + pose proof (calls_on_checks i p d View Mark) as Check.
      apply Active. exact (conj Mark (conj Check
        (receiver_input _ _ _ _ _ _ _ _ _ _ Ready Past View Mark Check))).
    + left;left. intros Hit. congruence.
Qed.

Theorem requested_table_refined : row_requests -> m7 sorted_table.
Proof. intro Requests. exact (sorted_table_refined (origins_at_requests Requests)). Qed.
