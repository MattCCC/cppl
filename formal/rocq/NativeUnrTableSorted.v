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
