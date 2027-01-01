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

From CppL Require NativeUnrIntegrated NativeUnrClosed NativeUnrEveryPlatform NativeUnrAdaptive
  NativeUnrSortedPolicy NativeUnrHostWithin.

Local Abbreviation saw_exit :=
  (fun i y d o (View : observes i y d) => P.exits i (snd y) d o (proj1 View)).

(* A labelled start already gives this walk and its matching source
   prefix. No dispatch beyond the prefix has to be justified here. *)
Local Lemma table_prefix : forall f s es y,
  start plain source_octets f s -> NativeUnrTarget.path plain s es (Within point y) ->
  exists i sigma pi rest d,
    s = Calling point i sigma pi /\ es = NativeUnrTarget.Action Control :: rest /\
    symbol i = f /\ owed i /\ made captured (context_given i) /\
    matching point stepP initial observes clock policy below reflects i sigma pi /\
    NativeUnrAdaptive.walk point event stepP (initial i sigma) rest y /\ observes i y d /\
    forall choices, checked (replying (environment i) choices) enter open (snd d).
Proof.
  intros f s es y Start Path.
  destruct (NativeUnrIntegrated.matching_walk point stepP exitP initial observes clock policy
    below reflects fit _ _ _ _ Start Path)
    as (i & sigma & pi & rest & -> & Trace & Sym & Ow & _ & M & Match & W).
  pose proof (NativeUnrIntegrated.matching_history point stepP exitP initial observes clock policy
    below reflects fit saw_exit _ M) as Made.
  pose proof (NativeUnrHostWithin.owed_history _ Ow Made) as Ready.
  destruct (proj2 Match _ _ W) as (gs & d & View & Reached & _).
  exists i,sigma,pi,rest,d.
  split; [reflexivity|]. split; [exact Trace|].
  exact (conj Sym (conj Ow (conj Made (conj Match (conj W
    (conj View (NativeUnrSortedPolicy.checked_replies i sigma pi d Ready Reached))))))).
Qed.

Lemma live_table : forall x, live plain x -> valid x.
Proof.
  intros [i sigma pi|[r [y n]]] L; [exact I|].
  destruct L as (f & s & es & St & Path).
  destruct (table_prefix _ _ _ _ St Path)
    as (i & _ & _ & _ & [rho x] & _ & _ & _ & _ & _ & _ & _ & View & Checks).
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
Proof. intro Ref. exact (guarded_m7 plain valid fail live_table Ref). Qed.

Theorem sorted_table_refined : row_origins -> m7 sorted_table.
Proof. intro Rows. exact (sorted_from_host (table_refined_from_rows Rows)). Qed.

Theorem same_table_paths : forall f s, start plain source_octets f s -> forall es t,
  NativeUnrTarget.path sorted_table s es t <-> NativeUnrTarget.path plain s es t.
Proof.
  intros f s St es t.
  exact (same_paths plain valid fail live_table s es t
    (live_start plain f s St)).
Qed.

(* Default construction introduces a header, without asking for a
   node. A pending expression instead brings its existing tree. Run
   the constructors in declaration order on the very heap advanced
   by the client's BeginCell. *)
From CppL Require NativeKernelOrderedTable NativeUnrTableStored
  NativeUnrTableBuilder NativeUnrTableCopyReceipt NativeUnrTablePickedHost
  NativeUnrTablePicks NativeUnrTableLoan NativeKernelLinearState.
Section Declarations.
Import NativeKernelLinearState ListNotations.
Local Open Scope list_scope.

Local Abbreviation root_tree := NativeKernelOrderedTable.tree.
Local Abbreviation leaf_tree := NativeKernelOrderedTable.Leaf.
Local Abbreviation declaration := (instance + root_tree)%type.

Definition fields_to_start c : list declaration :=
  flat_map (fun slot => match snd slot with
    | RMap ord k w => [inl (Instance k w ord)] | _ => [] end)
    (NativeUnrTableStored.tables_of c).
Definition at_declaration R a val : list declaration :=
  match NativeUnrTableStorage.expression (at_cell a) val with
  | Some (_,clear) =>
      match outgoing R with
      | Some t => [inr t]
      | None => if clear then fields_to_start C_Expression else [] end
  | None =>
      match val with
      | VObj c _ => if Pos.eqb c C_Builder then fields_to_start C_Builder else []
      | VMap ord k w [] => [inl (Instance k w ord)]
      | _ => [] end
  end.

Definition introduce_header (d : declaration) k :=
  match d with
  | inl T => TCall false T 127 [] (fun r => match r with
        | HVal v => TPlace v (fun _ => k) | _ => TStuck Construct end)
  | inr t => TPlace (table_object t) (fun _ => k)
  end.
Local Definition placed_entry h (d : declaration) :=
  placed (table_object (match d with inl _ => leaf_tree | inr t => t end)) h.

Local Lemma headers_run : forall E ds k K h,
  exists gs, truns E kernel_special (TRunning (fold_right introduce_header k ds) K h)
    gs [] (TRunning k K (fold_left placed_entry ds h)).
Proof.
  intros E ds k K. induction ds as [|[T|t] ds IH]; intro h.
  - exists []. constructor.
  - destruct (IH (placed (table_object leaf_tree) h)) as (gs & Run).
    exists (NativeUnrTarget.Action Control :: NativeUnrTarget.Action Control :: NativeUnrTarget.Action Construct :: gs).
    eapply (truns_trans _ _ _ [NativeUnrTarget.Action Control; NativeUnrTarget.Action Control] [] _ (NativeUnrTarget.Action Construct :: gs) []).
    + exact (NativeUnrTableBuilder.default_member_run E false T _ K h).
    + refine (TNext _ _ _ _ _ _ [] _ _ _); [reflexivity|exact Run].
  - destruct (IH (placed (table_object t) h)) as (gs & Run).
    exists (NativeUnrTarget.Action Construct :: gs).
    refine (TNext _ _ _ _ _ _ [] _ _ _); [reflexivity|exact Run].
Qed.

Local Abbreviation together h R :=
  (HStore (client h) (autos h) (space R) (calls R) (claims R)).

Local Lemma begun_store : forall h R a val,
  fold_left placed_entry (at_declaration R a val) (together h R) =
    together h (begin_cell R a val).
Proof.
  intros h R a val. unfold at_declaration,begin_cell.
  destruct NativeUnrTableStored.member_tables as [Terms Builder].
  destruct (NativeUnrTableStorage.expression (at_cell a) val) as [[p clear]|].
  - unfold take_tree. destruct (outgoing R); [reflexivity|].
    destruct clear; [|reflexivity]. unfold fields_to_start. now rewrite Terms.
  - destruct val; try reflexivity.
    + destruct (Pos.eqb _ _); [|reflexivity]. unfold fields_to_start. now rewrite Builder.
    + destruct rows; reflexivity.
Qed.

Theorem table_declaration : forall f s es R pending b site a rs u n E tau val k K own h,
  let p := (A.Point (b,NativeUnrTablePicks.AtClient site (E,(tau,PRunning (Begin val k) K own h))) a rs u,n) in
  start sorted_table source_octets f s ->
  NativeUnrTarget.path sorted_table s es (Within point ((R,pending),p)) ->
  exists t w,
    stepP ((R,pending),p) = Some (BeginCell val,(t,w)) /\
    NativeUnrTarget.path sorted_table s (es ++ [BeginCell val]) (Within point (t,w)) /\
    let address := next (client h) in
    let before := together h R in let after := together h (fst t) in
    numbered before /\ numbered after /\
    forall cont stack, exists gs, flat_map NativeUnrBufferMachine.question gs = [] /\
      truns E kernel_special
        (TRunning (fold_right introduce_header cont (at_declaration R address val)) stack before)
        gs [] (TRunning cont stack after).
Proof.
  intros f s es R pending b site a rs u n E tau val k K own h p St Path.
  pose proof (proj1 (same_table_paths f s St es _) Path) as Run.
  destruct (table_prefix _ _ _ _ St Run)
    as (i & sigma & _ & rest & _ & _ & _ & _ & _ & _ & _ & Walk & _).
  assert (Names : numbered (together h R)) by exact (numbered_run i sigma rest _ _ Walk).
  assert (Step : exists e t w, stepP ((R,pending),p) = Some (e,(t,w))).
  { assert (Sel : select R p = Some p) by (destruct n; reflexivity).
    assert (Prep : prepare (R,pending) p = Some R)
      by (destruct pending as [[[l x]|] mark]; reflexivity).
    unfold stepP. change (fst (R,pending)) with R. rewrite Sel,Prep.
    unfold p,P.stepP,A.stepP,NativeUnrTableLoan.loan_step.
    cbn [A.active NativeUnrTablePickedHost.at_table NativeUnrTablePickedHost.calls_table snd].
    destruct b; do 3 eexists; reflexivity. }
  destruct Step as (e & t & w & Step).
  destruct (NativeUnrTableCopyReceipt.begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step)
    as [-> Born].
  exists t,w. split; [exact Step|]. split.
  - apply (proj2 (same_table_paths f s St _ _)).
    assert (Advance : transition plain (Within point ((R,pending),p)) (BeginCell val)
      (Within point (t,w))) by (exists (t,w); now split).
    clear - Run Advance. induction Run; cbn [app].
    + econstructor; [exact Advance|constructor].
    + econstructor; [eassumption|now apply IHRun].
  - rewrite Born. split; [exact Names|]. split; [exact (fresh_cells _ _ _ Names)|].
    intros cont stack.
    destruct (headers_run E (at_declaration R (next (client h)) val) cont stack (together h R))
      as (gs & Headers).
    rewrite begun_store in Headers. exists gs. split; [|exact Headers].
    exact (truns_questions _ _ _ _ _ _ Headers).
Qed.
End Declarations.

Lemma live_invocation : forall r y n E tau j args k K own h,
  live sorted_table (Within point (r,(y,n))) ->
  A.client_point y = (E,(tau,PRunning (Invoke j args k) K own h)) ->
  exists i d, B.observes i (E,(tau,PRunning (Invoke j args k) K own h)) d.
Proof.
  intros r y n E tau j args k K own h (f & s & es & St & Path) Caller.
  pose proof (proj1 (same_table_paths f s St es _) Path) as Run.
  destruct (table_prefix _ _ _ _ St Run)
    as (i & _ & _ & _ & d & _ & _ & _ & _ & _ & _ & _ & View & _).
  destruct n as [|n].
  - exists i,d. rewrite <- Caller. exact (observed_client _ _ _ _ View).
  - destruct View as [View _]. cbn [snd P.observes] in View.
    destruct (snd (A.active y)) as [| |start p]; try contradiction.
    destruct View as [Eq (E' & sigma & own' & h' & cmd & K' & bits & -> & _)].
    rewrite Eq in Caller. discriminate Caller.
Qed.

Theorem table_reserve : forall r y n E tau p count k K own h,
  live sorted_table (Within point (r,(y,n))) ->
  A.client_point y = (E,(tau,PRunning (Invoke 95 (RLoc p :: count :: nil) k) K own h)) ->
  join own 95 (RLoc p :: count :: nil) = JMember ->
  exists t g data xs cap, buffer_at E t (root p) g data xs cap h /\
    (Z.of_nat (count_at own h count) <= max_size E t)%Z.
Proof.
  intros * Live Client Join.
  destruct (live_invocation _ _ _ _ _ _ _ _ _ _ _ Live Client) as (i & draw & View).
  eapply NativeUnrBufferLength.reserve_bound_at; eassumption.
Qed.

Theorem table_append : forall r y n E tau j p arg d k K own h,
  live sorted_table (Within point (r,(y,n))) ->
  A.client_point y = (E,(tau,PRunning (Invoke j (RLoc p :: arg :: nil) k) K own h)) ->
  join own j (RLoc p :: arg :: nil) = JMember -> push j arg d ->
  exists t g data xs cap, buffer_at E t (root p) g data xs cap h /\
    (Z.of_nat (S (List.length xs)) <= max_size E t)%Z.
Proof.
  intros * Live Client Join Push.
  destruct (live_invocation _ _ _ _ _ _ _ _ _ _ _ Live Client) as (i & draw & View).
  eapply NativeUnrBufferLength.append_bound_at; eassumption.
Qed.

From CppL Require Import NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrProgress.

(* An observed exit gives the source path on the same invocation and
   the same allocation refusal, even if a member call hid its requests. *)
Local Lemma projected : forall f s es r q o,
  start sorted_table source_octets f s ->
  NativeUnrTarget.path sorted_table s es (Within point (r,q)) ->
  observe_exit sorted_table (Within point (r,q)) = Some o ->
  Forall NativeUnrTarget.defined es /\
  (forall t a, numbered (HStore t a (space (fst r)) (calls (fst r)) (claims (fst r)))) /\
  exists j boot gs last,
    observe_arguments sorted_table s = Some j /\ symbol j = f /\
    start source_host source_octets f boot /\ observe_arguments source_host boot = Some j /\
    NativeUnrTarget.path source_host boot gs last /\ observe_exit source_host last = Some o /\
    forall x, caused (environment j) gs x -> caused (environment j) es x.
Proof.
  intros * St Path Exit.
  pose proof (proj1 (same_table_paths _ _ St _ _) Path) as Run.
  destruct (table_prefix _ _ _ _ St Run)
    as (i & sigma & pi & rest & d & -> & -> & Sym & Ow & Made & Match & Walk & _).
  destruct (proj2 Match _ _ Walk) as (gs & w & View & _ & Shadow).
  pose proof (NativeUnrHostWithin.owed_history _ Ow Made) as Ready.
  assert (First : observes i (initial i sigma) (begun i sigma)).
  { destruct (proj2 Match _ _ (Stay _ _ _ _)) as (_ & x & Seen & _).
    pose proof (observed_client i (fst (initial i sigma)) (fst (snd (initial i sigma))) x Seen)
      as (_ & _ & Fit & _).
    split; [apply P.first; assumption|intros Bad; discriminate]. }
  split.
  { constructor; [exact I|].
    exact (NativeUnrAnswering.beside_defined point stepP observes clock policy below reflects
      NativeUnrTableRouting.safe i pi (begun i sigma) _ _ _ _ _ _ Shadow
      (Reached _ _ _ _ _ _ _) (proj2 (call_paces i sigma Ready pi))). }
  split; [intros; exact (numbered_run i sigma rest r q Walk)|].
  pose proof (course_runs _ _ _ _ _ _ _ (shadow_course _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Shadow)) as Trace.
  rewrite (P.exits i q w o (proj1 View) Exit) in Trace.
  set (j := answered i pi).
  assert (R : runs (environment j) enter open (launched j (symbol j)) gs (Stopped o)).
  { unfold j. rewrite answered_environment,symbol_answered,answered_launched. exact Trace. }
  destruct (runs_drawn _ _ _ _ _ _ R 0 sigma) as (tau & _ & Pick).
  assert (M : made captured (context_given j)) by (destruct i; exact Made).
  assert (SymJ : symbol j = f) by (unfold j; now rewrite symbol_answered).
  pose proof (NativeUnrClosed.may_begin j tau (owed_every i pi Ow) M) as Call.
  rewrite SymJ in Call.
  exists j,(NativeUnrClosed.before_call j tau),(NativeUnrTarget.Action Control :: gs),
    (At captured (environment j) tau (List.length gs) (Stopped o)).
  split; [reflexivity|]. split; [exact SymJ|]. split; [exact Call|]. split; [reflexivity|].
  split; [exact (NativeUnrClosed.whole_path j tau _ _ Pick)|]. split; [reflexivity|].
  unfold j. rewrite answered_environment.
  intros x (op & part & ds & [Bad|In] & Paid); [discriminate|].
  pose proof (NativeUnrAnswering.beside_caused point stepP observes clock policy below reflects
    recorded record_step (fun i pi y es e z d fs _ x Rec Sn St R _ => reflected i pi y es e z d fs x Rec Sn St R)
    i pi _ _ _ _ _ _ Shadow nil
    (P.recorded_first i sigma (Site (at_cell 0) 0 (State nil 0) (State nil 0) 0 0)) First x
    (ex_intro _ op (ex_intro _ part (ex_intro _ ds (conj In Paid))))) as Actual.
  destruct Actual as (a & k & ds' & Here & Refused). exists a,k,ds'. now split; [right|].
Qed.

Local Lemma meets_on : forall f s es z o (Q : list event -> outcome state rv -> Prop),
  start sorted_table source_octets f s -> NativeUnrTarget.path sorted_table s es z ->
  observe_exit sorted_table z = Some o -> Forall NativeUnrTarget.defined es ->
  Q es o -> meets sorted_table Q s.
Proof.
  intros f s es z o Q St Path Exit Safe Good.
  apply (keeps plain valid fail live_table f s Q St).
  pose proof (proj1 (same_table_paths _ _ St _ _) Path) as Run.
  destruct (NativeUnrClosed.follows plain
    (goes_once point stepP exitP initial observes clock policy below reflects fit)
    (exit_ends point stepP exitP initial observes clock policy below reflects fit final)
    Q _ _ _ _ Run Exit Safe Good)
    as (inv & W & lt & rank & WF & Init & Each).
  split; [exact (descent _ _ _ _ _ _ WF Each _ _ Init)|].
  intros trace y Walk.
  destruct (preserve _ _ _ _ _ _ Each _ _ _ Walk nil Init) as [Defined At].
  split; [exact Defined|]. specialize (Each _ _ At).
  destruct (observe_exit plain y); [exact Each|exact (proj1 Each)].
Qed.

(* Keep all three entry guarantees on this start. The projected path
   supplies the public object representation to recovery below. *)
Theorem entry_at_exit : forall f s es r q o,
  start sorted_table source_octets f s ->
  NativeUnrTarget.path sorted_table s es (Within point (r,q)) ->
  observe_exit sorted_table (Within point (r,q)) = Some o ->
  at_entry sorted_table f s /\
  (forall c im, observe_arguments sorted_table s = Some (Check c im) -> callable c ->
    meets sorted_table (callable_post c) s) /\
  (forall c im, observe_arguments sorted_table s = Some (CheckGap c im) -> open_callable c ->
    meets sorted_table (fun trace z => refuses_gap c (Some z) /\
      match z with Raised _ ex => caused (open_machine c) trace ex | _ => True end) s) /\
  (forall t a, numbered (HStore t a (space (fst r)) (calls (fst r)) (claims (fst r)))) /\
  exists boot gs last,
    start source_host source_octets f boot /\
    observe_arguments source_host boot = observe_arguments sorted_table s /\
    NativeUnrTarget.path source_host boot gs last /\ observe_exit source_host last = Some o.
Proof.
  intros * St Path Exit.
  destruct (projected _ _ _ _ _ _ St Path Exit)
    as (Safe & Names & j & boot & gs & last & Args & Sym & Call & Read & Run & End & Caused).
  assert (Pub : f = entry_point \/ f = define_point)
    by (rewrite <- Sym; destruct j; first [left; reflexivity|right; reflexivity]).
  destruct NativeUnrClosed.kernel_refined as [Ref [Checks Gaps]].
  split.
  - destruct (proj2 (Ref f Pub) _ Call) as (k & Get & _ & Rep & _ & Done).
    rewrite Read in Get. injection Get as <-.
    exists j. split; [exact Args|]. split; [exact Sym|]. split; [exact Rep|].
    apply (meets_on _ _ _ _ _ (post j) St Path Exit Safe).
    pose proof (proj2 (Done _ _ Run)) as Out. rewrite End in Out.
    split; [|exact (proj2 (proj2 Out))].
    destruct o; first [exact I|apply Caused; exact (proj1 (proj2 Out))].
  - split.
    + intros c im A C. rewrite A in Args. injection Args as <-.
      cbn [symbol] in Sym. subst f.
      apply (meets_on _ _ _ _ _ _ St Path Exit Safe).
      pose proof (proj2 (proj2 (Checks c im _ Call Read C) _ _ Run)) as Out.
      rewrite End in Out. destruct o; try exact (proj2 Out).
      exact (conj (proj1 (proj2 Out))
        (conj (proj1 (proj2 (proj2 Out))) (Caused _ (proj2 (proj2 (proj2 Out)))))).
    + split.
      * intros c im A C. rewrite A in Args. injection Args as <-.
        cbn [symbol] in Sym. subst f.
        apply (meets_on _ _ _ _ _ _ St Path Exit Safe).
        pose proof (proj2 (proj2 (Gaps c im _ Call Read C) _ _ Run)) as Out.
        rewrite End in Out. split; [exact (proj1 (proj2 Out))|].
        destruct o; first [exact I|apply Caused; exact (proj2 (proj2 Out))].
      * split; [exact Names|]. exists boot,gs,last. split; [exact Call|].
        split; [now rewrite Read,Args|exact (conj Run End)].
Qed.

(* Use the physical store and counters at the actual return. Blocks
   belonging to unrelated objects survive both conversion and cleanup. *)
Theorem table_recovery : forall c im s es r q t result v,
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
  intros c im s es r q t result v St Args Path Exit Verdict.
  destruct (entry_at_exit _ _ _ _ _ _ St Path Exit) as
    ((j & Seen & _ & _ & _ & Done) & _ & _ & Names & boot & gs & last & Call & Read & Run & End).
  rewrite Args in Seen,Read. injection Seen as <-.
  pose proof (proj2 (Done _ _ Path)) as Out. rewrite Exit in Out.
  destruct Out as (_ & _ & _ & _ & _ & _ & _ & Published).
  split; [exact (Published v Verdict)|]. intros a R0 h.
  destruct (checked_recovery_at source_host NativeUnrClosed.kernel_refined
    c im _ _ _ _ _ _ Call Read Run End Verdict) as [_ Convert].
  exact (Convert a (space R0) (calls R0) (claims R0) (Names _ _)).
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
  let t := (fst r,(Some (l,x),next_return (snd (snd r)) v (Action Access))) in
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
      by (unfold prepare,copying;destruct (fst (snd r)) as [[m y]|];reflexivity).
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
    first_operation i here own a ret K M /\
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
