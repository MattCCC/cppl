(* A reached table operation uses its suspended caller's allocator and
   the actual arena with which the member was launched. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxHeapLogic NativeSourceOctets NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrAnswering NativeUnrSortedHost
  NativeUnrKernelMembers NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableNames
  NativeUnrTableProjection NativeUnrTableSearch NativeUnrTableQuestions
  NativeUnrTablePicks NativeUnrTableRouting NativeUnrTableAllocation
  NativeUnrSpecialSource NativeUnrTableSorted.
From CppL Require NativeUnrTableAlive NativeUnrTableOrigin NativeUnrTableLoan
  NativeUnrComparatorArguments NativeUnrTableRecorded NativeUnrMemberStorage NativeUnrTableStable
  NativeUnrIntegratedExecution NativeUnrSpecialStores.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module O := NativeUnrTableOrigin.
Module S := NativeUnrMemberStorage.
Module X := NativeUnrIntegratedExecution.
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation aligned i sigma pi :=
  (matching point stepP initial observes clock policy below reflects i sigma pi).
Local Abbreviation state_at E w ctx c sigma x := (AtText E w ctx (InTable c sigma x)).
Local Abbreviation node rho b E w ctx c sigma x a rs u n :=
  (Within point (rho,(A.Point (b,state_at E w ctx c sigma x) a rs u,n))).

(* The matching run supplies the observations at all earlier prefixes. *)
Local Lemma active_store : forall i init pi es z, aligned i init pi ->
  runs (initial i init) es z -> named z /\ O.in_text i init (List.length es) (fst z) (snd z).
Proof.
  intros i init pi es z [_ Seen] Walk.
  set (n := List.length es).
  assert (Kept : forall x fs y, runs x fs y -> forall pre,
    runs (initial i init) pre x -> List.length pre + List.length fs <= n ->
    named x -> O.in_text i init n (fst x) (snd x) ->
    named y /\ O.in_text i init n (fst y) (snd y)).
  { intros * Path. induction Path as [x|[u a] e [r v] fs y One Tail IH];
      intros pre Prefix Bound Names Origin; [now split|].
    destruct (Seen _ _ Prefix) as (gs & d & [View _] & _).
    cbn [List.length] in Bound.
    refine (IH _ (NativeUnrTableAlive.one_more _ _ _ _ _ Prefix One)
      _ (named_step _ _ _ One Names) _).
    - rewrite length_app. cbn [List.length]. lia.
    - exact (O.text_step _ _ n pre _ _ _ _ _ _ ltac:(lia) Prefix Origin View One). }
  apply (Kept _ _ _ Walk [] (Stay _ _ _ _)); [apply Nat.le_refl| |exact I].
  split; split; [constructor|apply below_nil|constructor|apply below_nil].
Qed.

Local Definition supplied F st :=
  match st with
  | AtSite _ p => fst p = F
  | AtText E _ _ _ => E = F
  | AtClient _ _ => True end.
Local Lemma allocator_step : forall x e y F, segment_step x = Some (e,y) ->
  supplied F x -> supplied F y.
Proof.
  intros [s p|E w ctx st|s p] e y F Step Env; cbn [segment_step] in Step; [| |discriminate].
  - destruct (launch_site _ _) as [[[a k] z]|]; [|discriminate].
    destruct (context_at s k), (table_clock z); try discriminate. injection Step as _ <-. exact Env.
  - destruct (table_step _ _ _) as [[a z]|]; [|discriminate].
    unfold deliver in Step. destruct (receive _ _ _) as [[t p]|]; injection Step as _ <-; [exact I|exact Env].
Qed.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation moved rho := (fst (rho : store),(None,None)).
Local Definition continued rho b E w ctx c sigma x a rs u e :=
  node (moved rho) b E w ctx c sigma x a (rs ++ requests [e]) u 0.

Local Lemma advance : forall rho b E w ctx c sigma x a rs u e y,
  tstep E kernel_special x = Some (e,y) ->
  receive E w (InTable c sigma y) = None ->
  valid (node rho b E w ctx c sigma x a rs u 0) ->
  transition sorted_table (node rho b E w ctx c sigma x a rs u 0) e
    (continued rho b E w ctx c sigma y a rs u e).
Proof.
  intros * Step No Live.
  left. split; [exact Live|]. eexists. split; [|reflexivity].
  destruct rho as [R [[[l v]|] mark]].
  all: unfold stepP; cbn [NativeUnrTableRouting.select calling A.active prepare copying fst snd];
    unfold P.stepP,A.stepP,NativeUnrTableLoan.loan_step;
    cbn [A.active segment_step table_step]; rewrite Step;
    unfold deliver; rewrite No;
    cbn [NativeUnrTableLoan.forward NativeUnrTableLoan.delivered A.advance
      NativeUnrTableRecorded.heard NativeUnrTableRecorded.remember_row A.active A.client_point A.sent A.replies P.advance snd fst];
    rewrite Step; erewrite O.finish_text by reflexivity; reflexivity.
Qed.

Local Abbreviation past := NativeUnrTableStable.past.
Local Definition fresh h v :=
  let b := next (blocks h) in let g := placed v h in
  lookup b (memory (blocks h)) = None /\ numbered g /\
  lookup b (memory (blocks g)) = Some (Cell 0 v) /\
  forall a, a <> b -> lookup a (memory (blocks g)) = lookup a (memory (blocks h)).

Local Lemma added : forall h v, numbered h -> fresh h v.
Proof.
  intros h v Names. unfold fresh. split.
  - destruct (lookup _ _) as [old|] eqn:At; [|reflexivity].
    exact (False_rect _ (Nat.lt_irrefl _ (proj2 Names _ _ At))).
  - split; [now apply numbered_placed|].
    split; [apply lookup_cons_eq|]. intros a Diff. apply lookup_cons_ne. exact Diff.
Qed.

Local Lemma existed : forall b M N, NativeCxxHeap.remove_cell b M = Some N ->
  exists c, lookup b M = Some c.
Proof.
  intros b M. induction M as [|[a c] M IH]; intros N Gone; cbn [NativeCxxHeap.remove_cell] in Gone;
    [discriminate|].
  destruct (Nat.eqb b a) eqn:Eq.
  - apply Nat.eqb_eq in Eq. subst a. exists c. apply lookup_cons_eq.
  - destruct (NativeCxxHeap.remove_cell _ _) as [T|] eqn:Old; [|discriminate].
    apply Nat.eqb_neq in Eq. rewrite lookup_cons_ne by exact Eq. now apply (IH T).
Qed.

Definition removed b h g :=
  (exists c, lookup b (memory (blocks h)) = Some c) /\
  client g = client h /\ autos g = autos h /\ next (blocks g) = next (blocks h) /\
  numbered g /\ past b (blocks g) /\
  (forall a, a <> b -> lookup a (memory (blocks g)) = lookup a (memory (blocks h))).
Local Lemma gone : forall b h g, numbered h -> dropped b h = Some g -> removed b h g.
Proof.
  intros b h g Names Given.
  pose proof (numbered_dropped _ _ _ Given Names) as Later. unfold dropped in Given.
  destruct (NativeCxxHeap.remove_cell _ _) as [M|] eqn:Drop; [|discriminate].
  injection Given as <-.
  destruct (existed _ _ _ Drop) as (c & At).
  split; [now exists c|]. split; [reflexivity|]. split; [reflexivity|].
  split; [reflexivity|]. split; [exact Later|]. cbn [blocks next memory].
  rewrite (remove_cell_is _ _ _ Drop), (NativeUnrSpecialStores.drop_cleared _ _ (proj1 Names)).
  split.
  - split; [exact (proj2 Names _ _ At)|].
    intros In. destruct (named_in _ _ In) as (x & Found).
    cbn [memory] in Found. rewrite NativeUnrSpecialStores.lookup_cleared_in in Found by now left. discriminate.
  - intros a Diff. apply NativeUnrSpecialStores.lookup_cleared. intros [->|[]]. contradiction.
Qed.

Local Definition lasts base x :=
  match x with
  | TRunning _ _ h | TUnwound _ _ h | TStopped (Returned h _) | TStopped (Raised h _) =>
      S.since base h
  | TStopped _ => True end.

Local Lemma placed_lives : forall base h v, S.since base h -> S.since base (placed v h).
Proof.
  intros base h v [H Gone]. split; [exact H|].
  intros a Old. destruct (Gone _ Old) as [Before Absent].
  unfold NativeUnrTableStable.past. cbn [placed blocks next memory map fst].
  split; [lia|intros [Eq|Seen]; [lia|exact (Absent Seen)]].
Qed.

Local Lemma dropped_lives : forall base b h g, dropped b h = Some g ->
  S.since base h -> S.since base g.
Proof.
  intros * Step [H Gone]. unfold dropped in Step.
  destruct (NativeCxxHeap.remove_cell _ _) as [M|] eqn:Drop; [|discriminate].
  injection Step as <-. split; [exact H|]. intros a Old.
  destruct (Gone _ Old) as [Before Absent]. split; [exact Before|].
  cbn [blocks memory]. rewrite (remove_cell_is _ _ _ Drop).
  intro Seen. exact (Absent (names_dropped _ _ _ Seen)).
Qed.

Local Lemma lasts_step : forall E enter x e y base, tstep E enter x = Some (e,y) ->
  lasts base x -> lasts base y.
Proof.
  intros E enter [cmd K h|ex K h|o] e y base Step History; cbn [tstep] in Step; [| |discriminate].
  - destruct cmd; cbn [tperform] in Step; try discriminate;
      repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold twrong in Step; injection Step as <- <-;
      first [exact History | exact I | apply placed_lives; exact History | apply S.push_history; exact History
            | eapply S.write_history; eassumption | eapply S.pop_history; eassumption
            | eapply dropped_lives; eassumption].
  - unfold tunwind in Step.
    repeat match type of Step with context [match ?r with _ => _ end] => destruct r eqn:? end;
      unfold twrong in Step; injection Step as <- <-;
      first [exact History | exact I | eapply S.pop_history; eassumption].
Qed.

Local Definition lives_at base st :=
  match st with
  | InTable _ _ x => lasts base x
  | InComparator h _ _ _ => S.since base h
  end.
Local Lemma carried : forall E n h k K d e z base,
  relay E n h k K d = Some (e,z) -> S.since base h -> lives_at base z.
Proof.
  intros * Step History. unfold relay in Step.
  destruct (step _ _ _ _ _) as [[a y]|]; [|discriminate].
  injection Step as _ <-. unfold after_callback.
  repeat lazymatch goal with
    | |- lives_at _ (match ?w with _ => _ end) => destruct w
  end; exact History.
Qed.
Local Ltac source_cases Step :=
  repeat lazymatch type of Step with
  | (match ?w with _ => _ end = _) => destruct w
  | (None = Some _) => discriminate Step
  end.
Local Lemma member_step : forall E ctx st e z base, table_step E ctx st = Some (e,z) ->
  lives_at base st -> lives_at base z.
Proof.
  intros E ctx [c sigma x|h k K d] e z base Step History.
  - cbn [table_step] in Step.
    destruct (tstep _ _ _) as [[a y]|] eqn:One.
    + injection Step as _ <-. exact (lasts_step _ _ _ _ _ _ One History).
    + unfold ask_at in Step. source_cases Step. eapply carried; [exact Step|exact History].
  - exact (carried _ _ _ _ _ _ _ _ _ Step History).
Qed.

Definition kept base seg :=
  match seg with
  | AtSite _ _ => False
  | AtClient s _ => forall a, past a (blocks base) -> past a (node_store s)
  | AtText _ _ _ st => lives_at base st
  end.
Local Lemma release_to : forall E w st t p base, receive E w st = Some (t,p) ->
  lives_at base st -> forall a, past a (blocks base) -> past a (node_store t).
Proof.
  intros E w [c tau x|] t p base Reply Hist; [|discriminate].
  change (receive_site E tau w x = Some (t,p)) in Reply.
  unfold receive_site in Reply. source_cases Reply.
  all: unfold resume_site in Reply; source_cases Reply;
    destruct (suspended_locals w); injection Reply as <- _; exact (proj2 Hist).
Qed.
Local Lemma service : forall x es y, walk segment event segment_step x es y ->
  forall base, kept base x -> kept base y /\ forall F, supplied F x -> supplied F y.
Proof.
  intros * W. induction W as [x|[s p|E w ctx st|s p] e y es z One Tail IH];
    intros base Hist; [now split|contradiction| |discriminate].
  cbn [segment_step] in One.
  destruct (table_step E ctx st) as [[j a]|] eqn:Step; [|discriminate].
  injection One as <- <-. pose proof (member_step _ _ _ _ _ _ Step Hist) as Next.
  unfold deliver in IH. destruct (receive E w a) as [[t p]|] eqn:Done; [|exact (IH base Next)].
  destruct (IH base (release_to _ _ _ _ _ _ Done Next)) as [Live Clock].
  exact (conj Live (fun F _ => Clock F I)).
Qed.

From CppL Require NativeUnrTableChecking NativeUnrBufferGeneration NativeUnrTableValuesDispatch.
Local Abbreviation view := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).

(* Every routed table operation comes from a Check or CheckGap. The
   table borrows the live client cells, replacing at most the local
   expression's contents while keeping its generation and clock. *)
Local Lemma located_live : forall R s id args t, locals R s id args = Some t ->
  S.L.live s -> S.L.live t /\ next t = next s.
Proof.
  intros * Step Alive. unfold locals in Step. source_cases Step.
  all: injection Step as <-; split; try reflexivity; try exact Alive.
  unfold S.L.live. cbn [next memory]. unfold NativeUnrTableValuesDispatch.expression_locals.
  destruct (lookup _ _); [apply S.L.stacked_update|]; exact Alive.
Qed.

Local Definition borrowed s p :=
  match snd (snd (p : B.point)) with
  | H.PRunning _ _ own h => S.L.live (view own h) /\
      S.L.live (local_store s) /\ next (local_store s) = next (view own h)
  | _ => False end.
Local Lemma live_site : forall i R v d p s,
  P.observes i v d -> calling v = Some p -> locate R p = Some s -> borrowed s p.
Proof.
  intros * Seen Call At. destruct (called _ _ Call) as (b & t & a & rs & u & -> & Table).
  change (B.observes i a d /\ a = p /\ rs = []) in Seen. destruct Seen as [Base [-> _]].
  pose proof (NativeUnrTableChecking.calls_on_checks i p d Base Table) as Check.
  destruct p as [E [tau [cmd K own h| | |]]]; try discriminate At.
  destruct cmd; try discriminate At.
  destruct d as [sigma x]. destruct Base as (_ & Ow & _ & [_ Show] & G & Run & _).
  cbn [snd] in Show. inversion Show; subst.
  pose proof (NativeUnrBufferGeneration.checking_progress _ _ _ _ _ Check Ow Run eq_refl)
    as ([_ [Live _]] & _).
  unfold locate in At. cbn [snd] in At.
  destruct (target _ _ _) as [loc|]; [|discriminate].
  destruct (locals _ _ _ _) as [src|] eqn:Here; [|discriminate].
  destruct (NativeUnrTableStorage.addresses R loc); try discriminate. injection At as <-.
  split; [exact Live|exact (located_live _ _ _ _ _ Here Live)].
Qed.

Local Lemma dispatched : forall p s w init, borrowed s p -> dispatch_site s p = Some (w,init) ->
  exists h, S.L.live (autos h) /\ lasts h init.
Proof.
  intros [E [tau [cmd K own h| | |]]] s w init Good Step; try contradiction Good.
  destruct Good as [Live [Local Time]].
  assert (Indexed : S.L.live (State (memory (local_store s)) (next (view own h)))).
  { rewrite <- Time. exact Local. }
  unfold dispatch_site in Step. cbn [snd] in Step.
  source_cases Step.
  all: try unfold iterator_site in Step; try unfold insert_site in Step;
    try unfold query_site in Step; try unfold term_site in Step;
    cbn [snd] in Step; source_cases Step.
  all: injection Step as _ <-;
    lazymatch goal with |- exists _, _ /\ lasts _ (TRunning _ _ ?g) => exists g end;
    split; [|exact (conj (S.A.Idle _) (fun _ Old => Old))].
  all: first [exact Live|exact Local|exact Indexed].
Qed.

Local Lemma started_site : forall s p e z, borrowed s p ->
  segment_step (AtSite s p) = Some (e,z) -> exists h, S.L.live (autos h) /\ kept h z.
Proof.
  intros * Site Step. cbn [segment_step] in Step. unfold launch_site in Step.
  destruct (dispatch_site s p) as [[m init]|] eqn:Dispatch; [|discriminate].
  destruct (dispatched _ _ _ _ Site Dispatch) as (base & Live & Old).
  destruct (tstep _ _ _) as [[a g]|] eqn:Run; [|discriminate].
  source_cases Step. injection Step as _ <-.
  exists base. exact (conj Live (lasts_step _ _ _ _ _ _ Run Old)).
Qed.

Definition permitted x :=
  match x with
  | TRunning cmd K h =>
      match cmd with
      | TLoad l _ => exists v, S.reads h l v /\ NativeCxxLogic.proper v = true
      | TPeek l _ => exists v, S.reads h l v
      | TWrite b l v _ => exists g, spot_assign b h l v = Some g /\ S.writes b h l v g
      | TBegin v _ =>
          lookup (next (autos h)) (memory (autos h)) = None /\
          NativeUnrSpecialGoals.settled_at (pushed v h) (S.S.newest h) v
      | TLeave _ => match K with TAutomatic a :: _ => S.automatic_end h a | _ => True end
      | _ => True end
  | TUnwound _ (TAutomatic a :: _) h => S.automatic_end h a
  | _ => True end.

Local Lemma permissions : forall E x base, numbered_in x ->
  S.L.live (autos base) -> lasts base x ->
  (forall op, tstep E kernel_special x <> Some (Fault op,TStopped Undefined)) -> permitted x.
Proof.
  intros E [cmd K h|ex K h|o] base Names Initial Past Safe; [| |exact I].
  all: pose proof (proj1 (proj2 (S.A.history_progress _ _ (proj1 Past) Initial))) as Live.
  - destruct cmd; try exact I; cbn [tstep tperform] in Safe.
    + destruct (spot_fetch h l) as [v|] eqn:Read;
        [destruct (NativeCxxLogic.proper v) eqn:Ok|]; try exact (False_rect _ (Safe Access eq_refl)).
      exists v. exact (conj (S.readable _ _ _ Names Live Read) Ok).
    + destruct (spot_fetch h l) as [v|] eqn:Read; [|exact (False_rect _ (Safe Access eq_refl))].
      exists v. exact (S.readable _ _ _ Names Live Read).
    + destruct (spot_assign structural h l v) as [g|] eqn:Write; [|exact (False_rect _ (Safe Access eq_refl))].
      exists g. exact (conj Write (S.writable _ _ _ _ _ Names Live Write)).
    + split; [apply NativeCxxHeapLogic.below_lookup; exact (S.L.stacked_below _ _ Live)|].
      exact (S.S.settled_newest _ _).
    + destruct K as [|[a| | | | |] K]; try exact I.
      destruct (popped a h) as [g|] eqn:Pop; [exact (S.left_scope _ _ _ Live Pop)|].
      exact (False_rect _ (Safe Destroy eq_refl)).
  - destruct K as [|[a| | | | |] K]; try exact I.
    cbn [tstep tunwind] in Safe.
    destruct (popped a h) as [g|] eqn:Pop; [exact (S.left_scope _ _ _ Live Pop)|].
    exact (False_rect _ (Safe Destroy eq_refl)).
Qed.

Local Lemma from_launch : forall i init pi n R p E w ctx st,
  aligned i init pi -> O.launched_by i init n R p (AtText E w ctx st) ->
  E = fst p /\ exists h, S.L.live (autos h) /\ lives_at h st.
Proof.
  intros * [_ Seen] (pre & x & y & s & es & _ & Prefix & <- & Call & Site & Run).
  destruct (Seen _ _ Prefix) as (gs & d & [View _] & _).
  pose proof (live_site _ _ _ _ _ _ View Call Site) as Borrow.
  inversion Run as [|? e z fs ? One More]; subst.
  destruct (started_site _ _ _ _ Borrow One) as (base & Live & Old).
  destruct (service _ _ _ More _ Old) as [After Clock].
  split; [exact (Clock _ (allocator_step _ _ _ _ One eq_refl))|].
  exists base. exact (conj Live After).
Qed.

Theorem issued : forall f s es rho b E w ctx c sigma x a rs u n,
  let y := node rho b E w ctx c sigma x a rs u n in
  start sorted_table source_octets f s -> NativeUnrTarget.path sorted_table s es y ->
  n = 0 /\ valid y /\ numbered_in x /\ permitted x /\
  (forall op, tstep E kernel_special x <> Some (Fault op,TStopped Undefined)) /\
  exists i init pi, s = Calling point i init pi /\ E = allocator (environment i).
Proof.
  intros f s es rho b E w ctx c sigma x a rs u n y St Path.
  pose proof (proj1 (same_table_paths f s St es _) Path) as Run.
  assert (Live : valid y) by (apply live_table; now exists f,s,es).
  destruct (NativeUnrTableSorted.table_prefix _ _ _ _ St Run)
    as (i & init & pi & rest & d & Begin & _ & _ & _ & _ & Match & W & View & _).
  destruct (active_store _ _ _ _ _ Match W) as [[_ Names] Origin].
  destruct n; [|exact (False_rect _ (proj1 View))].
  split; [reflexivity|]. split; [exact Live|]. split; [exact Names|].
  destruct (from_launch i init pi (List.length rest) (fst rho) a E w ctx _ Match Origin)
    as [Clock (base & Given & Old)].
  destruct (NativeUnrComparatorArguments.client_segment _ _ _ _ _ _ _ _ _ _ _ _ (proj1 View)) as (t & r & events & More).
  pose proof (NativeUnrComparatorArguments.passes _ _ _ _ _ _ _ _ _ More) as Safe.
  split; [exact (permissions _ _ _ Names Given Old Safe)|]. split; [exact Safe|].
  exists i,init,pi. split; [exact Begin|].
  rewrite Clock. exact (proj1 (observed_client _ _ _ _ View)).
Qed.

Local Abbreviation resumed K k g reply :=
  (match reply with Some ex => TUnwound ex K g | None => TRunning k K g end).
Definition supplied_at s es rho b E w ctx c sigma h cmd K a rs u i :=
  permitted (TRunning cmd K h) /\
  let step e x :=
    tstep E kernel_special (TRunning cmd K h) = Some (e,x) /\
    NativeUnrTarget.path sorted_table s (es ++ [e])
      (continued rho b E w ctx c sigma x a rs u e) in
  match cmd with
  | TRequest ds k =>
      let op := next (client h) in
      X.paid (environment i) op 0 ds /\
      step (RequestAt op 0 ds) (resumed K k (ticked h) (serve E op 0 ds))
  | TOpen k =>
      step (RequestAt (next (client h)) 0 []) (TRunning k K (started h))
  | TRequestIn ds k =>
      let op := operation h in let n := asked h in
      X.paid (environment i) op n ds /\
      step (RequestAt op n ds) (resumed K k (more (asks E op ds) h) (serve E op n ds))
  | TPlace v k =>
      fresh h v /\
      step (NativeUnrTarget.Action Construct) (TRunning (k (next (blocks h))) K (placed v h))
  | TDrop slot k =>
      exists g, dropped slot h = Some g /\ removed slot h g /\
        step (NativeUnrTarget.Action Release) (TRunning k K g) /\
        forall fs y, walk segment event segment_step (state_at E w ctx c sigma (TRunning k K g)) fs y ->
          kept g y
  | _ => True end.

(* Both clocks, grants and refusals refer to the caller's allocator.
   Giving back a slot is permanent through comparator returns, normal
   completion and exceptional cleanup, including the returned arena. *)
Theorem allocation : forall f s es rho b E w ctx c sigma h cmd K a rs u n,
  let y := node rho b E w ctx c sigma (TRunning cmd K h) a rs u n in
  start sorted_table source_octets f s -> NativeUnrTarget.path sorted_table s es y ->
  numbered h /\ exists i init pi, s = Calling point i init pi /\ E = actual i /\
    supplied_at s es rho b E w ctx c sigma h cmd K a rs u i.
Proof.
  intros f s es rho b E w ctx c sigma h cmd K a rs u n y St Path.
  destruct (issued _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ St Path)
    as (Eq & Live & Names & Perm & Safe & i & init & pi & Begin & Env).
  subst n. split; [exact Names|]. exists i,init,pi. split; [exact Begin|]. split; [exact Env|].
  split; [exact Perm|].
  assert (Go : forall e z, tstep E kernel_special (TRunning cmd K h) = Some (e,z) ->
    receive E w (InTable c sigma z) = None ->
    NativeUnrTarget.path sorted_table s (es ++ [e]) (continued rho b E w ctx c sigma z a rs u e)).
  { intros * Step No. apply (X.through _ _ _ _ _ _ Path).
    econstructor; [exact (advance _ _ _ _ _ _ _ _ _ _ _ _ _ Step No Live)|constructor]. }
  destruct cmd as [| | |ds k|k|ds k|v k|a0 k| | | | | | | | | | | | |]; try exact I.
  - split; [apply X.paid_here|]. split; [reflexivity|]. apply Go; [reflexivity|].
    destruct (serve E (next (client h)) 0 ds); reflexivity.
  - split; [reflexivity|]. apply Go; reflexivity.
  - split; [apply X.paid_here|]. split; [reflexivity|]. apply Go; [reflexivity|].
    destruct (serve E (operation h) (asked h) ds); reflexivity.
  - split; [exact (added _ _ Names)|]. split; [reflexivity|]. apply Go; reflexivity.
  - destruct (dropped a0 h) as [g|] eqn:Drop.
    + exists g. split; [first [exact Drop|reflexivity]|]. split; [exact (gone _ _ _ Names Drop)|].
      assert (Step : tstep E kernel_special (TRunning (TDrop a0 k) K h) =
        Some (NativeUnrTarget.Action Release,TRunning k K g)).
      { cbn [tstep tperform]. now rewrite Drop. }
      split; [exact (conj Step (Go _ _ Step eq_refl))|].
      intros fs z W. exact (proj1 (service _ _ _ W g (conj (S.A.Idle _) (fun _ Expired => Expired)))).
    + exfalso. apply (Safe Release). cbn [tstep tperform]. now rewrite Drop.
Qed.

From CppL Require Import NativeObligations KernelEntry NativeKernelSourceDispatch.
From CppL Require NativeUnrPublishedHeap NativeUnrInputBoxes NativeUnrIntegratedContinuation
  NativeUnrTableLogic NativeUnrTableStorage NativeKernelCallerLifetime NativeUnrClosed
  NativeUnrHistory NativeUnrFreshHost NativeUnrEveryPlatform NativeUnrIntegrated
  NativeUnrReturnMoves NativeUnrPublicationReturn.
Module Heap := NativeUnrPublishedHeap.
Module Continuation := NativeUnrIntegratedContinuation.
Module F := NativeUnrFreshHost.
Module Arena := NativeUnrTableStorage.

(* Every final store is bounded. An assignment of a moved argument and
   the Context replacement both preserve the names of caller cells. *)
Local Lemma parameter_low : forall n M r N,
  NativeCxxLogic.below n M ->
  (match r with RMove l => assign false M l VMoved = Some N | _ => N = M end) ->
  NativeCxxLogic.below n N.
Proof.
  intros * Low Move. destruct r; first [rewrite Move; exact Low|eapply below_assign; eassumption].
Qed.

Local Lemma client_low : forall i es t r, represented i -> post i es (Heap.observed t r) ->
  NativeCxxLogic.below (next t) (memory t).
Proof.
  intros [c im|x|c im|x] es t r Rep [_ Facts].
  - apply NativeKernelCallerLifetime.stacked_below.
    destruct r; exact (proj1 (proj2 (proj1 (proj2 (proj2 (proj2 Facts)))))).
  - destruct r as [v|ex].
    + destruct Facts as [Time (M & Move & Done)].
      pose proof (parameter_low _ _ (definition_argument x) M (proj1 Rep) Move) as Given.
      refine (below_later _ _ _ _ Time).
      destruct Done as [(d & token & g & y & j & z & _ & _ & _ & _ & _ & -> & _)|
        (e & _ & -> & _)]; [now apply below_update|exact Given].
    + destruct Facts as (_ & _ & Time & Move & _).
      exact (below_later _ _ _ (parameter_low _ _ (definition_argument x) _ (proj1 Rep) Move) Time).
  - apply NativeKernelCallerLifetime.stacked_below.
    destruct r; exact (proj1 (proj2 (proj1 (proj2 (proj2 Facts))))).
  - destruct Facts as [Return Time].
    destruct r; eapply below_later; [|exact Time| |exact Time];
      eapply (parameter_low _ _ (open_definition_argument x) _ (proj1 (proj1 Rep)));
      first [exact (proj1 (proj2 Return))|exact (proj1 (proj2 (proj2 Return)))].
Qed.

Local Abbreviation actual_history :=
  (made_here point stepP exitP initial observes clock policy below reflects fit).
Local Lemma keep_history : forall f s i es r q o t v,
  start sorted_table source_octets f s -> observe_arguments sorted_table s = Some i ->
  NativeUnrTarget.path sorted_table s es (Within point (r,q)) ->
  observe_exit sorted_table (Within point (r,q)) = Some o ->
  NativeUnrHistory.final_store o = Some t -> Continuation.retained i t = Some v ->
  actual_history v.
Proof.
  intros * St Args Path Exit Store Get.
  pose proof (proj1 (same_table_paths f s St _ _) Path) as Run.
  destruct (NativeUnrIntegrated.matching_walk point stepP exitP initial observes clock policy
    below reflects fit _ _ _ _ St Run)
    as (j & sigma & pi & rest & -> & _ & _ & Owed & Fit & Made & Match & W).
  change (Some (NativeUnrEveryPlatform.answered j pi) = Some i) in Args. injection Args as <-.
  destruct j as [c im|x|c im|x].
  - injection Get as <-. exact Made.
  - exact (Extended point stepP exitP initial observes clock policy below reflects fit x
      sigma pi rest _ o t v Made Owed Fit Match W Exit Store Get).
  - injection Get as <-. exact Made.
  - exact (Declined point stepP exitP initial observes clock policy below reflects fit x
      sigma pi rest _ o t v Made Owed Fit Match W Exit Store Get).
Qed.

(* Subsequent invocations can use this actual Context, including after
   a refusal or a throw, with any caller's reservation and choices. *)
Definition reusable v :=
  actual_history v /\
  forall prior j sigma, context_given j = v -> owed j ->
    let H := F.fresh_host prior in let a := NativeUnrClosed.before_call j sigma in
    start H source_octets (symbol j) a /\ completes H j a.
Local Lemma reuse : forall v, actual_history v -> reusable v.
Proof.
  intros v Past. split; [exact Past|].
  intros prior j sigma Same Owed H a.
  assert (Made : made captured (context_given j)).
  { rewrite Same. exact (NativeUnrIntegrated.matching_history point stepP exitP initial
      observes clock policy below reflects fit
      (fun i y d o View => P.exits i (snd y) d o (proj1 View)) _ Past). }
  pose proof (NativeUnrClosed.may_begin j sigma Owed Made) as St.
  assert (Pub : symbol j = entry_point \/ symbol j = define_point)
    by (destruct j; first [left; reflexivity|right; reflexivity]).
  destruct (proj2 (proj1 (F.fresh_refined prior) _ Pub) _ St) as (k & Read & _ & _ & Done).
  change (Some j = Some k) in Read. injection Read as <-. exact (conj St Done).
Qed.

(* The entire returned arena, including unrelated table slots, is
   shared by Context operations, input Box access and publication. *)
Theorem caller : forall f s es rho q o,
  start sorted_table source_octets f s ->
  NativeUnrTarget.path sorted_table s es (Within point (rho,q)) ->
  observe_exit sorted_table (Within point (rho,q)) = Some o ->
  exists i t r v, observe_arguments sorted_table s = Some i /\
    o = Heap.observed t r /\ post i es o /\
    Continuation.retained i t = Some v /\ reusable v /\
    (match r with NativeUnrTableLogic.Normal _ => True
     | NativeUnrTableLogic.Thrown ex => X.refused_at (environment i) (environment i) es ex end) /\
    forall a, let R := fst rho in
      let h := HStore t a (Arena.space R) (Arena.calls R) (Arena.claims R) in
      numbered h /\ Heap.retained_on i t h /\ NativeUnrInputBoxes.inputs i h /\
      forall c im result value, i = Check c im -> r = NativeUnrTableLogic.Normal result ->
        verdict_of result = Publishes value -> Heap.published_on c t result value h.
Proof.
  intros * St Path Exit.
  destruct (entry_at_exit _ _ _ _ _ _ St Path Exit) as
    ((i & Read & _ & Rep & _ & Done) & _ & _ & Names & _).
  pose proof (proj2 (Done _ _ Path)) as Out. rewrite Exit in Out. destruct Out as [_ Post].
  destruct (Continuation.stored _ _ _ Post) as (t & v & Store & Get).
  pose proof (keep_history _ _ _ _ _ _ _ _ _ St Read Path Exit Store Get) as Hist.
  assert (Kind : exists r, o = Heap.observed t r).
  { destruct o as [state val|state ex| |]; try discriminate Store; injection Store as <-;
      [exists (NativeUnrTableLogic.Normal val)|exists (NativeUnrTableLogic.Thrown ex)]; reflexivity. }
  destruct Kind as (r & ->).
  exists i,t,r,v. split; [exact Read|]. split; [reflexivity|]. split; [exact Post|].
  split; [exact Get|]. split; [exact (reuse _ Hist)|]. split.
  - destruct r; [exact I|exact (X.physical_failure _ _ _ _ eq_refl (proj1 Post))].
  - intros a R h. split; [exact (Names t a)|]. split.
    + exact (Heap.retained_context _ _ _ _ h Post (Names t a) (client_low _ _ _ _ Rep Post)).
    + split.
      * apply NativeUnrInputBoxes.from_image; [exact (Names t a)|exact Rep|].
        destruct i,r; try exact I; exact (proj1 (proj2 (proj2 Post))).
      * intros c im result value -> -> Verdict.
        destruct (proj2 (proj2 Post)) as (_ & _ & _ & _ & Accepted).
        pose proof (NativeUnrReturnMoves.publication_return _ _ _ (Accepted value Verdict)) as Move.
        exact (Heap.publication_at _ _ _ _ _ _ h Rep Post Verdict
          (NativeUnrPublicationReturn.return_then_recover _ _ _ t Move) (Names t a) eq_refl).
Qed.
