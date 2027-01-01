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

Local Lemma from_launch : forall i init n r p E w ctx st,
  O.launched_by i init n r p (AtText E w ctx st) -> E = fst p.
Proof.
  intros * (pre & x & y & s & es & _ & _ & _ & _ & _ & Run).
  assert (Kept : forall x fs y, walk segment event segment_step x fs y ->
      supplied (fst p) x -> supplied (fst p) y).
  { intros * W. induction W; [auto|]. intro. apply IHW. eapply allocator_step; eassumption. }
  exact (Kept _ _ _ Run eq_refl).
Qed.

Local Lemma issued : forall f s es rho b E w ctx c sigma x a rs u n,
  let y := node rho b E w ctx c sigma x a rs u n in
  start sorted_table source_octets f s -> NativeUnrTarget.path sorted_table s es y ->
  n = 0 /\ valid y /\ numbered_in x /\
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
  exists i,init,pi. split; [exact Begin|].
  rewrite (from_launch i init (List.length rest) (fst rho) a E w ctx _ Origin).
  exact (proj1 (observed_client _ _ _ _ View)).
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
  forall base, kept base x -> kept base y.
Proof.
  intros * W. induction W as [x|[s p|E w ctx st|s p] e y es z One Tail IH];
    intros base Hist; [assumption|contradiction| |discriminate].
  cbn [segment_step] in One.
  destruct (table_step E ctx st) as [[j a]|] eqn:Step; [|discriminate].
  injection One as <- <-. apply IH. pose proof (member_step _ _ _ _ _ _ Step Hist) as Next.
  unfold deliver. destruct (receive E w a) as [[t p]|] eqn:Done; [|exact Next].
  exact (release_to _ _ _ _ _ _ Done Next).
Qed.

Local Abbreviation resumed K k g reply :=
  (match reply with Some ex => TUnwound ex K g | None => TRunning k K g end).
Definition supplied_at s es rho b E w ctx c sigma h cmd K a rs u i :=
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
    as (Eq & Live & Names & i & init & pi & Begin & Env).
  subst n. split; [exact Names|]. exists i,init,pi. split; [exact Begin|]. split; [exact Env|].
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
      intros fs z W. exact (service _ _ _ W g (conj (S.A.Idle _) (fun _ Expired => Expired))).
    + destruct (NativeUnrComparatorArguments.returns_to_client _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ St Path)
        as (_ & _ & t & r & trace & End).
      exfalso. eapply (NativeUnrComparatorArguments.impossible _ _ _ _ _ _ _ _ Release _ _ _); [|exact End].
      cbn [tstep tperform]. now rewrite Drop.
Qed.
