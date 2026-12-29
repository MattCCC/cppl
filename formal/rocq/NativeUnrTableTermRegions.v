From Stdlib Require Import List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeCxxLogic NativeCxxHeapLogic NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeOrderedTable NativeKernelOrderedTable NativeKernelOrderedTableRotate
  NativeKernelOrderedTableHeights NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrKernelMembers NativeUnrAdaptive NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks
  NativeUnrTableTree NativeUnrTableMembers NativeUnrTableSites NativeUnrTableStored NativeUnrTableAgreement
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAllocation
  NativeUnrTableDonors NativeUnrTableAddressPath NativeUnrTableNaturalInsert.
From CppL Require NativeCxxMaps NativeUnrBufferSource.
From CppL Require NativeCxxFrames NativeUnrTableEnds.

From CppL Require Import NativeUnrTableReclamation NativeUnrTableOwnership NativeUnrTableOrigin NativeUnrTableRegionUpdate
  NativeUnrTableReceivers NativeUnrScope NativeUnrEveryPlatform NativeUnrPlatforms NativeUnrTableAlive.
From CppL Require Import NativeUnrTableLogic NativeUnrTableCode NativeUnrTableSource NativeUnrTableDispatch
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableSubtractCalls NativeUnrTableExecution.
From CppL Require NativeUnrTableRecorded NativeUnrTableBirth NativeUnrTableValues.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module C := NativeCxxLogic.
Module D := NativeUnrTableEnds.
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation store R := (memory (space R)).
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Lemma driver_store : forall s p es t q w x,
  walk segment event segment_step (AtSite s p) es (AtClient t q) ->
  dispatch_site s p = Some (w,x) ->
  forall full r, (forall ctx e y c, context_at s w = Some ctx ->
    tstep (fst p) kernel_special x = Some (e,y) -> NativeUnrTableQuestions.table_clock y = Some c ->
    exists fs f pi, walk cursor event (table_step (fst p) ctx)
      (InTable c (fst (snd p)) x) fs (InTable f pi (lands TReturn [] full r))) ->
  node_store t = blocks full /\ receiver t = object w /\ slot t = header w.
Proof.
  intros * Run Send full r Path.
  destruct (member_returns _ _ _ _ _ Run)
    as (_ & _ & w' & x' & e & y & ctx & c & tail & d & tau & z & Sent & First & Ctx & Clock & _ & Done & Back).
  rewrite Send in Sent. injection Sent as <- <-.
  destruct (Path ctx e y c Ctx First Clock) as (fs & f & pi & All).
  assert (Kick : walk cursor event (table_step (fst p) ctx)
    (InTable c (fst (snd p)) x) (e :: tail) (InTable d tau z)).
  { eapply Move; [cbn [table_step]; rewrite First;reflexivity|exact Done]. }
  assert (Stop : table_step (fst p) ctx (InTable d tau z) = None).
  { destruct z as [| |[| | |]];try discriminate;reflexivity. }
  assert (End : walk cursor event (table_step (fst p) ctx)
    (InTable f pi (lands TReturn [] full r)) [exit_event r]
    (InTable f pi (exit_state full r))).
  { eapply Move;[cbn [table_step]; rewrite exit_step;reflexivity|constructor]. }
  destruct (NativeUnrTableRecorded.one_finish _ _ _ _ _ Kick Stop _ _
    (runs_join _ _ _ _ _ _ _ All End) ltac:(destruct r;reflexivity)) as [_ Eq].
  injection Eq as _ _ ->. destruct r;cbn [exit_state receive_site] in Back;
    unfold resume_site in Back;
    match type of Back with context [read_end ?u ?b ?res] =>
      destruct (read_end u b res) as [[[held result] width]|];[|discriminate] end;
    injection Back as <- _;destruct (suspended_locals w);repeat split.
Qed.

Lemma member_store : forall s p es t q w x,
  walk segment event segment_step (AtSite s p) es (AtClient t q) ->
  dispatch_site s p = Some (w,x) ->
  forall fs ns full r, truns (fst p) kernel_special x fs ns (lands TReturn [] full r) ->
  node_store t = blocks full /\ receiver t = object w /\ slot t = header w.
Proof.
  intros * Run Send fs ns full r Path.
  apply (driver_store _ _ _ _ _ _ _ Run Send full r). intros ctx e y c _ _ _.
  exists fs,c,(fst (snd p)).
  exact (runs_table_text _ _ _ _ _ Path ctx _ _).
Qed.

Lemma cache_rows : forall R p q tag t,
  owned_heap R -> addresses R p = Some q -> table_in (store R) q tag t ->
  ordinary p \/ exists ts, Forall2 (D.nested (store R)) (rows t) ts.
Proof.
  intros R p q tag t (regions & Layout & _) Addr Table.
  unfold ordinary. destruct (same_place p (field (root p) F_values_)) eqn:Test;
    [right|now left].
  destruct (located _ _ _ _ _ Addr Layout) as (l & cs & Same & _ & g & t' & Before & How).
  assert (Val : same_place l (field (root l) F_values_) = true).
  { rewrite (same_root _ _ Same). apply NativeCxxFrames.same_place_paths.
    - exact (eq_trans (same_root _ _ Same) (same_root _ _ Test)).
    - exact (eq_trans (place_paths _ _ Same) (place_paths _ _ Test)). }
  rewrite Val in How. destruct How as (ts & Nested & _).
  pose proof (read_table_exact _ _ _ _ Table) as Read.
  rewrite (read_table_exact _ _ _ _ Before) in Read. injection Read as Eq. subst t'.
  now exists ts.
Qed.

Lemma indexed_ordinary : forall R p q tag t keys,
  owned_heap R -> addresses R p = Some q -> table_in (store R) q tag t ->
  indexed t keys -> cells t <> [] -> ordinary p.
Proof.
  intros R p q tag t keys Owned Addr Table Keys Nonempty.
  destruct (cache_rows _ _ _ _ _ Owned Addr Table) as [Plain|(ts & Nested)];[exact Plain|].
  pose proof (indexed_length _ _ Keys) as Len. unfold indexed in Keys.
  destruct keys as [|k ks].
  - destruct (cells t);[contradiction|discriminate].
  - destruct (rows t) as [|x xs] eqn:Rows;[discriminate|].
    inversion Nested as [|x' te xs' rest Pair Tail];subst.
    destruct Pair as [(w & sign & u & Key) _].
    cbn [map] in Keys. rewrite Key in Keys. discriminate.
Qed.

Lemma term_regions : forall E h cq g t keys ix q (erase : bool) R p,
  let code := if erase then code_139 false T_terms (kernel_ops false T_terms) (Slot (at_cell cq)) (Auto q)
              else code_138 false T_terms (kernel_ops false T_terms) (Slot (at_cell cq)) (Auto q) in
  owned_heap R -> blocks h = space R -> addresses R p = Some cq -> (erase = false \/ cells t <> [] -> ordinary p) ->
  natural_table T_terms h cq g t keys -> index_at h (Auto q) ix ->
  (erase = true -> rows_inert E t) ->
  twp E kernel_table code h (fun _ full _ => forall s,
    memory (node_store s) = memory (blocks full) -> ordinary_update R s cq).
Proof.
  intros * Owned Initial Addr Plain Table Key Inert.
  destruct erase.
  - eapply NativeUnrTableValues.twp_mono;
      [exact (erase_natural E T_terms h cq g t keys (Auto q) ix Table Key (Inert eq_refl))|].
    intros ns full physical (_ & _ & _ & _ & _ & _ & _ & j & Result) s After.
    destruct Result as [(_ & _ & Same)|(a & t' & _ & At & _ & (_ & _ & New & _) & _ & Cells & _ & Touch)].
    + apply unchanged_ordinary;[exact Owned|]. now rewrite After,Same,Initial.
    + destruct Table as (_ & _ & Before & _ & Low). rewrite Initial in Low,Before,Touch.
      rewrite <- After in New,Touch.
      assert (Used : cells t <> []) by (intro Nil;rewrite Nil in At;destruct j;discriminate).
      apply (ordinary_saved _ _ _ _ _ _ _ _ Owned Low Addr (Plain (or_intror Used)) Before New).
      * intros x Here. left. apply (Permutation_in _ Cells). now right.
      * intros x _ Away. exact (Touch x Away).
  - eapply NativeUnrTableValues.twp_mono;
      [exact (subscript_blank E T_terms h cq g t keys (Auto q) ix (V_wide 0) Table Key eq_refl)|].
    intros ns full physical Put s After.
    exact (natural_put _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Owned Initial Addr (Plain (or_introl eq_refl)) Table Put After).
Qed.

Theorem term_return : forall i R sigma own h k K M c cq gq t keys g p q ix erase s es after back,
  let stored := HStore (State [] c) (State M c) (space R) (calls R) (claims R) in
  let cmd := Invoke (term_id erase) [RLoc p;RLoc q] k in
  let y := (allocator (environment i),(sigma,H.PRunning cmd K own h)) in
  let d := (sigma,Running cmd K (State M c)) in
  owned_heap R -> addresses R p = Some cq -> (erase = false \/ cells t <> [] -> ordinary p) ->
  natural_table T_terms stored cq gq t keys -> map_at T_terms (rows t) g (State M c) p ->
  fetch M q = Some (V_index ix) -> fits_index ix -> (erase = true -> rows_inert (allocator (environment i)) t) ->
  B.observes i y d -> locate R y = Some s ->
  walk segment event segment_step (AtSite s y) es (AtClient after back) ->
  ordinary_update R after (slot after) /\ receiver after = p /\ slot after = cq.
Proof.
  intros * Own Addr Plain Table Map Got Fit Inert View Found Run.
  assert (Client : B.client_at i y d).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Client) as Low.
  assert (Same : view NativeUnrBufferSource.kernel_anatomy own h = State M c).
  { destruct Client as [[_ See] _]. cbn [y d snd] in See. inversion See. reflexivity. }
  assert (Target : target (memory (view NativeUnrBufferSource.kernel_anatomy own h)) (term_id erase) [RLoc p;RLoc q] = Some p).
  { destruct erase;reflexivity. }
  pose proof (located_at _ _ _ _ _ _ _ _ _ _ _ _ Target Addr Found) as Site.
  rewrite Site in Run.
  pose proof (dispatch_term (allocator (environment i)) sigma (term_id erase) p cq (local_store s)
    (space R) (calls R) (claims R) g q k K own h M c t
    ltac:(destruct erase;[right|left];reflexivity) Map Same) as Send.
  assert (Key : index_at stored (Auto q) ix).
  { split;[exact (C.fetch_root _ _ _ _ Got Low)|]. split;[reflexivity|]. exact (conj Fit Got). }
  pose proof (term_regions (allocator (environment i)) stored cq gq t keys ix q erase R p
    Own eq_refl Addr Plain Table Key Inert) as Body.
  set (Q := fun (_ : list note) (full : hstore) (_ : ending hrv) => forall t,
    memory (node_store t) = memory (blocks full) -> ordinary_update R t cq).
  unshelve epose proof (table_called (allocator (environment i)) false T_terms (term_id erase)
    [HLoc (Slot (at_cell cq)); HLoc (Auto q)] _ stored Q TReturn []
    (fun ns z => exists full physical, z = lands TReturn [] full physical /\ Q ns full physical)
    ltac:(destruct erase;reflexivity) _ Body) as Real.
  1: { destruct erase;[apply enters_139|apply enters_138]. }
  specialize (Real ltac:(intros ns full physical Done;apply reach_here;rewrite app_nil_r;
    exists full,physical;split;[reflexivity|exact Done])).
  destruct Real as (fs & ns & z & Steps & _ & full & physical & -> & Paid).
  destruct (member_store _ _ _ _ _ _ _ Run Send _ _ _ _ Steps) as (Heap & Obj & Header).
  rewrite Header. exact (conj (Paid _ (f_equal memory Heap)) (conj Obj eq_refl)).
Qed.

Definition putting cmd :=
  match cmd with
  | Invoke 136%positive _ _ | Invoke 137%positive _ _ => true
  | _ => false end.

Definition insertion_returns := forall i sigma, ready i ->
  forall pi pre u v tau own h K cmd s es t q,
  let R := fst u in let p := at_host i tau own h cmd K in
  let state := src own h in let d := (tau,Running cmd K state) in
  runs (initial i sigma) pre (u,v) -> calling v = Some p ->
  past_to i sigma pi d -> B.observes i p d ->
  linked R (memory state) (next state) (memory (space R)) cmd ->
  putting cmd = true -> locate R p = Some s ->
  body (AtSite s p) es (AtClient t q) ->
  owned_heap R -> owned_heap (save R t).

Lemma terms_or_insert : forall i R tau own h K M c cmd s es after back,
  let p := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (State M c)) in
  B.observes i p d -> C.below (next (space R)) (store R) ->
  linked R M c (store R) cmd -> mutates cmd = true -> putting cmd = false ->
  locate R p = Some s -> body (AtSite s p) es (AtClient after back) ->
  owned_heap R -> ordinary_update R after (slot after).
Proof.
  intros * View Small Link Changed Other Found Run Owned.
  unfold p,d in *. clear p d.
  destruct Link as
    [T rs g p id t slot tag k Addr Id
    |T rs g p id t slot tag k x index Addr Id
    | | |T slot tag t keys g p q ix id args raw x k Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    | | | |slot tag t keys g p q ix seq k Addr Tabled Keys Map Object Got Fit Rows
    |slot tag t keys g seq a env q scale kind cur ret v y acc p scope cont Addr Tabled Keys Map Rows Tab Bind Std Apart Got Fit Scaled FitY
    |slot tag t keys g seq a env donor kind cur ret v y p q cont Addr Tabled Keys Map Rows Apart Pair Fit FitY];
    try discriminate Changed;try discriminate Other.
  - destruct Id as [-> | [-> | ->]];discriminate.
  - destruct Id as [-> | [-> | ->]];discriminate.
  - destruct Args;discriminate Other.
  - assert (Plain : true = false \/ cells t <> [] -> ordinary p).
    { intros [Bad|Used];[discriminate|].
      exact (indexed_ordinary _ _ _ _ _ _ Owned Addr Tabled (proj1 Keys) Used). }
    exact (proj1 (term_return i R tau own h k K M c slot tag t keys g p q ix true s es after back
      Owned Addr Plain (conj eq_refl (conj eq_refl (conj Tabled (conj Keys Small)))) Map Got Fit
      (fun _ => terms_inert _ _ _ Rows) View Found Run)).
  - exact (proj1 (term_return i R tau own h cont K M c slot tag t keys g p q v false s es after back
      Owned Addr (fun _ => ltac:(unfold ordinary,same_place;apply andb_false_r)) (conj eq_refl (conj eq_refl (conj Tabled (conj Keys Small))))
      Map Got Fit ltac:(discriminate) View Found Run)).
  - pose proof (C.fetch_member _ _ F_first _ (V_index v) Pair eq_refl) as Key.
    exact (proj1 (term_return i R tau own h cont K M c slot tag t keys g p q v false s es after back
      Owned Addr (fun _ => terms_not_values (at_cell a)) (conj eq_refl (conj eq_refl (conj Tabled (conj Keys Small))))
      Map Key Fit ltac:(discriminate) View Found Run)).
Qed.

Theorem changes_from_puts : insertion_returns -> changed_returns.
Proof.
  intros Inserts i sigma Ready pi pre u v tau own h K cmd s es t q R p state d
    Run Call Past View Link Change Found Path Owned.
  destruct (putting cmd) eqn:Put.
  - exact (Inserts _ _ Ready _ _ _ _ _ _ _ _ _ _ _ _ _ Run Call Past View Link Put Found Path Owned).
  - destruct state as [M c]. exact (proj1 (proj1 (terms_or_insert _ _ _ _ _ _ _ _ _ _ _ _ _ View
      (proj2 (numbered_run _ _ _ _ _ Run)) Link Change Put Found Path Owned))).
Qed.

Theorem from_insertions : owned_receivers -> insertion_returns -> written_refs -> m7 host.
Proof.
  intros Inputs Put. exact (from_updates Inputs (changes_from_puts Put)).
Qed.
