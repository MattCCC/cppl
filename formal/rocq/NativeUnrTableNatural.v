(* A lookup by a bound variable of an Expression borrows the actual
   place of the key, including projections into the current row. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeCxxSyntax NativeCxxSemantics NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrCalls NativeUnrBufferMachine NativeUnrKernelMembers
  NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableSites NativeUnrTableStored
  NativeUnrChoices NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrSpecialSource NativeUnrTableCallbacks
  NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialCode NativeUnrTableRead.
From CppL Require NativeUnrBufferJoin NativeUnrSource NativeKernelCells.
From CppL Require NativeUnrRun NativeUnrMarks NativeUnrBufferHost NativeUnrBufferSource NativeUnrBufferEndpoint.
From CppL Require Import NativeUnrTableCompared NativeUnrTableQueries NativeUnrTablePathFind.
From CppL Require NativeUnrTableInsert NativeCxxLogic NativeUnrTableDispatch NativeUnrTableStack.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation running := NativeUnrBufferHost.PRunning.
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,running cmd K own h)) : NativeUnrBufferEndpoint.point).

Lemma dispatch_natural : forall E sigma T rs p cq A B op j g key k K own entry M c t,
  i_order T = None -> i_key T = RInt (KU 32) ->
  List.length rs = List.length (cells t) -> map_at T rs g (State M c) p ->
  view NativeUnrBufferSource.kernel_anatomy own entry = State M c ->
  dispatch_site (Site p cq A B op j)
    (E,(sigma,running (Invoke 135 [RLoc p; RLoc key] k) K own entry)) =
    Some (waiting_key p cq g t A key k K own entry,
      TRunning (TCall false T 135 [HLoc (Slot (at_cell cq)); HLoc (Auto key)] TReturn) []
        (HStore (State [] c) (State M c) B op j)).
Proof.
  intros * Order TypeKey Size Mp View.
  pose proof (map_fetch _ _ _ _ _ Mp) as Read. destruct Mp as (w & CellAt & _).
  destruct T as [kt vt ord]. cbn [i_order i_key] in Order,TypeKey. subst ord kt.
  unfold dispatch_site. cbn [snd]. rewrite View, CellAt, Read.
  cbn [map_value i_order i_key i_value receiver]. rewrite NativeKernelCells.same_place_refl, Size.
  unfold borrow_args. cbn [NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held]. rewrite View. reflexivity.
Qed.

Lemma scheduled_natural : forall i u sigma T t keys p g M c q v z hit,
  i_order T = None -> i_key T = RInt (KU 32) ->
  indexed t keys -> fits_index v -> stands keys v z hit ->
  map_at T (rows t) g (State M c) p -> fetch M q = Some (V_index v) ->
  carries i u sigma (Running (run_entry 135 [RLoc p; RLoc q]) [] (State M c)) []
    (sigma,Stopped (NativeUnrTableStack.returned (State M c) (found_at t g p (Normal (z,hit))))).
Proof.
  intros * Order TypeKey Keys Fits Rank Mp Read.
  set (last := (sigma,Stopped (NativeUnrTableStack.returned (State M c) (found_at t g p (Normal (z,hit)))))).
  pose proof (NativeUnrTableDispatch.find_entry (RLoc q)) as Entry.
  rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ Entry)).
  unfold NativeUnrSource.table_program. rewrite Entry, Pos.eqb_refl.
  change (carries i u sigma
     (Running (NativeUnrSource.map_method kernel_layout (NativeCxxSemantics.functors kernel_tables)
               "find" (RLoc p) [RLoc q] Return) [] (State M c)) [] last).
  unfold NativeUnrSource.map_method. cbn [located]. unfold NativeUnrSource.by_order,sequel at 1.
  eapply scheduled_map; [exact Mp|]. cbv beta iota. rewrite Order.
  change (carries i u sigma
    (Running (obtain (RLoc q) (fun key => map_find kernel_layout natural_order p key Return))
      [] (State M c)) [] last).
  eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|].
  { cbn [obtain load sequel NativeUnrMachine.step NativeUnrMachine.perform memory]. rewrite Read.
    reflexivity. }
  change (carries i u sigma
    (Running (map_find kernel_layout natural_order p (V_index v) Return) [] (State M c)) [] last).
  unfold map_find,sequel at 1. eapply scheduled_map; [exact Mp|]. cbv beta iota.
  rewrite TypeKey, (coerce_int _ _ (index_kind _ Fits)).
  cbv beta iota delta [given NativeUnrLibrary.done sequel].
  rewrite (position_stands _ _ _ _ _ 0 Keys Rank), NativeUnrTableInsert.rows_cells.
  exact (scheduled_lookup_finish i u sigma T (rows t) g t p M c (Normal (z,hit)) Mp).
Qed.

Theorem natural_segment : forall i u sigma T g p M c q v t keys cq gq A B m op j k K own h,
  let s := Site p cq A (State B m) op j in
  let cmd := Invoke 135 [RLoc p; RLoc q] k in
  let start := (sigma,Running cmd K (State M c)) in
  i_order T = None -> i_key T = RInt (KU 32) ->
  table_in B cq gq t -> keyed_by t keys -> NativeCxxLogic.below m B ->
  NativeCxxLogic.below c M -> map_at T (rows t) g (State M c) p ->
  fetch M q = Some (V_index v) -> fits_index v ->
  NativeUnrBufferEndpoint.client_at i (at_host i sigma own h cmd K) start ->
  exists z hit fs es,
    let r := found_at t g p (Normal (z,hit)) in
    let finish := (sigma,ends k K (State M c) r) in
    let after := response_point (actual i) sigma own (at_clock h c) k K r 0 in
    stands keys v z hit /\
    walk segment event segment_step (AtSite s (at_host i sigma own h cmd K)) fs (AtClient s after) /\
    Forall defined fs /\ requests fs = [] /\ requests es = [] /\
    through_call i start (table_reply i u) es finish /\
    NativeUnrBufferEndpoint.client_at i after finish.
Proof.
  intros * Order Key Table Keys Small Low Map Read Fits At.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & View & _).
  set (init := HStore (State [] c) (State M c) (State B m) op j).
  assert (Nt : natural_table T init cq gq t keys) by
    exact (conj Order (conj Key (conj Table (conj Keys Small)))).
  assert (Ix : index_at init (Auto q) v) by
    exact (conj (NativeCxxLogic.fetch_root _ _ _ _ Read Low) (conj eq_refl (conj Fits Read))).
  assert (Found : NativeUnrTableLogic.reach (actual i) kernel_special
    (TRunning (TCall false T 135 [HLoc (Slot (at_cell cq)); HLoc (Auto q)] TReturn) [] init)
    (fun ns y => ns = [] /\ exists h' z f, aged init h' /\
      stands keys v z (match f with Some _ => true | None => false end) /\
      (forall a, f = Some a -> nth_error (cells t) z = Some a) /\
      y = lands TReturn [] h' (Normal (HVal (NativeUnrTableTree.iterator f))))).
  { eapply table_called; [reflexivity|apply enters_135|
      exact (find_natural (actual i) T init cq gq t keys (Auto q) v Nt Ix)|].
    intros ns h' r (-> & Age & z & f & Rank & Here & ->). apply NativeUnrTableLogic.reach_here.
    split; [reflexivity|]. exists h',z,f. exact (conj Age (conj Rank (conj Here eq_refl))). }
  destruct Found as (fs & ns & y & Steps & Defined & -> & full & z & f & Age & Rank & Here & ->).
  destruct (aged_inv _ _ _ _ _ _ _ Age) as (n & _ & ->).
  set (hit := match f with Some _ => true | None => false end) in *.
  set (r := found_at t g p (Normal (z,hit))).
  assert (Same : ends_alike t (stamped g p) (Normal (HVal (NativeUnrTableTree.iterator f))) r).
  { unfold r,hit. destruct f as [a|]; cbn [ends_alike found_at location].
    - rewrite <- (Here a eq_refl). apply HandedIterator. apply Nat.lt_le_incl, nth_error_Some.
      rewrite (Here a eq_refl). discriminate.
    - rewrite <- (proj2 (nth_error_None (cells t) (List.length (cells t))) (le_n _)).
      apply HandedIterator, le_n. }
  destruct (scheduled_natural i u sigma T t keys p g M c q v z hit Order Key (proj1 Keys) Fits Rank Map Read)
    as (es & Run & Cost).
  destruct (scheduled_invocation i u sigma 135 [RLoc p; RLoc q] (State M c) es sigma (State M c) r Run k K)
    as [Through Restore].
  exists z,hit,(fs ++ [exit_event (Normal (HVal (NativeUnrTableTree.iterator f)))]),(Action Control :: es).
  split; [exact Rank|]. split.
  - eapply member_complete.
    + exact (dispatch_natural (actual i) sigma T (rows t) p cq A (State B m) op j g q k K own h M c t Order Key (NativeUnrTableInsert.rows_cells t) Map View).
    + exact (context_key _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Table View).
    + exact (runs_table_text _ _ _ _ _ Steps _ c sigma).
    + eapply receive_key; [exact Table|exact Same|].
      intros w E. destruct hit; injection E as <-; eexists; reflexivity.
  - split; [apply Forall_app; split; [exact Defined|constructor; [exact I|constructor]]|].
    split.
    + exact (eq_trans (exit_requests fs (Normal (HVal (NativeUnrTableTree.iterator f))) 0)
        (truns_questions _ _ _ _ _ _ Steps)).
    + split; [exact Cost|]. split; [exact Through|].
      exact (read_back _ _ _ _ _ _ _ _ _ _ _ _ _ At (le_n c) Restore).
Qed.
