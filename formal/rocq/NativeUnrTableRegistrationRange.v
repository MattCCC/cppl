(* Range-for in Builder::scaled over the coefficient just inserted.
   The table, iterator and fresh result occupy one private heap. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSyntax NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState
  NativeKernelInterface NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrBufferMachine
  NativeUnrTableStored NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableRead
  NativeUnrTableCompared NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCode
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableBuilder
  NativeUnrTableRegistrationFlow NativeUnrTablePickedHost
  NativeUnrPlatforms NativeUnrTablePickedPolicy NativeUnrEveryPlatform NativeUnrHost.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeUnrKernelMembers NativeUnrTableSites NativeUnrTableMembers
  NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure.
From CppL Require Import NativeUnrTableRegistrationTerms.
From CppL Require Import NativeUnrTableRegistrationOwnership.
Import ListNotations.
Local Open Scope nat_scope.

Local Abbreviation actual_table := NativeUnrTableSites.natural_table.
Local Abbreviation term_need := ([Row (RInt (KU 32)) (RInt (KI 128))]).
Local Abbreviation local_cell a := (HLoc (Slot (at_cell a))).
Local Abbreviation item a := (NativeCxxValue.member (at_cell a) s_row).
Local Abbreviation low_blocks h := (NativeCxxLogic.below (next (blocks h)) (memory (blocks h))).
Local Abbreviation execute E := (reach E kernel_special).

(* A range of one. Keep the end iterator by value and materialize
   the current iterator for operator* and operator++. *)
Definition close_cursor cursor past k :=
  TCall false T_terms 125 [local_cell cursor] (fun _ =>
  TLoad (Slot (at_cell cursor)) (fun current =>
  TCall false T_terms 126 [HVal current;past] (fun test =>
  match test with
  | HVal (VInt KBool 1) => TLeave (TDrop cursor k)
  | _ => TStuck Control
  end))).

Definition close_range out cursor past :=
  close_cursor cursor past (TReturn (local_cell out)).

Definition write_range out cursor past row product :=
  TCall false T_terms 137 [local_cell out;HLoc (Slot (NativeCxxValue.member row s_first));HLoc (Raw product)]
    (fun _ => close_range out cursor past).

Definition open_cursor q cleanup (k : nat -> hrv -> place -> tcommand) :=
  TCall false T_terms 133 [local_cell q] (fun first =>
  TCall false T_terms 134 [local_cell q] (fun past =>
  match first with
  | HVal it => TPlace it (fun cursor =>
      TEnter (TCleanup (TDrop cursor cleanup))
      (TCall false T_terms 126 [first;past] (fun test =>
       match test with
       | HVal (VInt KBool 0) => TCall false T_terms 123 [local_cell cursor] (fun r =>
           match r with
           | HLoc (Slot row) => TLoad (Slot row) (fun _ => k cursor past row)
           | _ => TStuck Access
           end)
       | _ => TStuck Control
       end)))
  | _ => TStuck Access
  end)).

Definition read_range q product :=
  TPlace (table_object Leaf) (fun out => open_cursor q (TDrop out TResume)
    (fun cursor past row => write_range out cursor past row product)).

Local Abbreviation pending out ci := [TCleanup (TDrop ci (TDrop out TResume))].
Local Abbreviation ahead h := (placed (table_object Leaf) h).
Local Abbreviation prepared a h := (placed (NativeUnrTableTree.iterator (Some a)) (ahead h)).

Lemma kept_terms : forall h h' q t keys, actual_table T_terms h q 0 t keys ->
  (forall c, In c (q :: cells t) -> lookup c (memory (blocks h')) = lookup c (memory (blocks h))) ->
  low_blocks h' ->
  actual_table T_terms h' q 0 t keys.
Proof.
  intros * (Natural & Ty & (Header & Nodes & Apart & Heights & Balance) & Keys & _) Same Low.
  split; [exact Natural|]. split; [exact Ty|]. split; [|exact (conj Keys Low)].
  split; [rewrite (Same _ (or_introl eq_refl)); exact Header|]. split.
  - eapply nodes_in_frame; [|exact Nodes]. intros. apply Same; now right.
  - exact (conj Apart (conj Heights Balance)).
Qed.

Lemma earlier_terms : forall h h' q t keys, actual_table T_terms h q 0 t keys ->
  (forall c, c < next (blocks h) -> lookup c (memory (blocks h')) = lookup c (memory (blocks h))) ->
  low_blocks h' ->
  actual_table T_terms h' q 0 t keys.
Proof.
  intros * Old Same Low. apply (kept_terms _ _ _ _ _ Old); [|exact Low].
  destruct Old as (_ & _ & (Get & Nodes & _) & _ & Below).
  intros c [<-|In]. now apply Same, (Below _ _ Get).
  destruct (NativeKernelOrderedTableRotate.nodes_in_cells _ _ _ _ Nodes In) as [v Read]. now apply Same, (Below _ _ Read).
Qed.

Lemma place_terms : forall v h q t keys,
  actual_table T_terms h q 0 t keys -> actual_table T_terms (placed v h) q 0 t keys.
Proof.
  intros * Old. eapply earlier_terms; [exact Old| |].
  - intros c Lt. exact (NativeCxxHeapLogic.lookup_cons_ne _ _ _ _ (Nat.lt_neq _ _ Lt)).
  - apply NativeCxxLogic.below_cons.
    + eapply NativeCxxLogic.below_later; [exact (proj2 (proj2 (proj2 (proj2 Old))))|apply Nat.le_succ_diag_r].
    + apply Nat.lt_succ_diag_r.
Qed.

Lemma empty_terms : forall h, low_blocks h ->
  actual_table T_terms (ahead h) (next (blocks h)) 0 Leaf [].
Proof.
  intros h Low. destruct (divisions_header h Low) as [Table Below].
  split; [reflexivity|]. split; [reflexivity|]. split; [exact Table|].
  split; [|exact Below]. unfold NativeUnrTableSites.keyed_by. repeat constructor.
Qed.

Lemma cursor_row : forall h q t a ix z,
  actual_table T_terms h q 0 t [ix] -> cells t = [a] -> rows t = [(V_index ix,V_wide z)] ->
  fetch (memory (blocks h)) (item a) = Some (VPair (V_index ix) (V_wide z)) /\
  spot_fetch h (key_spot a) = Some (V_index ix) /\ a < next (blocks h).
Proof.
  intros * (_ & _ & (_ & Nodes & _) & _ & Low) Cells Rows.
  destruct (node_row _ _ _ 0 a Nodes ltac:(now rewrite Cells))
    as (g & [k v] & At & Read & x & y & l & r & p & ht & Get & Eq).
  rewrite Rows in At. injection At as <- <-. injection Eq as <- <-.
  split; [exact Read|]. split; [|exact (Low _ _ Get)].
  unfold key_spot. cbn [spot_fetch]. unfold fetch. cbn [member root at_cell].
  rewrite Get. reflexivity.
Qed.

Lemma read_terms : forall h q t a ix,
  actual_table T_terms h q 0 t [ix] -> cells t = [a] -> rows t = [(V_index ix,V_wide 1)] ->
  fetch (memory (blocks h)) (item a) = Some (VPair (V_index ix) (V_wide 1)) /\
  spot_fetch h (key_spot a) = Some (V_index ix) /\ a < next (blocks h).
Proof. intros. eapply cursor_row; eassumption. Qed.

Lemma cursor_prefix : forall E h q t a ix z cleanup k,
  let ci := next (blocks h) in
  let call := k ci (HVal (NativeUnrTableTree.iterator None)) (item a) in
  actual_table T_terms h q 0 t [ix] -> cells t = [a] -> rows t = [(V_index ix,V_wide z)] ->
  exists events ready,
    truns E kernel_special (TRunning (open_cursor q cleanup k) [] h) events []
      (TRunning call [TCleanup (TDrop ci cleanup)] ready) /\
    aged (placed (NativeUnrTableTree.iterator (Some a)) h) ready.
Proof.
  intros E [C [A n] [B m] op j] q t a ix z cleanup k ci call Table Cells Rows.
  set (h := HStore C (State A n) (State B m) op j) in *.
  set (Q := fun ns y => ns = @nil note /\ exists ready, y = TRunning call [TCleanup (TDrop ci cleanup)] ready /\
    aged (placed (NativeUnrTableTree.iterator (Some a)) h) ready).
  assert (Go : execute E (TRunning (open_cursor q cleanup k) [] h) Q).
  { unfold open_cursor.
    pose proof Table as (_ & _ & (Header & Nodes & _) & _).
    eapply table_called; [reflexivity|apply enters_133|
      exact (begin_does E false T_terms C A n B m op j q 0 t Header Nodes)|].
    intros ns h1 r (-> & Age1 & ->).
    destruct (aged_inv _ _ _ _ _ _ _ Age1) as (n1 & L1 & ->).
    rewrite leftmost_first, Cells.
    eapply table_called; [reflexivity|apply enters_134|
      exact (end_does E false T_terms C A n1 _ op j _)|].
    intros ns h2 r (-> & Age & ->).
    destruct (aged_inv _ _ _ _ _ _ _ Age) as (n2 & L2 & ->).
    apply reach_place. apply reach_enter.
    set (u := HStore C (State A n2) (blocks (placed (NativeUnrTableTree.iterator (Some a)) h)) op j).
    assert (Ready : actual_table T_terms u q 0 t [ix]).
    { exact (place_terms _ _ _ _ _ Table). }
    destruct (cursor_row u q t a ix z Ready Cells Rows) as (Row & Key & Earlier).
    eapply table_called; [reflexivity|apply enters_126|eapply (equal_does E false T_terms u (Some a) None)|].
    - intros x Eq. injection Eq as <-. destruct Ready as (_ & _ & (_ & All & _) & _).
      apply (NativeKernelOrderedTableRotate.nodes_in_cells _ _ _ _ All). rewrite Cells. now left.
    - intros b Bad. discriminate.
    - intros ns h3 r (-> & -> & ->).
      eapply table_called; [reflexivity|apply enters_123|
        exact (deref_does E false T_terms u ci 0 a (NativeCxxHeapLogic.lookup_cons_eq _ _ _))|].
      intros ns h4 r (-> & -> & ->).
      eapply reach_load; [exact Row|reflexivity|].
      apply reach_here. split; [reflexivity|]. exists u. split; [reflexivity|].
      exact (aged_store C A n _ op j n2 (Nat.le_trans _ _ _ L1 L2)). }
  destruct Go as (events & ns & y & Walk & _ & -> & ready & -> & Age).
  exists events,ready. exact (conj Walk Age).
Qed.

(* Stop after binding the row. The client's checked multiply runs
   before emplace and the product is passed to the latter by reference. *)
Lemma range_prefix : forall E h q t a ix product,
  let out := next (blocks h) in
  let ci := S out in
  let call := write_range out ci (HVal (NativeUnrTableTree.iterator None)) (item a) product in
  actual_table T_terms h q 0 t [ix] -> cells t = [a] -> rows t = [(V_index ix,V_wide 1)] ->
  exists events ready,
    truns E kernel_special (TRunning (read_range q product) [] h) events []
      (TRunning call (pending out ci) ready) /\
    aged (prepared a h) ready.
Proof.
  intros * Table Cells Rows.
  destruct (cursor_prefix E (ahead h) q t a ix 1 (TDrop out TResume)
      (fun cursor past row => write_range out cursor past row product)
      (place_terms _ _ _ _ _ Table) Cells Rows) as (es & ready & Walk & Age).
  exists (Action Construct :: es),ready. split; [|exact Age].
  exact (TNext E kernel_special (TRunning (read_range q product) [] h) _ _ es [] _ eq_refl Walk).
Qed.

Definition shed c h :=
  HStore (client h) (autos h)
    (State (NativeCxxHeapLogic.drop c (memory (blocks h))) (next (blocks h))) (operation h) (asked h).

Lemma drop_at : forall c h v, lookup c (memory (blocks h)) = Some v ->
  NativeUnrTableMachine.dropped c h = Some (shed c h).
Proof.
  intros * Get. unfold NativeUnrTableMachine.dropped.
  now rewrite (NativeCxxHeapLogic.remove_cell_drop _ _ _ Get).
Qed.

Lemma shed_terms : forall h c q t keys, actual_table T_terms h q 0 t keys ->
  ~ In c (q :: cells t) -> actual_table T_terms (shed c h) q 0 t keys.
Proof.
  intros * Old Apart. eapply kept_terms; [exact Old| |].
  - intros b In. apply NativeCxxHeapLogic.lookup_drop_other. intros ->. contradiction.
  - apply NativeKernelOrderedTableRemovePure.below_dropped. exact (proj2 (proj2 (proj2 (proj2 Old)))).
Qed.

Lemma shed_updated : forall m c M, NativeCxxHeapLogic.drop m (update m c M) = NativeCxxHeapLogic.drop m M.
Proof.
  intros m c M. induction M as [|[a cl] M IH]; [reflexivity|].
  cbn [NativeCxxHeapLogic.drop update]. destruct (Nat.eqb m a) eqn:E;
    cbn [NativeCxxHeapLogic.drop]; rewrite E; [reflexivity|now rewrite IH].
Qed.

Local Abbreviation past_end := (HVal (NativeUnrTableTree.iterator None)).
Local Abbreviation current c a h := (lookup c (memory (blocks h)) = Some (Cell 0 (NativeUnrTableTree.iterator (Some a)))).

Lemma close_one : forall E h q t a ix cleanup k ci R,
  actual_table T_terms h q 0 t [ix] -> cells t = [a] -> current ci a h ->
  (forall h', aged (shed ci h) h' ->
     execute E (TRunning k [] h') R) ->
  execute E (TRunning (close_cursor ci past_end k) [TCleanup (TDrop ci cleanup)] h) R.
Proof.
  intros E [C [A n] [B m] op j] q t a ix cleanup k ci R (_ & _ & (_ & Nodes & Apart & _) & _) Cells Get Finish.
  inversion Apart as [|x l N Dist]; subst x l.
  unfold close_cursor. eapply table_called; [reflexivity|apply enters_125|
    exact (next_does E false T_terms C A n B m op j ci 0 t 0 a Get Nodes Dist ltac:(now rewrite Cells))|].
  intros ns h1 r (-> & -> & n1 & Later & ->). rewrite Cells.
  pose proof (NativeCxxHeapLogic.lookup_update_same ci (Cell 0 (NativeUnrTableTree.iterator None)) B _ Get) as Cur.
  eapply reach_load; [exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ Cur)|reflexivity|].
  eapply table_called; [reflexivity|apply enters_126|apply (equal_does E false T_terms _ None None); discriminate|].
  intros ns h2 r (-> & -> & ->).
  apply reach_leave_cleanup. eapply reach_drop; [eapply drop_at; exact Cur|].
  apply Finish. unfold shed. cbn [memory next blocks client autos operation asked].
  rewrite shed_updated. exact (aged_store _ _ _ _ _ _ _ Later).
Qed.

Lemma range_next : forall E h q t a ix out ci R,
  actual_table T_terms h q 0 t [ix] -> cells t = [a] -> current ci a h ->
  (forall h', aged (shed ci h) h' ->
     execute E (TRunning (TReturn (local_cell out)) [] h') R) ->
  execute E (TRunning (close_range out ci past_end) (pending out ci) h) R.
Proof.
  intros * Table Cells Get Finish.
  exact (close_one _ _ _ _ _ _ _ _ _ _ Table Cells Get Finish).
Qed.

Lemma cursor_gone : forall M N n, NativeCxxLogic.below n M ->
  map fst N = S (S n) :: S n :: n :: map fst M ->
  lookup (S n) (NativeCxxHeapLogic.drop (S n) N) = None.
Proof.
  intros M [|[a g] [|[b d] [|[e k] N]]] n Low Shape; try discriminate.
  cbn [map fst] in Shape. injection Shape as -> -> -> Rest.
  cbn [NativeCxxHeapLogic.drop]. rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_r _)), Nat.eqb_refl.
  rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia.
  exact (NativeKernelOrderedTableRemovePure.absent_same _ _ _ _ Low Rest (Nat.le_succ_diag_r _)).
Qed.

(* On a thrown allocation the empty header ends too. On success
   the source table is intact and the new table has a disjoint row. *)
Definition range_result (E : platform) h q t ix s ns y :=
  let out := next (blocks h) in
  let ci := S out in
  let denied := serve E (next s) 0 term_need in
  ns = [Acquired (next s) term_need denied] /\
  exists final, client final = tick s /\
    actual_table T_terms final q 0 t [ix] /\
    lookup ci (memory (blocks final)) = None /\
    match denied with
    | Some e => y = TUnwound e [] final /\ memory (blocks final) = memory (blocks h) /\
                next (blocks final) = S ci
    | None =>
        y = TRunning (TReturn (local_cell out)) [] final /\
        next (blocks final) = S (S ci) /\
        exists u, actual_table T_terms final out 0 u [ix] /\
          rows u = [(V_index ix,V_wide (-1))] /\ cells u = [S ci] /\
          takes_row E (memory (blocks h)) out u ix final
    end.

Lemma range_refused : forall E h q t ix a s e h',
  let out := next (blocks h) in
  let ci := S out in
  let acq := Acquired (next s) term_need (Some e) in
  actual_table T_terms h q 0 t [ix] -> serve E (next s) 0 term_need = Some e ->
  client h' = tick s -> blocks h' = blocks (prepared a h) ->
  execute E (TUnwound e (pending out ci) h') (fun ms => range_result E h q t ix s (acq :: ms)).
Proof.
  intros * Old Serve Time Blocks.
  assert (Get : current ci a h') by (rewrite Blocks; exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)).
  set (final := shed out (shed ci h')).
  assert (Head : lookup out (memory (blocks (shed ci h'))) = Some (Cell 0 (table_object Leaf))).
  { cbn [shed memory blocks]. rewrite Blocks.
    rewrite NativeCxxHeapLogic.lookup_drop_other by (unfold ci; lia).
    cbn [next blocks placed memory]. rewrite NativeCxxHeapLogic.lookup_cons_ne by (cbn [next blocks placed]; unfold out; lia).
    apply NativeCxxHeapLogic.lookup_cons_eq. }
  assert (Same : blocks final = State (memory (blocks h)) (S ci)).
  { unfold final, shed. cbn [blocks memory next]. rewrite Blocks.
    cbn [placed next blocks memory NativeCxxHeapLogic.drop]. unfold ci,out.
    rewrite Nat.eqb_refl. cbn [NativeCxxHeapLogic.drop]. now rewrite Nat.eqb_refl. }
  apply reach_unwind_cleanup. eapply reach_drop; [exact (drop_at _ _ _ Get)|].
  eapply reach_drop; [exact (drop_at _ _ _ Head)|]. apply reach_resume. apply reach_here.
  unfold range_result. rewrite Serve. split; [reflexivity|]. exists final.
  split; [exact Time|].
  pose proof (proj2 (proj2 (proj2 (proj2 Old)))) as Low.
  split.
  - eapply earlier_terms; [exact Old|intros; now rewrite Same|].
    rewrite Same. cbn [next memory]. unfold ci, out. eapply NativeCxxLogic.below_later; [exact Low|lia].
  - rewrite Same. cbn [memory next]. repeat split.
    exact (NativeCxxHeapLogic.below_lookup _ _
      (NativeCxxLogic.below_later _ (S (next (blocks h))) _ Low (Nat.le_succ_diag_r _))).
Qed.

Lemma range_inserted : forall E h q t ix a s h' u,
  let out := next (blocks h) in
  let ci := S out in
  let acq := Acquired (next s) term_need None in
  actual_table T_terms h q 0 t [ix] -> cells t = [a] ->
  serve E (next s) 0 term_need = None ->
  client h' = tick s -> next (blocks h') = S (S ci) ->
  map fst (memory (blocks h')) = S ci :: map fst (memory (blocks (prepared a h))) ->
  NativeKernelOrderedTableRotate.touches [S ci;out] (memory (blocks (prepared a h))) (memory (blocks h')) ->
  actual_table T_terms h' out 0 u [ix] ->
  rows u = [(V_index ix,V_wide (-1))] -> cells u = [S ci] ->
  execute E (TRunning (close_range out ci past_end) (pending out ci) h')
    (fun ms => range_result E h q t ix s (acq :: ms)).
Proof.
  intros * Old Cells Serve Time Next Shape Touch New Rows Added.
  assert (Get : current ci a h').
  { rewrite Touch by (cbn [In]; unfold ci; lia). exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _). }
  assert (Same : forall c, c < out -> lookup c (memory (blocks h')) = lookup c (memory (blocks h))).
  { intros c Lt. rewrite Touch by (cbn [In]; unfold ci; lia).
    cbn [next blocks placed memory]. rewrite !NativeCxxHeapLogic.lookup_cons_ne by (unfold out in Lt; lia).
    reflexivity. }
  pose proof (proj2 (proj2 (proj2 (proj2 New)))) as Low.
  pose proof (earlier_terms _ _ _ _ _ Old Same Low) as Input.
  eapply range_next; [exact Input|exact Cells|exact Get|].
  intros final (Current & Freed & _). apply reach_here.
  unfold range_result. rewrite Serve. split; [reflexivity|]. exists final.
  split; [now rewrite Current|].
  split.
  - eapply earlier_terms; [exact Old| |].
    + intros c Lt. rewrite Freed. cbn [shed blocks memory].
      rewrite NativeCxxHeapLogic.lookup_drop_other by (unfold ci,out; lia). now apply Same.
    + rewrite Freed. apply NativeKernelOrderedTableRemovePure.below_dropped. exact Low.
  - split.
    + rewrite Freed. eapply cursor_gone; [exact (proj2 (proj2 (proj2 (proj2 Old))))|exact Shape].
    + split; [reflexivity|]. split; [now rewrite Freed|]. exists u.
      assert (Rest : actual_table T_terms final out 0 u [ix]).
      { unfold NativeUnrTableSites.natural_table. rewrite Freed.
        exact (shed_terms _ ci _ _ _ New ltac:(rewrite Added; cbn [In]; unfold ci; lia)). }
      split; [exact Rest|]. split; [exact Rows|]. split; [exact Added|].
      eapply handoff; [exact (proj2 (proj2 (proj2 (proj2 Old))))| | |exact Rest|exact Rows|exact Added].
      * rewrite Freed. eapply cursor_removed. exact Shape.
      * intros c Lt. rewrite Freed. cbn [shed blocks memory].
        rewrite NativeCxxHeapLogic.lookup_drop_other by (unfold ci; lia). exact (Same c Lt).
Qed.

Lemma range_write : forall E h q t ix a s product ready,
  let out := next (blocks h) in
  let ci := S out in
  let call := write_range out ci past_end (item a) product in
  actual_table T_terms h q 0 t [ix] -> cells t = [a] ->
  rows t = [(V_index ix,V_wide 1)] -> fits_index ix ->
  fetch (memory s) product = Some (V_wide (-1)) ->
  aged (prepared a h) ready ->
  execute E (TRunning call (pending out ci) (with_client s ready)) (range_result E h q t ix s).
Proof.
  intros * Old Cells Rows Fit Product (_ & Blocks & _).
  set (u := with_client s ready).
  pose proof (proj2 (proj2 (proj2 (proj2 Old)))) as Low.
  assert (Empty : actual_table T_terms u out 0 Leaf []).
  { unfold NativeUnrTableSites.natural_table, u. cbn [with_client blocks]. rewrite Blocks.
    exact (place_terms _ _ _ _ _ (empty_terms h Low)). }
  assert (Input : actual_table T_terms u q 0 t [ix]).
  { unfold NativeUnrTableSites.natural_table, u. cbn [with_client blocks]. rewrite Blocks.
    exact (place_terms _ _ _ _ _ (place_terms _ _ _ _ _ Old)). }
  assert (Key : NativeUnrTableSites.index_at u (key_spot a) ix).
  { split; [exact I|]. split; [reflexivity|].
    exact (conj Fit (proj1 (proj2 (read_terms _ _ _ _ _ Input Cells Rows)))). }
  pose proof (NativeUnrTableSites.emplace_object E T_terms u out 0 Leaf [] (key_spot a) ix
    (Raw product) (V_wide (-1)) Empty Key
    (NativeUnrTableSites.simple_wide (-1) ltac:(unfold fits_wide; lia)) I eq_refl Product) as Insert.
  unfold call, write_range. eapply table_called; [reflexivity|apply enters_137|exact Insert|].
  intros ns h' r (_ & _ & _ & _ & i & [(x & _ & Miss & _)|([Le _] & -> & Time & Result)]).
  - destruct i; discriminate Miss.
  - assert (i = 0) by (cbn [List.length] in Le; lia). subst i.
    change (blocks u) with (blocks ready) in Result.
    change (serve E (next (client u)) 0 [Row (i_key T_terms) (i_value T_terms)]) with
      (serve E (next s) 0 term_need) in Result |- *.
    rewrite Blocks in Result. destruct (serve E (next s) 0 term_need) as [e|] eqn:Serve.
    + destruct Result as [-> Undo]. exact (range_refused _ _ _ _ _ _ _ _ _ Old Serve Time Undo).
    + destruct Result as (-> & Next & Shape & Touch & next_table & New & Pair & Added).
      exact (range_inserted _ _ _ _ _ _ _ _ _ Old Cells Serve Time Next Shape Touch New Pair Added).
Qed.

(* Keep the original table while the signed result belongs to
   the caller. Ending that result preserves both the client's
   state and the original table, including on an exception. *)
Definition range_owner E h q t ix u final :=
  let out := next (blocks h) in
  returned_owner E (memory (blocks h)) out u ix final /\
  actual_table T_terms final q 0 t [ix] /\
  forall C result, exists es done,
    truns E kernel_special (cleaning (delivered (owner_of u)) (with_client C final) result)
      es [] (lands TReturn [] done result) /\
    client done = C /\ actual_table T_terms done q 0 t [ix] /\
    same_cells (memory (blocks h)) (memory (blocks done)).

Lemma retained_source : forall E h q t ix u final,
  let out := next (blocks h) in
  actual_table T_terms h q 0 t [ix] ->
  next (blocks final) = S (S (S out)) ->
  returned_owner E (memory (blocks h)) out u ix final ->
  range_owner E h q t ix u final.
Proof.
  intros * Old Total Own. split; [exact Own|].
  destruct Own as (_ & _ & _ & (row & tail & Shape & _ & Same) & Clean).
  pose proof (proj2 (proj2 (proj2 (proj2 Old)))) as Low.
  split.
  - eapply earlier_terms; [exact Old| |].
    + intros c Lt. rewrite Shape. rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold out; lia).
      exact (Same c).
    + rewrite Total,Shape. apply NativeCxxLogic.below_cons; [|lia].
      intros c cl Found. rewrite Same in Found. specialize (Low _ _ Found). unfold out. lia.
  - intros C result.
    destruct (Clean C result) as (es & done & Steps & _ & _ & Client & _ & _ & _ & Next & Agree).
    exists es,done. split; [exact Steps|]. split; [exact Client|]. split; [|exact Agree].
    eapply earlier_terms; [exact Old|intros; apply (proj2 Agree)|].
    rewrite Next, Total. intros c cl Found. rewrite (proj2 Agree) in Found.
    specialize (Low _ _ Found). unfold out. lia.
Qed.

Definition returned_range E h q t ix s x post cost :=
  let out := next (blocks h) in
  exists tail final reply,
    truns E kernel_special (suspended [TCaller carry] x) (post ++ tail) cost
      (lands TReturn [] final reply) /\
    requests tail = [] /\ Forall defined (post ++ tail) /\ client final = tick s /\
    match serve E (next s) 0 term_need with
    | Some e => reply = Thrown e /\ memory (blocks final) = memory (blocks h) /\
                actual_table T_terms final q 0 t [ix]
    | None => exists u, reply = Normal (HVal (delivered (owner_of u))) /\
                rows u = [(V_index ix,V_wide (-1))] /\ cells u = [S (S out)] /\
                range_owner E h q t ix u final
    end.

Lemma range_exit : forall E h q t ix s x post cost y,
  actual_table T_terms h q 0 t [ix] -> truns E kernel_special x post cost y ->
  range_result E h q t ix s cost y ->
  returned_range E h q t ix s x post cost.
Proof.
  intros * Old Steps (_ & final & Time & Table & _ & End).
  unfold returned_range. cbv zeta.
  destruct (serve E (next s) 0 term_need) as [e|] eqn:Serve.
  - destruct End as (-> & Restore & _).
    pose proof (runs_suspended _ _ [TCaller carry] _ _ _ _ Steps ltac:(discriminate)) as Prefix.
    assert (Finish : truns E kernel_special (TUnwound e [TCaller carry] final)
      [Action Unwind] [] (TUnwound e [] final)).
    { refine (TNext _ _ _ _ _ [] _ _ _ _); [reflexivity|constructor]. }
    pose proof (truns_trans _ _ _ _ _ _ _ _ _ Prefix Finish) as Full.
    rewrite app_nil_r in Full.
    exists [Action Unwind],final,(Thrown e).
    split; [exact Full|]. split; [reflexivity|].
    split; [exact (truns_defined _ _ _ _ _ _ Full ltac:(discriminate))|].
    exact (conj Time (conj eq_refl (conj Restore Table))).
  - destruct End as (-> & Total & u & _ & Rows & Cells & tail & moved &
      Transfer & Client & _ & _ & _ & Next & Owner).
    pose proof (runs_suspended _ _ [TCaller carry] _ _ _ _ Steps ltac:(discriminate)) as Prefix.
    pose proof (truns_trans _ _ _ _ _ _ _ _ _ Prefix Transfer) as Full.
    rewrite app_nil_r in Full.
    exists tail,moved,(Normal (HVal (delivered (owner_of u)))).
    split; [exact Full|]. split; [exact (truns_questions _ _ _ _ _ _ Transfer)|].
    split; [exact (truns_defined _ _ _ _ _ _ Full ltac:(discriminate))|].
    split; [now rewrite Client|]. exists u.
    split; [reflexivity|]. split; [exact Rows|]. split; [exact Cells|].
    exact (retained_source _ _ _ _ _ _ _ Old (eq_trans Next Total) Owner).
Qed.

(* Only the client state changes while the product is formed.
   Both private heaps, operation counters and the cleanup frame
   remain those of the iterator walk. *)
Definition range_walk E h q t a ix before s product sub :=
  let out := next (blocks h) in
  let ci := S out in
  let call := write_range out ci past_end (item a) product in
  let start := with_client before h in
  let cost := [Acquired (next s) term_need (serve E (next s) 0 term_need)] in
  exists pre ready post y,
    truns E kernel_special (TRunning (read_range q product) [] start) pre []
      (TRunning call (pending out ci) ready) /\
    aged (prepared a start) ready /\
    truns E kernel_special (TRunning call (pending out ci) (with_client s ready)) post cost y /\
    Forall defined (pre ++ post) /\ requests pre = [] /\ requests post = requests sub /\
    range_result E start q t ix s cost y /\
    truns E kernel_special (TRunning (read_range q product) [TCaller carry] start) pre []
      (suspended [TCaller carry] (TRunning call (pending out ci) ready)) /\
    returned_range E start q t ix s (TRunning call (pending out ci) (with_client s ready)) post cost.

Theorem run_range : forall E h q t a ix before s product sub,
  actual_table T_terms h q 0 t [ix] -> cells t = [a] ->
  rows t = [(V_index ix,V_wide 1)] -> fits_index ix ->
  fetch (memory s) product = Some (V_wide (-1)) -> requests sub = [(next s,0,term_need)] ->
  range_walk E h q t a ix before s product sub.
Proof.
  intros * Table Cells Rows Fit Product Asked.
  set (start := with_client before h).
  destruct (range_prefix E start q t a ix product Table Cells Rows) as (pre & ready & Walk & Age).
  destruct (range_write E start q t ix a s product ready Table Cells Rows Fit Product Age)
    as (post & ns & y & Steps & Defined & Paid).
  pose proof (proj1 Paid) as Cost. subst ns.
  exists pre,ready,post,y. split; [exact Walk|]. split; [exact Age|].
  split; [exact Steps|]. split.
  - apply Forall_app. split; [exact (truns_defined _ _ _ _ _ _ Walk ltac:(discriminate))|exact Defined].
  - split; [exact (truns_questions _ _ _ _ _ _ Walk)|]. split.
    + rewrite Asked. exact (truns_questions _ _ _ _ _ _ Steps).
    + split; [exact Paid|]. split.
      * exact (runs_suspended _ _ [TCaller carry] _ _ _ _ Walk ltac:(discriminate)).
      * exact (range_exit E start q t ix s _ _ _ _ Table Steps Paid).
Qed.

Local Abbreviation actual i := (NativeUnrKernelMembers.allocator (environment i)).
Local Abbreviation active n ix M :=
  (State ((n,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M) (S (S (S n)))).

Definition literal_site entry M f index :=
  let n := S (S f) in
  let C := memory (client entry) in
  let H := memory (tick (born (enc_expression [] 0) (State M f))) in
  let B := blocks (placed (table_object Leaf) (header_storage n)) in
  let args := [local_cell 0;HLoc (Auto index);HVal (V_wide 1)] in
  TRunning (TCall false T_terms 137 args TReturn) [] (HStore (State C n) (State H n) B 0 0).

(* Both requests belong to the same execution. The physical result
   of the first emplace supplies the heap of the second, including
   the source node whose key the second emplace takes by reference. *)
Definition paired_insertions i origin prefix base sigma entry M f K a ty index ix first :=
  let c := S (S (S (S f))) in
  let H := terms_memory f ix M c in
  let n := terms_tick c in
  let p := terms (S c) in
  let product := at_cell (S (S c)) in
  let start := State (tl H) (S (S c)) in
  let input := State H n in
  let pi := table_reply i base in
  exists physical h t k path es target pre sub rest rho m F tau s r,
    let stack := F ++ Caller k :: K in
    let at_call := (rho,Running (Invoke 137 [RLoc p;RLoc (term_variable f);RLoc product] m) stack input) in
    let at_return := (tau, ends m stack s r) in
    let begin := (sigma,Running (bound_code a ty f k) K (active f ix M)) in
    truns (actual i) kernel_special (literal_site entry M f index) physical
      [Acquired (S (S f)) term_need None] (table_end h (Normal (made_answer 1))) /\
    requests physical = requests first /\
    actual_table T_terms h 0 0 t [ix] /\ cells t = [1] /\ rows t = [(V_index ix,V_wide 1)] /\
    requests path = [] /\ through_call i origin pi ((prefix ++ path) ++ es) target /\
    through_call i begin pi es target /\
    es = Action Control :: (pre ++ sub) ++ rest /\ requests pre = [] /\ requests sub = [(n,0,term_need)] /\
    through_call i begin pi (Action Control :: pre) at_call /\
    through_call i at_call pi sub at_return /\ through_call i at_return pi rest target /\
    range_walk (actual i) h 0 t 1 ix start input product sub /\
    r = match serve (actual i) n 0 term_need with
        | Some e => Thrown e
        | None => Normal (put_answer (stamped 1 p) 0 true)
        end.

Theorem pair_emplacements : forall i origin prefix base sigma entry M f K a ty index ix first
    physical h t k path es target inside,
  let pi := table_reply i base in
  let begin := (sigma,Running (bound_code a ty f k) K (active f ix M)) in
  truns (actual i) kernel_special (literal_site entry M f index) physical
    [Acquired (S (S f)) term_need None] (table_end h (Normal (made_answer 1))) ->
  requests physical = requests first ->
  actual_table T_terms h 0 0 t [ix] -> cells t = [1] -> rows t = [(V_index ix,V_wide 1)] ->
  fits_index ix -> requests path = [] ->
  through_call i origin pi ((prefix ++ path) ++ es) target ->
  through_call i begin pi es target ->
  nested_terms i base sigma inside M f K a k ty ix es target ->
  paired_insertions i origin prefix base sigma entry M f K a ty index ix first.
Proof.
  intros * Literal Equal Old Cells Rows Fit Free Whole Body Nested.
  set (c := S (S (S (S f)))).
  set (H := terms_memory f ix M c).
  set (n := terms_tick c).
  set (product := at_cell (S (S c))).
  unfold nested_terms in Nested. cbv zeta in Nested.
  destruct Nested as (pre & sub & rest & rho & m & F & tau & s & r & events & h' & answer & u & keys & g &
    Trace & Quiet & Asked & Before & During & After & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Reply).
  exists physical,h,t,k,path,es,target,pre,sub,rest,rho,m,F,tau,s,r.
  split; [exact Literal|]. split; [exact Equal|]. split; [exact Old|]. split; [exact Cells|].
  split; [exact Rows|]. split; [exact Free|]. split; [exact Whole|]. split; [exact Body|].
  split; [exact Trace|]. split; [exact Quiet|]. split; [exact Asked|].
  split; [exact Before|]. split; [exact During|]. split; [exact After|].
  split.
  - eapply run_range; [exact Old|exact Cells|exact Rows|exact Fit| |exact Asked].
    exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  - fold c H n product in Reply |- *.
    destruct (serve (actual i) n 0 term_need); exact (proj1 (proj2 Reply)).
Qed.
