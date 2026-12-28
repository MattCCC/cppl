(* Inserting a natural key uses the caller's actual lvalue. A pair
   built in place by try_emplace has two scalar arguments. Neither
   comparison nor conversion consumes a client choice. *)
From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource.
From CppL Require Import NativeUnrTableSubtractCalls NativeUnrTableSubtractBridge
  NativeUnrTableBirth NativeUnrTableRegistrationHost NativeUnrTableValuesSource.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation run_entry := NativeUnrRun.kernel_enter.
Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).

Inductive insert_arguments (T : instance) (M : NativeCxxLogic.heap) :
    positive -> list rv -> value -> value -> Prop :=
| EmplaceValue : forall x, simple (i_value T) x ->
    insert_arguments T M 137 [RVal x] x x
| EmplaceLocal : forall a x, fetch M a = Some x -> simple (i_value T) x ->
    insert_arguments T M 137 [RLoc a] x x
| TryValue : forall x, NativeUnrTableValues.typed (i_value T) x ->
    insert_arguments T M 136 [RVal x] x x
| TryPair : forall s u x y, i_value T = RPair s u -> NativeUnrTableValues.typed s x -> NativeUnrTableValues.typed u y ->
    NativeUnrTableValues.whole x = true ->
    insert_arguments T M 136 [RVal x; RVal y] (VInit [x;y]) (VPair x y).

Definition inserting p q args := RLoc p :: RLoc q :: args.
Definition insertion cq q args :=
  HLoc (Slot (at_cell cq)) :: HLoc (Auto q) :: map table_arg args.

Lemma insert_physical : forall E T M c B op part cq gq t keys q v id args raw x,
  let h := HStore (State [] c) (State M c) B op part in
  natural_table T h cq gq t keys -> NativeCxxLogic.below c M ->
  fetch M q = Some (V_index v) -> fits_index v ->
  insert_arguments T M id args raw x ->
  exists fs ns full physical,
    truns E kernel_special (TRunning (TCall false T id (insertion cq q args) TReturn) [] h)
      fs ns (lands TReturn [] full physical) /\ Forall defined fs /\
    put_natural E T v x (fun a => HVal (emplaced (Some (at_cell a)) 0))
      (fun a => HVal (emplaced (Some (at_cell a)) 1)) h cq gq t keys ns full physical.
Proof.
  intros * Table Low Key Fits Args.
  assert (Ix : index_at h (Auto q) v) by
    exact (conj (NativeCxxLogic.fetch_root _ _ _ _ Key Low) (conj eq_refl (conj Fits Key))).
  set (Q := put_natural E T v x (fun a => HVal (emplaced (Some (at_cell a)) 0))
      (fun a => HVal (emplaced (Some (at_cell a)) 1)) h cq gq t keys).
  assert (Body : exists prog : NativeUnrTableLibrary.tprog hrv, kernel_table false T id (insertion cq q args) = prog TReturn /\
    twp E kernel_table prog h Q).
  { unfold Q. destruct Args as [x Simple|a x Read Simple|x Typed|s u x y Pair Tx Ty Whole].
    - eexists; split; [apply enters_137|exact (emplace_value _ _ _ _ _ _ _ _ _ _ Table Ix Simple)].
    - eexists; split; [apply enters_137|].
      exact (emplace_object E T h cq gq t keys (Auto q) v (Auto a) x Table Ix Simple
        (NativeCxxLogic.fetch_root _ _ _ _ Read Low) eq_refl Read).
    - eexists; split; [apply enters_136|exact (try_emplace_value _ _ _ _ _ _ _ _ _ _ Table Ix Typed)].
    - eexists; split; [apply enters_136|].
      exact (try_emplace_pair _ _ _ _ _ _ _ _ _ _ _ _ _ Table Ix Pair Tx Ty Whole). }
  destruct Body as (prog & Entry & Does).
  pose proof (table_called E false T id (insertion cq q args)
    prog h Q TReturn [] (fun ms y => exists full r, y = lands TReturn [] full r /\ Q ms full r)
    ltac:(destruct Args; reflexivity) Entry Does) as Run.
  specialize (Run ltac:(intros ns full r Done; apply NativeUnrTableLogic.reach_here;
    rewrite app_nil_r; exists full,r; split; [reflexivity|exact Done])).
  destruct Run as (fs & ns & y & Steps & Defined & full & r & -> & Paid).
  exists fs,ns,full,r. exact (conj Steps (conj Defined Paid)).
Qed.

Lemma insert_start : forall i u sigma T M c p rs g id args raw x q v reqs out,
  insert_arguments T M id args raw x -> i_order T = None ->
  map_at T rs g (State M c) p -> fetch M q = Some (V_index v) ->
  carries i u sigma
    (Running (map_emplace kernel_layout natural_order p (V_index v) (done raw) Return) [] (State M c))
    reqs out ->
  carries i u sigma (Running (run_entry id (inserting p q args)) [] (State M c)) reqs out.
Proof.
  intros * Args Order Mp Key Rest.
  set (name := if Pos.eqb id 137 then "emplace" else "try_emplace").
  assert (Mark : NativeUnrMarks.table_entry NativeUnrRun.kernel_marks (NativeUnrMarks.Calls name)
      (NativeUnrSource.forms (RLoc q :: args)) = Some id).
  { unfold name. destruct Args.
    - exact (insert_entry "emplace" 137 (RLoc q) (RVal x) (or_introl (conj eq_refl eq_refl))).
    - exact (insert_entry "emplace" 137 (RLoc q) (RLoc a) (or_introl (conj eq_refl eq_refl))).
    - exact (insert_entry "try_emplace" 136 (RLoc q) (RVal x) (or_intror (conj eq_refl eq_refl))).
    - vm_compute. reflexivity. }
  rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ Mark)).
  unfold NativeUnrSource.table_program,inserting. rewrite Mark,Pos.eqb_refl.
  assert (Method : NativeUnrSource.library_method kernel_layout (functors kernel_tables)
    name (RLoc p) (RLoc q :: args) = NativeUnrSource.map_method kernel_layout (functors kernel_tables)
    name (RLoc p) (RLoc q :: args)).
  { unfold name. destruct Args; reflexivity. }
  rewrite Method. unfold NativeUnrSource.map_method. cbn [located]. unfold NativeUnrSource.by_order,sequel at 1.
  eapply scheduled_map; [exact Mp|]. cbv beta iota. rewrite Order.
  destruct Args as [x Simple|a x Read (_ & Whole & Small & _)|x Typed|s t x y Pair Tx Ty Whole];
    eapply schedule_index; [exact Key|exact Rest|exact Key| |exact Key|exact Rest|exact Key|exact Rest].
  eapply (carries_step _ _ _ _ (Action Access)
    (Running (copy x (fun y => map_emplace kernel_layout natural_order p (V_index v) (done y) Return)) [] (State M c))); [reflexivity| |reflexivity|].
  - cbn [obtain load sequel NativeUnrMachine.step NativeUnrMachine.perform memory]. rewrite Read.
    destruct x; try reflexivity; discriminate.
  - unfold copy. rewrite (proj1 (NativeUnrTableValues.whole_copies _ Whole)), Small. exact Rest.
Qed.

Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).
Local Abbreviation answer p j b :=
  (NativeUnrLibrary.iterator p j (fun it => Return (RVal (VPair it (VBool b))))).

Lemma insert_rank : forall i u sigma T M c p t keys g id args raw x q v j hit reqs out,
  insert_arguments T M id args raw x ->
  coerce kernel_layout conversion_depth (i_value T) raw = Some x ->
  i_order T = None -> i_key T = RInt (KU 32) ->
  map_at T (rows t) g (State M c) p -> fetch M q = Some (V_index v) ->
  indexed t keys -> fits_index v -> stands keys v j hit ->
  carries i u sigma (Running
    (if hit then answer p j false else Acquire (row_need T)
      (Write true p (map_value T (insert_at j (V_index v,x) (rows t))) (answer p j true)))
    [] (State M c)) reqs out ->
  carries i u sigma (Running (run_entry id (inserting p q args)) [] (State M c)) reqs out.
Proof.
  intros * Args Coerce Order Key Map Read Keys Fit Rank Rest.
  eapply insert_start; [exact Args|exact Order|exact Map|exact Read|].
  unfold map_emplace,sequel at 1. eapply scheduled_map; [exact Map|].
  assert (Ix : coerce kernel_layout conversion_depth (i_key T) (V_index v) = Some (V_index v))
    by (rewrite Key; exact (coerce_int _ _ (index_kind _ Fit))).
  rewrite Ix. cbv beta iota delta [given NativeUnrLibrary.done sequel].
  rewrite (position_stands _ _ _ _ _ 0 Keys Rank). destruct hit; [exact Rest|].
  cbn [snd fst]. rewrite Coerce. exact Rest.
Qed.

Lemma insert_body : forall i u sigma T M c B op part cq gq t keys g p q v id args raw x ns full physical,
  let h := HStore (State [] c) (State M c) B op part in
  natural_table T h cq gq t keys -> map_at T (rows t) g (State M c) p -> own_object p ->
  fetch M q = Some (V_index v) -> fits_index v -> insert_arguments T M id args raw x ->
  coerce kernel_layout conversion_depth (i_value T) raw = Some x ->
  put_natural (actual i) T v x (fun a => HVal (emplaced (Some (at_cell a)) 0))
    (fun a => HVal (emplaced (Some (at_cell a)) 1)) h cq gq t keys ns full physical ->
  exists N f r t' keys' g',
    carries i u sigma (Running (run_entry id (inserting p q args)) [] (State M c)) (wanted ns)
      (sigma,at_exit N f r) /\
    next (client full) = f /\ c <= f /\ NativeUnrTableStack.charged (actual i) r (wanted ns) /\
    natural_table T full cq gq t' keys' /\ map_at T (rows t') g' (State N f) p /\
    row_written T M N p g g' t' /\ ends_alike t' (stamped g' p) physical r /\
    match r with
    | Normal a => exists j made, a = put_answer (stamped g' p) j made /\ g' = if made then S g else g
    | Thrown _ => g' = g
    end.
Proof.
  intros * Table Mp Own Read Fit Args Coerce (_ & _ & _ & _ & j & Put).
  pose proof Table as (Order & Key & _ & (Keys & _) & _).
  pose proof (fun hit reqs out => insert_rank i u sigma T M c p t keys g id args raw x q v j hit reqs out
    Args Coerce Order Key Mp Read Keys Fit) as Rank.
  destruct Put as [(a & St & At & -> & Client & Blocks & ->)|(St & -> & Client & Made)].
  - exists M,c,(Normal (put_answer (stamped g p) j false)),t,keys,g.
    split; [eapply Rank; [exact St|
      exact (answer_sent_for T i u sigma _ _ _ _ _ _ Mp Own)]|].
    split; [rewrite Client; reflexivity|]. split; [exact (le_n _)|].
    split; [intros e Bad; discriminate|].
    split; [exact (natural_blocks _ _ _ _ _ _ _ Blocks Table)|]. split; [exact Mp|].
    split; [unfold row_written; rewrite Nat.eqb_refl; reflexivity|].
    split; [exact (proj1 (put_handed _ _ _ _ At))|]. exists j,false. now split.
  - cbn [h next client memory] in Client, Made |- *.
    destruct (serve (actual i) c 0 (row_need T)) as [err|] eqn:Serve.
    + destruct Made as [-> Blocks]. exists M,(S c),(Thrown err),t,keys,g.
      split.
      { eapply Rank; [exact St|].
        apply scheduled_acquire. rewrite Serve.
        eapply carries_step; [reflexivity|reflexivity|reflexivity|apply carries_here]. }
      split; [rewrite Client; reflexivity|]. split; [lia|]. split.
      { intros e Bad _. injection Bad as <-. exists c,0,(row_need T). split; [now left|exact Serve]. }
      split; [exact (natural_blocks _ _ _ _ _ _ _ Blocks Table)|].
      split; [exact (map_clock _ _ _ _ _ _ Mp)|].
      split; [unfold row_written; rewrite Nat.eqb_refl; reflexivity|]. now split.
    + destruct Made as (-> & _ & _ & _ & t' & Table' & Rows & Cells).
      destruct (map_written _ _ _ _ _ Mp Own (rows t')) as (N & Put & Next).
      exists N,(S c),(Normal (put_answer (stamped (S g) p) j true)),t',(insert_at j v keys),(S g).
      split.
      { eapply Rank; [exact St|].
        cbv beta iota. rewrite <- Rows. apply scheduled_acquire. rewrite Serve.
        eapply (carries_step _ _ _ _ (ChangeCell true p (map_value T (rows t'))));
          [reflexivity| |reflexivity|exact (answer_sent_for T i u sigma _ _ _ _ _ _ (Next (S c)) Own)].
        cbn [NativeUnrMachine.step NativeUnrMachine.perform memory]. cbn [memory] in Put. rewrite Put. reflexivity. }
      split; [rewrite Client; reflexivity|]. split; [lia|].
      split; [intros e Bad; discriminate|]. split; [exact Table'|]. split; [exact (Next (S c))|].
      split; [unfold row_written; rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_l _)); exact Put|].
      split.
      * refine (proj2 (put_handed _ _ _ _ _)). rewrite Cells. apply NativeCxxMaps.nth_insert_at.
        rewrite <- (indexed_length _ _ Keys). exact (proj1 St).
      * exists j,true. now split.
Qed.

Definition waiting_insert id args p cq g t A q k K own h :=
  Waiting (NativeUnrBufferHost.Pending id (inserting p q args) k K own h) p cq g (List.length (cells t)) (Some A).

Lemma dispatch_insert : forall E sigma T id args raw x p cq A B op j g q k K own h M c t,
  insert_arguments T M id args raw x -> i_order T = None -> i_key T = RInt (KU 32) ->
  map_at T (rows t) g (State M c) p -> NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h = State M c ->
  dispatch_site (Site p cq A B op j)
    (E,(sigma,NativeUnrBufferHost.PRunning (Invoke id (inserting p q args) k) K own h)) =
    Some (waiting_insert id args p cq g t A q k K own h,
      TRunning (TCall false T id (insertion cq q args) TReturn) []
        (HStore (State [] c) (State M c) B op j)).
Proof.
  intros * Args Order Key Mp View.
  pose proof (map_fetch _ _ _ _ _ Mp) as Read. destruct Mp as (w & CellAt & _).
  destruct T as [kt vt ord]. cbn [i_order i_key] in Order,Key. subst ord kt.
  destruct Args; unfold dispatch_site,inserting; cbn [snd]; unfold insert_site;
    rewrite View,CellAt,Read; cbn [map_value i_order i_key i_value receiver];
    rewrite NativeKernelCells.same_place_refl,NativeUnrTableInsert.rows_cells;
    unfold borrow_args; cbn [NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held]; rewrite View; reflexivity.
Qed.

Lemma receive_insert : forall E sigma T id args raw x p cq gq g q k K own h M c t A
    full physical saved N f r t' g',
  insert_arguments T M id args raw x -> i_order T = None ->
  map_at T (rows t) g (State M c) p ->
  NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h = State M c ->
  table_in (memory (blocks full)) cq gq t' ->
  next (client full) = f -> row_saved T own h saved M N p g g' t' ->
  ends_alike t' (stamped g' p) physical r ->
  (match r with
   | Normal a => exists j made, a = put_answer (stamped g' p) j made /\ g' = if made then S g else g
   | Thrown _ => g' = g end) ->
  receive_site E sigma (waiting_insert id args p cq g t A q k K own h) (exit_state full physical) =
    Some (Site p cq A (blocks full) (operation full) (asked full),
      response_point E sigma own (at_clock saved f) k K r 0).
Proof.
  intros * Args Order Mp View Table Clock Written Same Result.
  pose proof (map_fetch _ _ _ _ _ Mp) as Read. cbn [memory] in Read. unfold row_saved in Written.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  destruct physical as [v|e],r as [a|err]; [|contradiction|contradiction|].
  - destruct Result as (j & made & -> & Gen).
    assert (Put : read_put t' v = Some (j,made)) by exact (read_put_exact _ _ _ _ _ Unique Same).
    assert (End : read_end (waiting_insert id args p cq g t A q k K own h) full (Normal v) =
      Some (saved,Normal (put_answer (stamped g' p) j made),0)).
    { destruct Args;
        cbn [read_end waiting_insert saved_call NativeUnrBufferHost.p_index header];
        rewrite (read_table_exact _ _ _ _ Table), Put;
        cbn [Pos.eqb orb NativeUnrBufferHost.p_args NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held
             inserting old_generation object waiting_insert];
        destruct made; subst g'.
      all: try solve [rewrite Nat.eqb_refl in Written; destruct Written as [-> _]; reflexivity].
      all: rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_l _)) in Written;
        destruct Written as [Write _]; rewrite View; cbn [memory]; rewrite Read;
        unfold map_value in *; rewrite Order in Write |- *; rewrite Write; reflexivity. }
    cbn [receive_site exit_state]. unfold resume_site. rewrite End,Clock. reflexivity.
  - cbn [ends_alike] in Same. subst err. subst g'. rewrite Nat.eqb_refl in Written.
    destruct Written as [-> _]. cbn [receive_site exit_state]. unfold resume_site.
    cbn [read_end]. rewrite Clock. reflexivity.
Qed.

Theorem insert_segment : forall i u A T sigma own h k K M c B m op part cq gq t keys g p q ix id args raw x,
  let stored := HStore (State [] c) (State M c) (State B m) op part in
  let cmd := Invoke id (inserting p q args) k in
  let start := (sigma,Running cmd K (State M c)) in
  natural_table T stored cq gq t keys ->
  map_at T (rows t) g (State M c) p -> own_object p ->
  fetch M q = Some (V_index ix) -> fits_index ix ->
  insert_arguments T M id args raw x ->
  coerce kernel_layout conversion_depth (i_value T) raw = Some x ->
  client_at i (at_host i sigma own h cmd K) start ->
  exists full physical es body ns saved N f r t' keys' g',
    let before := Site p cq A (State B m) op part in
    let after := Site p cq A (blocks full) (operation full) (asked full) in
    let fs := body ++ [exit_event physical] in
    let ready := response_point (actual i) sigma own (at_clock saved f) k K r 0 in
    let target := (sigma,ends k K (State N f) r) in
    walk segment event segment_step (AtSite before (at_host i sigma own h cmd K)) fs (AtClient after ready) /\
    Forall defined fs /\ requests es = requests fs /\
    ends_alike t' (stamped g' p) physical r /\
    memory (autos full) = M /\ c <= next (autos full) /\
    operation full = op /\ asked full = part /\ next (client full) = f /\ c <= f /\
    NativeUnrTableStack.charged (actual i) r (requests fs) /\
    through_call i start (table_reply i u) es target /\
    client_at i ready target /\
    natural_table T full cq gq t' keys' /\
    map_at T (rows t') g' (State N f) p /\
    row_saved T own h saved M N p g g' t' /\
    truns (actual i) kernel_special (TRunning (TCall false T id (insertion cq q args) TReturn) [] stored)
      body ns (lands TReturn [] full physical) /\
    put_natural (actual i) T ix x (fun a => HVal (emplaced (Some (at_cell a)) 0))
      (fun a => HVal (emplaced (Some (at_cell a)) 1)) stored cq gq t keys ns full physical /\
    (exists tail, es = Action Control :: tail /\
      course drawing reply event count (stepping i) (table_reply i u)
        (sigma,Running (NativeUnrRun.kernel_enter id (inserting p q args)) [] (State M c))
        tail (sigma,Stopped (NativeUnrTableStack.returned (State N f) r))).
Proof.
  intros * Table Mp Own Key Fit Args Coerce At.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (Tidy & View & Tags & G & Led & Accounts).
  destruct (insert_physical (actual i) T M c (State B m) op part cq gq t keys q ix id args raw x Table
    (running_below _ _ _ _ _ _ _ _ At) Key Fit Args)
    as (fs & ns & full & physical & Run & Safe & Put).
  destruct (insert_body i u sigma T M c (State B m) op part cq gq t keys g p q ix id args raw x ns full physical
    Table Mp Own Key Fit Args Coerce Put) as
    (N & f & r & t' & keys' & g' & (es & Steps & Price) & Clock & Time & Charged & Tbl & Next & Change & Same & Result).
  destruct (scheduled_invocation _ _ _ _ _ _ _ _ _ _ Steps k K) as [Through Restore].
  destruct (write_rows_at _ _ _ _ _ _ _ _ _ _ _ _ Tidy View Tags
    (separate_map _ _ _ _ _ _ _ Tags Mp Own) Change Time) as (saved & Written & Ready & New & Marked).
  pose proof (returning _ _ _ _ _ _ _ _ _ Ready New Marked (Restore own G Led Accounts)) as Back.
  pose proof Put as (Autos & Later & Op & Part & _).
  exists full,physical,(Action Control :: es),fs,ns,saved,N,f,r,t',keys',g'. split.
  { eapply member_complete with (ctx := Context (root q) t M p q g) (last := c).
    - exact (dispatch_insert (actual i) sigma T id args raw x p cq A (State B m) op part g q k K own h M c t
        Args (proj1 Table) (proj1 (proj2 Table)) Mp View).
    - unfold context_at,waiting_insert.
      cbn [node_store NativeUnrTableProjection.slot memory saved_call NativeUnrBufferHost.p_store
           NativeUnrBufferHost.p_args NativeUnrBufferHost.p_held].
      pose proof (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Table)))) as Before.
      unfold stored in Before. cbn [blocks memory] in Before. rewrite Before,View. destruct Args; reflexivity.
    - exact (runs_table_text _ _ _ _ _ Run _ c sigma).
    - exact (receive_insert (actual i) sigma T id args raw x p cq gq g q k K own h M c t A full physical saved N f r t' g'
        Args (proj1 Table) Mp View (proj1 (proj2 (proj2 Tbl))) Clock Written Same Result). }
  split; [apply Forall_app; split; [exact Safe|constructor; [destruct physical; exact I|constructor]]|].
  pose proof (exit_requests fs physical 0) as Bill. cbn [List.repeat] in Bill.
  assert (Cost : requests fs = wanted ns) by exact (truns_questions _ _ _ _ _ _ Run).
  rewrite Bill,Cost.
  split; [exact Price|]. split; [exact Same|]. split; [exact Autos|]. split; [exact Later|].
  split; [exact Op|]. split; [exact Part|]. split; [exact Clock|]. split; [exact Time|].
  split; [exact Charged|]. split; [exact Through|]. split; [exact Back|].
  split; [exact Tbl|]. split; [exact Next|]. split; [exact Written|].
  split; [exact Run|]. split; [exact Put|]. exists es. exact (conj eq_refl Steps).
Qed.
