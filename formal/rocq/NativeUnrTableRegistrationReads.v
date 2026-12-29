(* Physical reads of the two singleton expressions in Builder::bound. *)
From Stdlib Require Import List Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSyntax NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelLinearState
  NativeKernelInterface NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrBufferMachine
  NativeUnrTableStored NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableRead
  NativeUnrTableCompared NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableCode
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableBuilder
  NativeUnrTableRegistrationBound NativeUnrTableRegistrationFlow NativeUnrTablePickedHost
  NativeUnrPlatforms NativeUnrTablePickedPolicy NativeUnrEveryPlatform NativeUnrHost.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeUnrKernelMembers NativeUnrTableSites NativeUnrTableMembers
  NativeKernelOrderedTableRotate NativeKernelOrderedTableRemovePure.
From CppL Require Import NativeUnrTableClientPath NativeUnrTableRegistrationOwnership NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms NativeUnrTableRegistrationRange.
Import ListNotations.
Local Open Scope nat_scope.

Local Abbreviation actual_table := NativeUnrTableSites.natural_table.
Local Abbreviation term_need := ([Row (RInt (KU 32)) (RInt (KI 128))]).
Local Abbreviation local_cell a := (HLoc (Slot (at_cell a))).
Local Abbreviation item a := (NativeCxxValue.member (at_cell a) s_row).
Local Abbreviation low_blocks h := (NativeCxxLogic.below (next (blocks h)) (memory (blocks h))).
Local Abbreviation execute E := (reach E kernel_special).

Local Abbreviation past_end := (HVal (NativeUnrTableTree.iterator None)).
Local Abbreviation step_store h :=
  (HStore (client h) (autos h) (State (memory (blocks h)) (S (next (blocks h)))) (operation h) (asked h)).
Local Abbreviation row_value ix z := (VPair (V_index ix) (V_wide z)).
Local Abbreviation next_of h := (next (client h)).
Local Abbreviation row_stack ci := [TCleanup (TDrop ci TResume)].

(* The value test precedes the request for the first vector entry.
   Only a grant permits the two reads used to build the pair. *)
Definition read_into cursor past row :=
  let right := Slot (NativeCxxValue.member row F_second) in
  TLoad right (fun coeff =>
    match coeff with
    | VInt _ z =>
      if Z.eqb z 0 then TStuck Control else
      TRequest entry_need
        (TLoad (Slot (NativeCxxValue.member row F_first)) (fun key =>
        TLoad right (fun x => close_cursor cursor past (TReturn (HVal (VPair key x))))))
    | _ => TStuck Access
    end).

Definition read_reply E clock ix z : ending hrv :=
  match serve E clock 0 entry_need with
  | Some err => Thrown err
  | None => Normal (HVal (row_value ix z))
  end.

Definition read_note E clock := Acquired clock entry_need (serve E clock 0 entry_need).

Lemma pop_cursor : forall h v,
  shed (next (blocks h)) (placed v h) = step_store h.
Proof.
  intros h v. unfold shed. cbn [placed next blocks client autos operation asked memory NativeCxxHeapLogic.drop].
  now rewrite Nat.eqb_refl.
Qed.

Lemma read_one : forall E h q t a ix z,
  actual_table T_terms h q 0 t [ix] -> cells t = [a] ->
  rows t = [(V_index ix,V_wide z)] -> z <> 0%Z ->
  exists events final,
    truns E kernel_special (TRunning (open_cursor q TResume read_into) [] h)
      events [read_note E (next_of h)] (lands TReturn [] final (read_reply E (next_of h) ix z)) /\
    aged (step_store (ticked h)) final.
Proof.
  intros E [C [A n] B op j] q t a ix z Table Cells Rows NZ.
  set (h := HStore C (State A n) B op j) in *.
  set (ci := next B).
  destruct (cursor_prefix E h q t a ix z TResume read_into Table Cells Rows)
    as (pre & ready & Prefix & Age).
  destruct (aged_inv _ _ _ _ _ _ _ Age) as (n' & Later & Ready).
  set (base := HStore C (State A n') B op j).
  set (held := placed (NativeUnrTableTree.iterator (Some a)) base).
  change (ready = held) in Ready. subst ready.
  assert (Kept : actual_table T_terms held q 0 t [ix]) by exact (place_terms _ _ _ _ _ Table).
  destruct (cursor_row _ _ _ _ _ _ Kept Cells Rows) as (Row & Key & _).
  pose proof (NativeCxxLogic.fetch_member _ _ F_second _ (V_wide z) Row eq_refl) as Second.
  pose proof (NativeCxxLogic.fetch_member _ _ F_first _ (V_index ix) Row eq_refl) as First.
  assert (Get : lookup ci (memory (blocks held)) = Some (Cell 0 (NativeUnrTableTree.iterator (Some a))))
    by exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _).
  set (Q := fun ns y => ns = [read_note E (next C)] /\ exists final,
    y = lands TReturn [] final (read_reply E (next C) ix z) /\ aged (step_store (ticked h)) final).
  assert (Go : execute E (TRunning (read_into ci past_end (item a)) (row_stack ci) held) Q).
  { unfold read_into. eapply reach_load; [exact Second|reflexivity|].
    cbv beta iota. rewrite (proj2 (Z.eqb_neq _ _) NZ).
    eapply reach_step; [reflexivity|exact I|].
    unfold Q, read_reply, read_note.
    change (next_of held) with (next C). cbn [tnoted].
    change (next_of held) with (next C).
    destruct (serve E (next C) 0 entry_need) as [err|] eqn:Serve.
    - apply reach_unwind_cleanup. eapply reach_drop; [exact (drop_at ci (ticked held) _ Get)|].
      apply reach_resume. apply reach_here. split; [reflexivity|]. eexists. split; [reflexivity|].
      change (aged (step_store (ticked h)) (shed (next (blocks (ticked base)))
        (placed (NativeUnrTableTree.iterator (Some a)) (ticked base)))).
      rewrite pop_cursor. exact (aged_store _ _ _ _ _ _ _ Later).
    - eapply reach_load; [exact First|reflexivity|].
      eapply reach_load; [exact Second|reflexivity|].
      eapply (close_one E (ticked held)); [exact Kept|exact Cells|exact Get|].
      intros final (Hc & Hb & Hop & Hq & Ha & Hn).
      apply reach_here. split; [reflexivity|]. exists final. split; [reflexivity|].
      split; [exact Hc|]. split.
      + rewrite Hb. change (blocks (shed (next (blocks (ticked base)))
          (placed (NativeUnrTableTree.iterator (Some a)) (ticked base))) = blocks (step_store (ticked h))).
        now rewrite pop_cursor.
      + split; [exact Hop|]. split; [exact Hq|]. split; [exact Ha|].
        exact (Nat.le_trans _ _ _ Later Hn). }
  destruct Go as (body & ns & y & Walk & _ & -> & final & -> & End).
  exists (pre ++ body),final. split; [exact (truns_trans _ _ _ _ _ _ _ _ _ Prefix Walk)|exact End].
Qed.

(* The caller binds the first copy at n. The choice of argument
   order uses S n before finish binds its copy and the empty
   constraint, just before emplace_back. *)
Definition row_input M n x :=
  let blank := VObj C_LinearConstraint
    [(F_terms,VVec (RPair (RInt (KU 32)) (RInt (KI 128))) []);(F_constant,V_wide 0)] in
  State ((S (S (S n)),Cell 0 blank)::(S (S n),Cell 0 (V_wide x))::(n,Cell 0 (V_wide x))::M)
    (S (S (S (S n)))).

Definition scans E h q ix z ns r after :=
  exists M n a b cs g p extra x events,
    let frame := row_input M n x in
    let res := constrain_result E M n a b cs g ix z x in
    NativeCxxLogic.below n M /\ lookup a M = Some (Cell g (around b cs)) /\
    NativeCxxLogic.gives M extra (V_wide x) /\ fits_wide x /\
    fetch M p = Some (enc_expression [(ix,z)] 0) /\
    ns = (next frame,0,entry_need)::fst (fst res) /\ r = snd res /\
    @table_path_in Coefficients E 459 (argument_code a p extra) (State M n) ns (snd (fst res)) r /\
    truns E kernel_special (TRunning (open_cursor q TResume read_into) [] (with_client frame h))
      events [read_note E (next frame)] (lands TReturn [] after (read_reply E (next frame) ix z)) /\
    requests events = [(next frame,0,entry_need)] /\
    aged (step_store (ticked (with_client frame h))) after.

Lemma scanned : forall E h q t a ix z ns r,
  actual_table T_terms h q 0 t [ix] -> cells t = [a] ->
  rows t = [(V_index ix,V_wide z)] -> z <> 0%Z -> reads_row E ix z ns r ->
  exists after, scans E h q ix z ns r after /\ blocks after = blocks (step_store h).
Proof.
  intros * Table Cells Rows NZ (M & n & addr & b & cs & g & p & extra & x &
    Low & Old & Extra & Small & Read & Cost & Ans & Path).
  destruct (read_one E (with_client (row_input M n x) h) q t a ix z Table Cells Rows NZ)
    as (events & after & Steps & End).
  exists after. split; [|exact (proj1 (proj2 End))].
  exists M,n,addr,b,cs,g,p,extra,x,events.
  split; [exact Low|]. split; [exact Old|]. split; [exact Extra|]. split; [exact Small|].
  split; [exact Read|]. split; [exact Cost|]. split; [exact Ans|]. split; [exact Path|].
  split; [exact Steps|]. split; [exact (truns_questions _ _ _ _ _ _ Steps)|exact End].
Qed.

(* Materialize the moved map's header above its sole node. The
   original positive map and its node stay below this fresh block. *)
Definition install (v : hrv) :=
  match v with
  | HVal (VExp _ _ _ (VObj _ [(_,VMap _ _ _ [(root,_)]);_])) =>
      TPlace (VObj s_table [(s_root,root)]) (fun q => open_cursor q TResume read_into)
  | _ => TStuck Access
  end.

Lemma installed : forall E h u,
  exists events, truns E kernel_special
    (TRunning (TReturn (HVal (delivered (owner_of u)))) [TCaller install] h)
    events [] (TRunning (open_cursor (next (blocks h)) TResume read_into) [] (placed (table_object u) h)).
Proof.
  intros. eexists. refine (TNext _ _ _ _ _ _ [] _ _ _); [reflexivity|].
  refine (TNext _ _ _ _ _ [] _ _ _ _); [reflexivity|constructor].
Qed.

Lemma placed_owner : forall h q t ix u a,
  actual_table T_terms h q 0 t [ix] ->
  holds_terms (memory (blocks h)) u [(ix,(-1)%Z)] -> cells u = [a] ->
  actual_table T_terms (placed (table_object u) h) (next (blocks h)) 0 u [ix].
Proof.
  intros * Old (Nodes & Heights & Balance & Rows & Fit & _) Cells.
  destruct (NativeKernelOrderedTableRotate.nodes_in_cells _ _ _ a Nodes
    ltac:(rewrite Cells; now left)) as [cl Get].
  pose proof ((proj2 (proj2 (proj2 (proj2 Old)))) _ _ Get) as Lt.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - split; [apply NativeCxxHeapLogic.lookup_cons_eq|]. split.
    + eapply nodes_in_frame; [|exact Nodes]. intros c In.
      rewrite Cells in In. destruct In as [<-|[]]. apply NativeCxxHeapLogic.lookup_cons_ne. lia.
    + split; [|exact (conj Heights Balance)].
      rewrite Cells. constructor; [intros [Eq|[]]; lia|]. constructor; [intros []|constructor].
  - split; [|exact (proj2 (proj2 (proj2 (proj2 (place_terms _ _ _ _ _ Old)))))].
    split; [exact (terms_indexed u [(ix,(-1)%Z)] Rows)|].
    split; [constructor; constructor|]. constructor; [exact (proj1 (proj1 Fit))|constructor].
Qed.

Definition scans_bounds E h neg pos ix ns r after :=
  (scans E h neg ix (-1)%Z ns r after /\ exists err, r = Thrown err) \/
  (exists low high mid, ns = low ++ high /\
     scans E h neg ix (-1)%Z low (Normal (accepted VUnit)) mid /\
     scans E mid pos ix 1%Z high r after).

Lemma scan_bounds : forall E h neg pos ix ns r u t a b,
  actual_table T_terms h neg 0 u [ix] -> cells u = [a] ->
  rows u = [(V_index ix,V_wide (-1))] ->
  actual_table T_terms h pos 0 t [ix] -> cells t = [b] ->
  rows t = [(V_index ix,V_wide 1)] -> reads_bounds E ix ns r ->
  exists after, scans_bounds E h neg pos ix ns r after /\
    memory (blocks after) = memory (blocks h) /\ next (blocks h) <= next (blocks after).
Proof.
  intros * Neg NCells NRows Pos PCells PRows Read.
  destruct Read as [(One & Err)|(low & high & Eq & One & Two)].
  - destruct (scanned _ _ _ _ _ _ _ _ _ Neg NCells NRows ltac:(discriminate) One)
      as (after & Scan & Store).
    exists after. split; [left; now split|]. rewrite Store. split; [reflexivity|apply Nat.le_succ_diag_r].
  - destruct (scanned _ _ _ _ _ _ _ _ _ Neg NCells NRows ltac:(discriminate) One)
      as (mid & First & Store).
    assert (Kept : actual_table T_terms mid pos 0 t [ix]).
    { eapply earlier_terms; [exact Pos|intros; now rewrite Store|].
      rewrite Store. eapply NativeCxxLogic.below_later;
        [exact (proj2 (proj2 (proj2 (proj2 Pos))))|apply Nat.le_succ_diag_r]. }
    destruct (scanned _ _ _ _ _ _ _ _ _ Kept PCells PRows ltac:(discriminate) Two)
      as (after & Second & Store').
    exists after. split; [right; exists low,high,mid; now split; [|split]|].
    rewrite Store'. cbn [blocks next memory]. rewrite Store. split; [reflexivity|].
    cbn [next blocks]. lia.
Qed.

(* Restore the moved expression from its own header. Unwinding
   continues only after dropping both the header and its node. *)
Definition dispose q h (result : ending hrv) :=
  let release k := TLoad (Slot (at_cell q)) (fun header =>
    match header with
    | VObj _ [(_,root)] => TDrop q (TDelete (delivered root) k)
    | _ => TStuck Access
    end) in
  match result with
  | Normal r => TRunning (release (TReturn r)) [] h
  | Thrown e => TRunning (release TResume) [TPending e] h
  end.

Lemma take_back : forall E h q u result,
  lookup q (memory (blocks h)) = Some (Cell 0 (table_object u)) ->
  exists events, truns E kernel_special (dispose q h result) events []
    (cleaning (delivered (owner_of u)) (shed q h) result).
Proof.
  intros * Get.
  pose proof (NativeCxxHeapLogic.fetch_cell _ _ _ _ Get) as Read.
  assert (Proper : NativeCxxLogic.proper (table_object u) = true) by (destruct u; reflexivity).
  set (Q := fun ns y => ns = @nil note /\
    y = cleaning (delivered (owner_of u)) (shed q h) result).
  assert (Go : execute E (dispose q h result) Q).
  { unfold Q. destruct result.
    all: cbn [dispose]; eapply reach_load; [exact Read|exact Proper|];
      eapply reach_drop; [exact (drop_at _ _ _ Get)|apply reach_here; split; reflexivity]. }
  destruct Go as (events & ns & y & Steps & _ & -> & ->). now exists events.
Qed.

Definition disposed E h q t ix addr after C result :=
  exists events final,
    truns E kernel_special (dispose addr (with_client C after) result)
      events [] (lands TReturn [] final result) /\
    requests events = [] /\ Forall defined events /\ client final = C /\
    same_cells (memory (blocks h)) (memory (blocks final)) /\
    actual_table T_terms final q 0 t [ix].

Lemma retire_owner : forall E h q t ix u moved after C result,
  let addr := next (blocks moved) in
  actual_table T_terms h q 0 t [ix] ->
  range_owner E h q t ix u moved -> cells u = [S (S (next (blocks h)))] ->
  memory (blocks after) = memory (blocks (placed (table_object u) moved)) ->
  S addr <= next (blocks after) ->
  disposed E h q t ix addr after C result.
Proof.
  intros * Old (Own & Table & _) Cells Mem Time.
  destruct Own as (_ & _ & Hold & (row & tail & Shape & Same) & _).
  assert (Get : lookup addr (memory (blocks (with_client C after))) = Some (Cell 0 (table_object u))).
  { cbn [with_client blocks]. rewrite Mem. apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (take_back E _ _ _ result Get) as (es & Steps).
  set (base := shed addr after).
  assert (Restore : memory (blocks base) = memory (blocks moved)).
  { unfold base, shed. cbn [blocks memory]. rewrite Mem.
    cbn [placed blocks memory NativeCxxHeapLogic.drop]. unfold addr. now rewrite Nat.eqb_refl. }
  assert (Owned : returned_owner E (memory (blocks h)) (next (blocks h)) u ix base).
  { eapply release_owner; [rewrite Restore; exact Shape|exact Same|now rewrite Restore|exact Cells]. }
  destruct Owned as (_ & _ & _ & _ & Release).
  destruct (Release C result) as (fs & final & Done & _ & _ & Client & _ & _ & _ & Next & Agree).
  change (truns E kernel_special (cleaning (delivered (owner_of u)) (shed addr (with_client C after)) result)
    fs [] (lands TReturn [] final result)) in Done.
  pose proof (truns_trans _ _ _ _ _ _ _ _ _ Steps Done) as Full.
  exists (es ++ fs),final. split; [exact Full|].
  split; [exact (truns_questions _ _ _ _ _ _ Full)|].
  split; [apply (truns_defined _ _ _ _ _ _ Full); destruct result; discriminate|].
  split; [exact Client|]. split; [exact Agree|].
  eapply earlier_terms; [exact Old|intros; apply (proj2 Agree)|].
  pose proof (proj2 (proj2 (proj2 (proj2 Table)))) as Low.
  assert (Bound : S (S (next (blocks h))) < addr).
  { apply (Low _ row). rewrite Shape. apply NativeCxxHeapLogic.lookup_cons_eq. }
  intros c cl Found. rewrite (proj2 Agree) in Found.
  pose proof ((proj2 (proj2 (proj2 (proj2 Old)))) _ _ Found).
  rewrite Next. change (c < next (blocks after)). lia.
Qed.

Definition outcome_of (r : ending rv) : ending hrv :=
  match r with
  | Normal (RVal v) => Normal (HVal v)
  | Normal (RLoc p) => Normal (HLoc (Raw p))
  | Normal (RMove p) => Normal (HMove (Raw p))
  | Thrown e => Thrown e
  end.

Local Abbreviation pending out ci := [TCleanup (TDrop ci (TDrop out TResume))].
Local Abbreviation on_return := [TCaller carry;TCaller install].

(* The result of each constraint advances the source frame, never
   the private table heap. A refused insertion unwinds both callers
   before either constraint or the destructor can start. *)
Definition bound_walk E h q t ix before s product sub ns C r :=
  let out := next (blocks h) in
  let ci := S out in
  let call := write_range out ci past_end (item 1) product in
  let start := with_client before h in
  let cost := [Acquired (next s) term_need (serve E (next s) 0 term_need)] in
  exists pre ready post rest,
    truns E kernel_special (TRunning (read_range q product) on_return start) pre []
      (suspended on_return (TRunning call (pending out ci) ready)) /\
    aged (placed (NativeUnrTableTree.iterator (Some 1)) (placed (table_object Leaf) start)) ready /\
    requests pre = [] /\ requests post = requests sub /\ ns = requests sub ++ rest /\
    let x := suspended on_return (TRunning call (pending out ci) (with_client s ready)) in
    match serve E (next s) 0 term_need with
    | Some e => rest = [] /\ r = Thrown e /\
        exists final, truns E kernel_special x post cost (TUnwound e [] final) /\
          client final = tick s /\ memory (blocks final) = memory (blocks h) /\
          actual_table T_terms final q 0 t [ix]
    | None =>
        exists u moved after,
          let addr := next (blocks moved) in
          let placed_map := placed (table_object u) moved in
          truns E kernel_special x post cost
            (TRunning (open_cursor addr TResume read_into) [] placed_map) /\
          client moved = tick s /\ range_owner E start q t ix u moved /\
          scans_bounds E placed_map addr q ix rest r after /\
          disposed E start q t ix addr after C (outcome_of r)
    end.

Theorem finish_range : forall E h q t ix before s product sub ns C r,
  actual_table T_terms h q 0 t [ix] -> cells t = [1] ->
  rows t = [(V_index ix,V_wide 1)] ->
  range_walk E h q t 1 ix before s product sub ->
  (exists rest, ns = requests sub ++ rest /\
    match serve E (next s) 0 term_need with
    | Some e => rest = [] /\ r = Thrown e
    | None => reads_bounds E ix rest r
    end) ->
  bound_walk E h q t ix before s product sub ns C r.
Proof.
  intros * Table Cells Rows Walk (rest & Cost & Read).
  destruct Walk as (pre & ready & post & y & _ & Age & _ & _ & Free & Charge & _ &
    Begin & tail & moved & reply & After & Silent & _ & Time & Result).
  pose proof (runs_suspended _ _ [TCaller install] _ _ _ _ Begin ltac:(discriminate)) as Prefix.
  unfold bound_walk. cbv zeta.
  destruct (serve E (next s) 0 term_need) as [e|] eqn:Serve.
  - destruct Result as (-> & Restore & Kept).
    pose proof (runs_suspended _ _ [TCaller install] _ _ _ _ After ltac:(discriminate)) as Before.
    assert (Resume : truns E kernel_special (TUnwound e [TCaller install] moved)
      [Action Unwind] [] (TUnwound e [] moved)).
    { refine (TNext _ _ _ _ _ [] _ _ _ _); [reflexivity|constructor]. }
    pose proof (truns_trans _ _ _ _ _ _ _ _ _ Before Resume) as Full.
    rewrite app_nil_r in Full.
    exists pre,ready,((post ++ tail) ++ [Action Unwind]),rest. split; [exact Prefix|]. split; [exact Age|]. split; [exact Free|].
    split.
    { unfold requests in *. rewrite (truns_questions _ _ _ _ _ _ Full).
      rewrite <- (truns_questions _ _ _ _ _ _ After). now rewrite flat_map_app,Silent,app_nil_r. }
    split; [exact Cost|]. split; [exact (proj1 Read)|]. split; [exact (proj2 Read)|].
    exists moved. split; [exact Full|]. exact (conj Time (conj Restore Kept)).
  - destruct Result as (u & -> & NRows & NCells & Owner).
    pose proof (runs_suspended _ _ [TCaller install] _ _ _ _ After ltac:(discriminate)) as Before.
    destruct (installed E moved u) as (es & Install).
    pose proof (truns_trans _ _ _ _ _ _ _ _ _ Before Install) as Full.
    rewrite app_nil_r in Full.
    pose proof (proj1 (proj2 Owner)) as Old.
    pose proof (proj1 (proj2 (proj2 (proj1 Owner)))) as Hold.
    pose proof (placed_owner _ _ _ _ _ _ Old Hold NCells) as Neg.
    destruct (scan_bounds _ _ _ _ _ _ _ _ _ _ _ Neg NCells NRows
      (place_terms _ _ _ _ _ Old) Cells Rows Read) as (after & Scan & Mem & More).
    exists pre,ready,((post ++ tail) ++ es),rest. split; [exact Prefix|]. split; [exact Age|]. split; [exact Free|].
    split.
    { unfold requests in *. rewrite (truns_questions _ _ _ _ _ _ Full).
      rewrite <- (truns_questions _ _ _ _ _ _ After). now rewrite flat_map_app,Silent,app_nil_r. }
    split; [exact Cost|]. exists u,moved,after. split; [exact Full|].
    split; [exact Time|]. split; [exact Owner|]. split; [exact Scan|].
    eapply retire_owner; [exact Table|exact Owner|exact NCells|exact Mem|exact More].
Qed.

Local Abbreviation actual i := (NativeUnrKernelMembers.allocator (environment i)).
Local Abbreviation active n ix M :=
  (State ((n,Cell 1 (enc_expression [(ix,1%Z)] 0)) :: M) (S (S (S n)))).

(* Use the physical heap of the first insertion and the actual
   request trace and return of the enclosing call of bound. *)
Definition bound_tables i origin prefix base sigma own entry M f K a ty index ix first :=
  let c := S (S (S (S f))) in
  let H := terms_memory f ix M c in
  let before := State (tl H) (S (S c)) in
  let input := State H (terms_tick c) in
  let product := at_cell (S (S c)) in
  let pi := table_reply i base in
  exists physical h t k path inside es tau saved C r pre sub rest,
    let target := (tau, ends k K C r) in
    truns (actual i) kernel_special (literal_site entry M f index) physical
      [Acquired (S (S f)) term_need None] (table_end h (Normal (made_answer 1))) /\
    requests physical = requests first /\
    actual_table T_terms h 0 0 t [ix] /\ cells t = [1] /\ rows t = [(V_index ix,V_wide 1)] /\
    requests path = [] /\ through_call i origin pi ((prefix ++ path) ++ es) target /\
    through_call i (sigma,Running (bound_code a ty f k) K (active f ix M)) pi es target /\
    NativeUnrBufferEndpoint.client_at i (response_point (actual i) tau own saved k K r 0) target /\
    client_return i sigma own inside 455 [RLoc (at_cell a);RLoc (at_cell f);RLoc ty] k K es tau saved r /\
    nested_terms i base sigma inside M f K a k ty ix es target /\
    es = Action Control :: (pre ++ sub) ++ rest /\ requests pre = [] /\
    requests sub = [(terms_tick c,0,term_need)] /\
    bound_walk (actual i) h 0 t ix before input product sub (requests es) C r.

Theorem finish_bound : forall i origin prefix base sigma own entry M f K a ty index ix first
    physical h t k path inside es tau saved C r w,
  let pi := table_reply i base in
  let target := (tau, ends k K C r) in
  truns (actual i) kernel_special (literal_site entry M f index) physical
    [Acquired (S (S f)) term_need None] (table_end h (Normal (made_answer 1))) ->
  requests physical = requests first ->
  actual_table T_terms h 0 0 t [ix] -> cells t = [1] -> rows t = [(V_index ix,V_wide 1)] ->
  fits_index ix -> requests path = [] -> through_call i origin pi ((prefix ++ path) ++ es) target ->
  through_call i (sigma,Running (bound_code a ty f k) K (active f ix M)) pi es target ->
  NativeUnrBufferEndpoint.client_at i (response_point (actual i) tau own saved k K r 0) target ->
  client_return i sigma own inside 455 [RLoc (at_cell a);RLoc (at_cell f);RLoc ty] k K es tau saved r ->
  bound_requests (actual i) f (S w) ix (requests es) r ->
  nested_terms i base sigma inside M f K a k ty ix es target ->
  bound_tables i origin prefix base sigma own entry M f K a ty index ix first.
Proof.
  intros * Literal Equal Old Cells Rows Fit Free Whole Body Back Host Schedule Nested.
  pose proof Nested as Parts. unfold nested_terms in Parts. cbv zeta in Parts.
  destruct Parts as (pre & sub & rest & rho & m & F & turn & s & answer & events & h' & result &
    u & keys & g & Trace & Quiet & Asked & _).
  exists physical,h,t,k,path,inside,es,tau,saved,C,r,pre,sub,rest.
  split; [exact Literal|]. split; [exact Equal|]. split; [exact Old|].
  split; [exact Cells|]. split; [exact Rows|]. split; [exact Free|].
  split; [exact Whole|]. split; [exact Body|]. split; [exact Back|].
  split; [exact Host|]. split; [exact Nested|]. split; [exact Trace|].
  split; [exact Quiet|]. split; [exact Asked|].
  eapply finish_range; [exact Old|exact Cells|exact Rows| |].
  - eapply run_range; [exact Old|exact Cells|exact Rows|exact Fit| |exact Asked].
    exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  - rewrite Asked. exact Schedule.
Qed.
