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
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation source i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Local Abbreviation kernel_marks := NativeUnrRun.kernel_marks.
Local Abbreviation turning := NativeCxxOrderBridge.turning.
Local Abbreviation entry := NativeUnrRun.kernel_enter.
Local Abbreviation opening := NativeUnrRun.kernel_open.
Local Abbreviation term_need := ([Row (i_key T_terms) (i_value T_terms)]).

Local Abbreviation at_exit M f r := (Stopped (NativeUnrTableStack.returned (State M f) r)).

Definition term_id (erase : bool) := if erase then 139%positive else 138%positive.

Definition referenced_term (p : place) g j :=
  NativeCxxValue.member (row_at (stamped g p) j) s_second.

Definition term_start erase A c B m op part cq q :=
  TRunning (TCall false T_terms (term_id erase)
    [HLoc (Slot (at_cell cq)); HLoc (Auto q)] TReturn) []
    (HStore (State [] c) (State A c) (State B m) op part).

Lemma subtract_entries :
  NativeUnrMarks.table_entry kernel_marks NativeUnrMarks.Subscripts [false] = Some 138%positive /\
  NativeUnrMarks.table_entry kernel_marks (NativeUnrMarks.Calls "erase") [false] = Some 139%positive.
Proof. vm_compute; split; reflexivity. Qed.

(* The rank of the physical operation fixes the continuation that
   follows the library's natural-order search. *)
Definition term_cont (erase : bool) p rs (ix : nat) (answer : nat * bool) : command :=
  if erase then
    if snd answer then
      Write true p (map_value T_terms (remove_at (fst answer) rs))
        (Return (RVal (VSize 1)))
    else Return (RVal (VSize 0))
  else
    let tail := Part p (PRow (fst answer)) (fun q => Return (RLoc (NativeCxxValue.member q s_second))) in
    if snd answer then tail
    else Acquire term_need
      (Write true p (map_value T_terms (insert_at (fst answer) (V_index ix,V_wide 0) rs)) tail).

Lemma schedule_index : forall i u sigma s q ix k reqs out,
  fetch (memory s) q = Some (V_index ix) ->
  carries i u sigma (Running (k (V_index ix)) [] s) reqs out ->
  carries i u sigma (Running (obtain (RLoc q) k) [] s) reqs out.
Proof.
  intros * Key Rest. eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|exact Rest].
  cbn [obtain sequel load NativeUnrMachine.step NativeUnrMachine.perform]. rewrite Key. reflexivity.
Qed.

Lemma scheduled_rank : forall i u sigma erase p q rs keys ix g s j there reqs out,
  map_at T_terms rs g s p -> fetch (memory s) q = Some (V_index ix) ->
  fits_index ix -> map fst rs = map (fun n => V_index n) keys -> stands keys ix j there ->
  carries i u sigma (Running (term_cont erase p rs ix (j,there)) [] s) reqs out ->
  carries i u sigma (Running (entry (term_id erase) [RLoc p;RLoc q]) [] s) reqs out.
Proof.
  intros * Map Key Fit Keys Rank Rest.
  assert (Coerce : coerce kernel_layout conversion_depth (i_key T_terms) (V_index ix) =
       Some (V_index ix)) by exact (coerce_int _ _ (index_kind _ Fit)).
  pose proof (position_stands rs keys ix j there 0 Keys Rank) as Position.
  destruct erase.
  - pose proof (proj2 subtract_entries) as Mark.
    rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ Mark)).
    unfold NativeUnrSource.table_program. change (NativeUnrSource.forms [RLoc q]) with [false].
    rewrite Mark, Pos.eqb_refl.
    change (carries i u sigma (Running (NativeUnrSource.map_method kernel_layout (functors kernel_tables)
      "erase" (RLoc p) [RLoc q] Return) [] s) reqs out).
    unfold NativeUnrSource.map_method. cbn [located]. unfold NativeUnrSource.by_order, sequel at 1.
    eapply scheduled_map; [exact Map|].
    change (carries i u sigma (Running
      (obtain (RLoc q) (fun key => map_erase kernel_layout natural_order p key Return)) [] s) reqs out).
    eapply schedule_index; [exact Key|]. unfold map_erase, sequel at 1.
    eapply scheduled_map; [exact Map|].
    rewrite Coerce. cbn [given]. unfold done, sequel. rewrite Position. destruct there; exact Rest.
  - pose proof (proj1 subtract_entries) as Mark.
    rewrite (NativeUnrRun.kernel_tabled _ _ _ (NativeUnrMarks.table_entry_found _ _ _ _ Mark)).
    change (carries i u sigma (Running (NativeUnrSource.index_any kernel_layout (functors kernel_tables)
      (RLoc p) (RLoc q) Return) [] s) reqs out).
    unfold NativeUnrSource.index_any, sequel at 1. cbn [read load].
    eapply (carries_step _ _ _ _ (Action Access)); [reflexivity| |reflexivity|].
    { cbn [load NativeUnrMachine.step NativeUnrMachine.perform]. rewrite (map_fetch _ _ _ _ _ Map). reflexivity. }
    change (carries i u sigma (Running (obtain (RLoc q)
      (fun key => NativeUnrSource.with_order (functors kernel_tables) p
         (fun less => map_subscript kernel_layout less p key) Return)) [] s) reqs out).
    eapply schedule_index; [exact Key|]. unfold NativeUnrSource.with_order, sequel at 1.
    eapply scheduled_map; [exact Map|]. unfold map_subscript, sequel at 1.
    eapply scheduled_map; [exact Map|].
    rewrite Coerce. cbn [given NativeUnrSource.map_order fst T_terms i_order]. unfold done, sequel.
    rewrite Position. destruct there; exact Rest.
Qed.

(* The rank is shared by the tree, the source row and the returned
   reference. Only a successful structural change increments g. *)
Inductive term_change (E : platform) (c : nat) (p : place) (g : nat)
    (t : tree) (keys : list nat) (v : nat) :
    bool -> nat -> tree -> list nat -> nat -> ending hrv -> ending rv -> list request -> Prop :=
| TermPresent : forall j b, stands keys v j true -> nth_error (cells t) j = Some b ->
    term_change E c p g t keys v false c t keys g
      (Normal (HLoc (mapped_spot b))) (Normal (RLoc (referenced_term p g j))) []
| TermInserted : forall j b t', stands keys v j false -> serve E c 0 term_need = None ->
    rows t' = insert_at j (V_index v,V_wide 0) (rows t) ->
    cells t' = insert_at j b (cells t) -> nth_error (cells t') j = Some b ->
    term_change E c p g t keys v false (S c) t' (insert_at j v keys) (S g)
      (Normal (HLoc (mapped_spot b))) (Normal (RLoc (referenced_term p (S g) j))) [(c,0,term_need)]
| TermRefused : forall j e, stands keys v j false -> serve E c 0 term_need = Some e ->
    term_change E c p g t keys v false (S c) t keys g (Thrown e) (Thrown e) [(c,0,term_need)]
| TermAbsent : forall j, stands keys v j false ->
    term_change E c p g t keys v true c t keys g
      (Normal (HVal (VBool false))) (Normal (RVal (VSize 0))) []
| TermErased : forall j b t', stands keys v j true -> nth_error (cells t) j = Some b ->
    rows t' = remove_at j (rows t) -> Permutation (b :: cells t') (cells t) ->
    term_change E c p g t keys v true c t' (remove_at j keys) (S g)
      (Normal (HVal (VBool true))) (Normal (RVal (VSize 1))) [].

Definition term_effect E c p g t keys ix erase h cq gq ns full physical :=
  memory (autos full) = memory (autos h) /\ next (autos h) <= next (autos full) /\
  operation full = operation h /\ asked full = asked h /\
  exists f t' keys' g' r, next (client full) = f /\
    natural_table T_terms full cq gq t' keys' /\
    term_change E c p g t keys ix erase f t' keys' g' physical r (wanted ns).

(* Specialize the two natural-order member contracts before their
   agreement corollary forgets the rank and the changed generation. *)
Lemma term_contract : forall E h cq gq t keys ix p g q (erase : bool),
  let c := next (client h) in
  let body := if erase then code_139 false T_terms (kernel_ops false T_terms) (Slot (at_cell cq)) (Auto q)
              else code_138 false T_terms (kernel_ops false T_terms) (Slot (at_cell cq)) (Auto q) in
  natural_table T_terms h cq gq t keys -> index_at h (Auto q) ix ->
  (erase = true -> rows_inert E t) ->
  twp E kernel_table body h (term_effect E c p g t keys ix erase h cq gq).
Proof.
  intros E h cq gq t keys ix p g q erase c body Table Key Inert.
  destruct erase.
  - eapply NativeUnrTableValues.twp_mono; [exact (erase_natural E T_terms h cq gq t keys (Auto q) ix Table Key (Inert eq_refl))|].
    intros ns full physical (-> & Same & Autos & Later & Op & Part & Next & j & Result).
    split; [exact Autos|]. split; [exact Later|]. split; [exact Op|]. split; [exact Part|].
    destruct Result as [(Rank & -> & Blocks)|(b & t' & Rank & At & -> & Tbl & Rows & Cells & _)].
    + exists c,t,keys,g,(Normal (RVal (VSize 0))). split; [now rewrite Same|].
      split; [|exact (TermAbsent _ _ _ _ _ _ _ _ Rank)].
      apply (natural_blocks _ h); [|exact Table].
      destruct (blocks full) as [B' m'], (blocks h) as [B m]. cbn [memory next] in Blocks, Next. now subst.
    + exists c,t',(remove_at j keys),(S g),(Normal (RVal (VSize 1))).
      split; [now rewrite Same|]. split; [exact Tbl|].
      exact (TermErased _ _ _ _ _ _ _ _ _ _ Rank At Rows Cells).
  - eapply NativeUnrTableValues.twp_mono; [exact (subscript_blank E T_terms h cq gq t keys (Auto q) ix
      (V_wide 0) Table Key eq_refl)|].
    intros ns full physical (Autos & Later & Op & Part & j & Result).
    split; [exact Autos|]. split; [exact Later|]. split; [exact Op|]. split; [exact Part|].
    destruct Result as [(b & Rank & At & -> & Same & Blocks & ->)|(Rank & -> & Same & Put)].
    + exists c,t,keys,g,(Normal (RLoc (referenced_term p g j))). split; [now rewrite Same|].
      split; [exact (natural_blocks _ _ _ _ _ _ _ Blocks Table)|].
      exact (TermPresent _ _ _ _ _ _ _ _ _ Rank At).
    + destruct (serve E (next (client h)) 0 term_need) as [e|] eqn:Serve.
      * destruct Put as (-> & Blocks). exists (S c),t,keys,g,(Thrown e).
        split; [now rewrite Same|]. split; [exact (natural_blocks _ _ _ _ _ _ _ Blocks Table)|].
        exact (TermRefused _ _ _ _ _ _ _ _ _ Rank Serve).
      * destruct Put as (-> & _ & _ & _ & t' & Tbl & Rows & Cells).
        exists (S c),t',(insert_at j ix keys),(S g),(Normal (RLoc (referenced_term p (S g) j))).
        split; [now rewrite Same|]. split; [exact Tbl|].
        refine (TermInserted _ _ _ _ _ _ _ _ _ _ Rank Serve Rows Cells _).
        rewrite Cells. apply NativeCxxMaps.nth_insert_at.
        rewrite <- (indexed_length _ _ (proj1 (proj1 (proj2 (proj2 (proj2 Table)))))).
        exact (proj1 Rank).
Qed.

Lemma term_physical : forall E erase M c B m op part cq gq t keys ix p g q,
  let h := HStore (State [] c) (State M c) (State B m) op part in
  natural_table T_terms h cq gq t keys -> NativeCxxLogic.below c M ->
  fetch M q = Some (V_index ix) -> fits_index ix -> (erase = true -> rows_inert E t) ->
  exists events ns full physical,
    truns E kernel_special (term_start erase M c B m op part cq q) events ns
      (lands TReturn [] full physical) /\
    Forall defined events /\ term_effect E c p g t keys ix erase h cq gq ns full physical.
Proof.
  intros E erase M c B m op part cq gq t keys ix p g q h Table Low Read Fit Inert.
  assert (Key : index_at h (Auto q) ix).
  { split; [exact (NativeCxxLogic.fetch_root _ _ _ _ Read Low)|].
    split; [reflexivity|]. exact (conj Fit Read). }
  pose proof (term_contract E h cq gq t keys ix p g q erase Table Key Inert) as Body.
  set (Q := term_effect E c p g t keys ix erase h cq gq).
  unshelve epose proof (table_called E false T_terms (term_id erase)
    [HLoc (Slot (at_cell cq)); HLoc (Auto q)] _ h Q TReturn []
    (fun ns y => exists full physical, y = lands TReturn [] full physical /\ Q ns full physical)
    ltac:(destruct erase; reflexivity)
    _ Body) as Real.
  1: { destruct erase; [apply enters_139|apply enters_138]. }
  specialize (Real ltac:(intros ns full physical Done; apply reach_here; rewrite app_nil_r;
    exists full,physical; split; [reflexivity|exact Done])).
  destruct Real as (es & ns & y & Steps & Defined & full & physical & -> & Paid).
  exists es,ns,full,physical. exact (conj Steps (conj Defined Paid)).
Qed.
