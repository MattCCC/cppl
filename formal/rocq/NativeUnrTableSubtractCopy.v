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
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTableBirth NativeUnrTableArguments NativeUnrTablePathStep NativeUnrTableRegistrationHost NativeUnrTableSubtractCalls
  NativeUnrTableSubtractBridge NativeUnrTableSubtractReference NativeUnrTableSubtractDispatch NativeUnrTableClientPath NativeUnrTableRegistrationConstrain.
From CppL Require Import NativeUnrTableSubtractLoop NativeUnrTableSubtractResult NativeUnrTableRangeSteps.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require Import NativeUnrTableSubtractText NativeUnrTableSubtractRange.
From CppL Require NativeUnrTableParked NativeUnrTableLibrary NativeUnrTableClone NativeKernelOrderedTableCopy
  NativeKernelOrderedTableRotate LinearCanonical NativeUnrTableEnds.
Import BodySteps.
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


Local Abbreviation converted x y := (NativeCxxInteger.convert (KI 128) (x-y)).
Local Abbreviation fits x y := (NativeCxxInteger.in_kind (KI 128) (x-y)).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event NativeUnrBufferEndpoint.stepP).
Local Abbreviation charged := NativeUnrTableStack.charged.

(* Establish the new local header from the physical tree returned by
   the copy constructor. Its node sequence is a fresh no-duplicate
   interval, including for the empty tree. *)
Lemma local_header : forall h t rs,
  holds_terms (memory (blocks h)) t rs -> NoDup (cells t) ->
  NativeCxxLogic.below (next (blocks h)) (memory (blocks h)) ->
  natural_table T_terms (placed (table_object t) h) (next (blocks h)) 0 t (map fst rs).
Proof.
  intros * (Nodes & Heights & Balance & Rows & Fit & Inc) Unique Low.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - split; [apply NativeCxxHeapLogic.lookup_cons_eq|].
    split; [exact (NativeKernelOrderedTableRotate.nodes_in_cons _ _ _ _ _ Nodes Low)|].
    split; [|exact (conj Heights Balance)]. constructor; [|exact Unique].
    intro In. destruct (NativeKernelOrderedTableRotate.nodes_in_cells _ _ _ _ Nodes In) as [cl Get].
    exact (Nat.lt_irrefl _ (Low _ _ Get)).
  - split.
    + split; [exact (terms_indexed _ _ Rows)|]. split.
      * exact (proj1 (sorted_mapped _ _ fst (fun a b => fst a < fst b) lt rs
          (fun _ _ => iff_refl _)) Inc).
      * apply Forall_map. unfold rows_fit in Fit. apply every_forall in Fit.
        eapply Forall_impl; [|exact Fit]. intros r [Key _]. exact Key.
    + cbn [placed blocks memory next]. apply NativeCxxLogic.below_cons.
      * exact (NativeCxxLogic.below_later _ _ _ Low (Nat.le_succ_diag_r _)).
      * apply Nat.lt_succ_diag_r.
Qed.

Definition take_header (r : hrv) :=
  match r with
  | HVal (VObj _ [(_,VMap _ _ _ [(root,_)]);_]) =>
      TPlace (VObj s_table [(s_root,root)]) (fun q => TReturn (HLoc (Slot (at_cell q))))
  | _ => TStuck Access
  end.
Definition copy_start h lhs :=
  TRunning (NativeUnrTableLibrary.into NativeUnrTableSource.kernel_shape kernel_layout false
    (RClass C_Expression) (HLoc lhs) (fun v => TReturn (HVal v))) [TCaller take_header] h.
Definition ready_header h cq :=
  TRunning (TReturn (HLoc (Slot (at_cell cq)))) [] h.

Definition copied_to E h vs t rs x final :=
  let n := next (client h) in
  exists es ns,
    truns E kernel_special (copy_start h vs) es ns final /\ Forall defined es /\
    requests es = flat_map (one_by_one E) (copy_questions n rs x) /\
    match copy_refusal E n rs x with
    | Some e => exists kept, final = TUnwound e [] kept /\
        next (client kept) = copied_clock n rs x /\ memory (blocks kept) = memory (blocks h)
    | None => exists full cq fresh,
        final = ready_header full cq /\ next (client full) = copied_clock n rs x /\
        NativeKernelOrderedTableCopy.copy_of t fresh /\
        natural_table T_terms full cq 0 fresh (map fst rs) /\ rows fresh = enc_terms rs
    end.

Lemma entered_header : forall E h t x,
  exists es, truns E kernel_special
    (TRunning (TReturn (HVal (expression_at t x))) [TCaller take_header] h)
    es [] (ready_header (placed (table_object t) h) (next (blocks h))).
Proof.
  intros. eexists. refine (TNext _ _ _ _ _ _ [] _ _ _); [reflexivity|].
  refine (TNext _ _ _ _ _ [] _ _ _ _); [reflexivity|constructor].
Qed.

Theorem copy_result : forall E h vs t rs x,
  spot_fetch h vs = Some (expression_at t x) ->
  holds_terms (memory (blocks h)) t rs ->
  NativeCxxLogic.below (next (blocks h)) (memory (blocks h)) ->
  exists final, copied_to E h vs t rs x final.
Proof.
  intros * Get Held Low.
  destruct (NativeUnrTableParked.expression_object E h vs t rs x Get Held Low
    (fun v => TReturn (HVal v)) [TCaller take_header]) as
    (es & ns & y & Run & Safe & kept & r & -> & asked_for & Notes & Cost & Clock & Same & Later & Left).
  pose proof (table_run _ _ _ _ _ Run Safe ltac:(destruct r; exact I)) as Exec.
  assert (Bill : wanted ns = flat_map (one_by_one E) (copy_questions (next (client h)) rs x)).
  { rewrite Notes, wanted_app, wanted_looked, Cost. cbn [app]. unfold copy_questions.
    destruct (owns_storage (enc_expression rs x)); [cbn [flat_map one_by_one]; rewrite app_nil_r|]; reflexivity. }
  assert (Refusal : serve E (next (client h)) 0 (copy_needs (enc_expression rs x)) =
     copy_refusal E (next (client h)) rs x).
  { unfold copy_refusal. rewrite expression_owns. destruct rs; [rewrite expression_needs|]; reflexivity. }
  unfold expression_left in Left. rewrite Refusal in Left.
  destruct (copy_refusal E (next (client h)) rs x) as [err|] eqn:Serve.
  - destruct Left as (-> & Undo & _).
    assert (Resume : truns E kernel_special (TUnwound err [TCaller take_header] kept)
      [Action Unwind] [] (TUnwound err [] kept)).
    { refine (TNext _ _ _ _ _ [] [] _ _ _); [reflexivity|constructor]. }
    pose proof (truns_trans _ _ _ _ _ _ _ _ _ Exec Resume) as All. rewrite app_nil_r in All.
    exists (TUnwound err [] kept),(es ++ [Action Unwind]),ns.
    split; [exact All|]. split; [exact (truns_defined _ _ _ _ _ _ All ltac:(discriminate))|].
    split; [exact (eq_trans (truns_questions _ _ _ _ _ _ All) Bill)|].
    rewrite Serve. exists kept. split; [reflexivity|]. split; [rewrite Clock; reflexivity|exact Undo].
  - destruct Left as (fresh & extra & -> & Copy & Fresh & Shape & Names & Seq & Time).
    destruct (entered_header E kept fresh x) as (tail & Place).
    pose proof (truns_trans _ _ _ _ _ _ _ _ _ Exec Place) as All. rewrite app_nil_r in All.
    exists (ready_header (placed (table_object fresh) kept) (next (blocks kept))),(es ++ tail),ns.
    split; [exact All|]. split; [exact (truns_defined _ _ _ _ _ _ All ltac:(discriminate))|].
    split; [exact (eq_trans (truns_questions _ _ _ _ _ _ All) Bill)|].
    rewrite Serve. exists (placed (table_object fresh) kept),(next (blocks kept)),fresh.
    split; [reflexivity|]. split; [cbn [placed client]; rewrite Clock; reflexivity|].
    split; [exact Copy|]. split; [|exact (proj1 (proj2 (proj2 (proj2 Fresh))))].
    apply local_header; [exact Fresh| |].
    + eapply Permutation_NoDup; [exact (NativeKernelOrderedTableCopy.preorder_cells _)|].
      rewrite Seq. apply seq_NoDup.
    + rewrite Time,Shape. rewrite Seq in Names.
      apply (NativeUnrTableClone.below_over (next (blocks h))); [exact Low|lia|].
      intros b In. exact (proj2 (NativeUnrTableClone.named _ _ _ _ Names In)).
Qed.

(* A donor with increasing keys cannot visit one node twice. The
   iterator's rank and the row obtained from that node agree. *)
Lemma unique_terms : forall M t rs, holds_terms M t rs -> NoDup (cells t).
Proof.
  intros * (Nodes & _ & _ & Rows & _ & Inc).
  pose proof (indexed_rise _ _ (terms_indexed _ _ Rows)
    (proj1 (sorted_mapped _ _ fst (fun a b => fst a < fst b) lt rs
      (fun _ _ => iff_refl _)) Inc)) as Sorted.
  assert (Unique : NoDup (rows t)).
  { clear - Sorted. induction Sorted as [|r l _ IH All]; constructor; [|exact IH].
    intro Happens. exact (Z.lt_irrefl _ (proj1 (Forall_forall _ _) All r Happens)). }
  apply NoDup_nth_error. intros j k Inj Same.
  destruct (nth_error (cells t) j) as [node|] eqn:Here; [|apply nth_error_None in Here; lia].
  destruct (nodes_row _ _ _ _ _ Nodes Here) as (x & y & Left & Read).
  destruct (nodes_row _ _ _ _ _ Nodes (eq_sym Same)) as (w & z & Right & Also).
  rewrite Read in Also. injection Also as -> ->.
  apply (proj1 (NoDup_nth_error _) Unique); [rewrite NativeUnrTableInsert.rows_cells; exact Inj|].
  now rewrite Left, Right.
Qed.

Lemma held_table : forall h cq gen t keys rs,
  natural_table T_terms h cq gen t keys -> rows t = enc_terms rs -> rows_fit rs ->
  holds_terms (memory (blocks h)) t rs.
Proof.
  intros * (_ & _ & (_ & Nodes & _ & Levels & Balance) & (Index & Sorted & _) & _) Rows Fit.
  split; [exact Nodes|]. split; [exact Levels|]. split; [exact Balance|].
  split; [exact Rows|]. split; [exact Fit|].
  pose proof (terms_indexed _ _ Rows) as Keys.
  unfold indexed in Keys, Index. rewrite Index in Keys.
  assert (Same : keys = map fst rs).
  { clear - Keys. remember (map fst rs) as ns. clear Heqns. revert ns Keys.
    induction keys as [|v ks IH]; intros [|w ws] Keys; try discriminate; [reflexivity|].
    injection Keys as Eq Tail. apply Nat2Z.inj in Eq. now rewrite Eq,(IH _ Tail). }
  apply (proj2 (sorted_mapped _ _ fst (fun a b => fst a < fst b) lt rs (fun _ _ => iff_refl _))).
  now rewrite <- Same.
Qed.
