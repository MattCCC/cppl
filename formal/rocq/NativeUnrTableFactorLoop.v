From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxSemantics
  NativeCxxMachine NativeCxxPlatform NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelLinearState NativeKernelOrderedTable NativeUnrTarget NativeUnrMachine NativeUnrLibrary
  NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers NativeUnrPlatforms
  NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableTree NativeUnrTablePickedHost
  NativeUnrTablePicks NativeUnrTableStored NativeUnrTableOrigin NativeUnrTableOwnership
  NativeUnrTableBufferFrame NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAgreement
  NativeUnrTableClientPath NativeUnrTableAlive NativeUnrTableReceivers NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableRequests NativeUnrTableRevisit.
From CppL Require NativeCxxLogic NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferSource.
From CppL Require Import NativeUnrTableNaturalInsert NativeUnrTableRegistrationInput
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationHost NativeUnrTableSites
  NativeUnrTableSubtractReference NativeUnrTableSubtractText NativeUnrTableInitialBuilder
  NativeUnrTableConstraintReturn NativeUnrTableArguments NativeUnrTableCacheMiss.
From CppL Require Import NativeUnrTableAddressPath NativeUnrBufferJoin NativeUnrBufferStoreSites
  NativeUnrTableBuilderFrame NativeUnrTableSumCalls NativeUnrTableBirth.
From CppL Require NativeCxxHeapLogic NativeUnrBufferEvidence NativeUnrTableBuilder NativeUnrOpaque
  NativeUnrTableCacheTag NativeUnrTableCombination.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
From CppL Require Import NativeUnrTableExpressionFrame NativeUnrTableSave NativeUnrTableCopiedRows
  NativeUnrTablePickedHost NativeUnrTableSearch NativeUnrTableLogic.
From CppL Require NativeUnrTablePosted.
Local Abbreviation body := (walk segment event segment_step).

From CppL Require Import NativeUnrTableFactorSave NativeUnrTableVariableState
  NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit
  NativeUnrTableBuildPoly NativeUnrTableBuildMonomials NativeUnrTableBuildReturn
  NativeUnrTableFactorReturn NativeUnrTableLimitReturn NativeUnrTableBuildBoundary
  NativeUnrTablePathBorrow NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTableCompared
  NativeUnrTableLastCache NativeUnrTableQueries
  NativeUnrTableSecured NativeUnrTableRecorded NativeUnrTableRegistrationNext NativeUnrTablePickedPolicy.
From CppL Require NativeUnrTablePathValue NativeUnrTablePathState
  NativeKernelLinearValues NativeKernelLinearMembers NativeKernelLinear NativeUnrTablePathStep
  NativeUnrTablePathCoverage NativeUnrTableRegistrationPhysical NativeKernelInterface.
Local Opaque NativeUnrMarks.given_here NativeUnrMarks.table_here NativeUnrMarks.table_entry.

From CppL Require Import NativeUnrTableFactorBound NativeUnrTableFactorLimit NativeUnrTableFactorMiss NativeUnrTableBuildRead NativeUnrTableBuildBounded
  NativeUnrTableBuildWrapTools NativeUnrTableBuildFactor NativeUnrTableBuildFactorCalls
  NativeUnrTableBuildFactorResult NativeUnrTableFactorLookup NativeUnrTablePathBound
  NativeUnrTableRegistrationTerms NativeUnrTableRangeSteps.
From CppL Require NativeUnrTableAllocation NativeKernelLinearSteps NativeKernelLinearConstraints
  NativeKernelLinearValueModel NativeUnrTableInsert NativeUnrTableRegionUpdate NativeUnrTableSubtractCopy.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.declared_class.

Lemma routed_choice : forall (open_case : Prop) i init es z a V,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall dest tau own k K M c p g rows, calling (snd z) = Some dest ->
  lookup p M = Some (Cell g (enc_expression rows 0)) ->
  tracked_term open_case i init es z a V tau own (Choose k) K M c p rows ->
  tracked_term open_case i init es z a V tau own (k (turn (actual i) c)) K M (S c) p rows.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Lookup
    (pre & data & post & out & h & Cut & Beg & Tail & At & [Terms Known]).
  set (cmd := k (turn (actual i) c)).
  assert (Pick : client_trace (actual i) (Running (Choose k) K (State M c)) [Tick]
    (Running cmd K (State M (S c)))).
  { econstructor; [split;[reflexivity|intros;exact (conj I eq_refl)]|intros;reflexivity|constructor]. }
  destruct (client_from_trace _ _ _ _ _ _ _ _ _ _ _ _ _ At Pick) as (saved & Walk & Done).
  destruct (client_prefix _ _ _ Walk data out post z dest Tail End) as (q & rest & Parts & Steps & Rest).
  exists (pre ++ [Tick]),q,rest,out,saved.
  split;[now rewrite Cut,Parts,app_assoc|]. split;[exact (routed_join _ _ _ _ _ Beg Steps)|].
  split;[exact Rest|]. split;[exact Done|].
  split;[|exact (current_reads _ _ _ _ _ _ _ _ _ Known (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ out eq_refl) Walk))].
  refine (carried_terms _ _ _ Ready Ow Fit Earlier Prior pre data out [Tick] _ tau own h
    (Choose k) K M c tau saved cmd K M (S c) Beg Steps ltac:(rewrite Cut,Parts,!length_app;lia)
    eq_refl At Done _ Walk p g _ rows 0 Lookup Lookup Terms).
  apply (trace_course (mode := ClientOnly) i (turn (actual i))).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i)
    by (generalize (actual i);intros [];reflexivity).
  exact Pick.
Qed.

Definition coefficient_request open_case i init es z own M n a term ty f key d F w s poly g rows b idx tail amount :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let L := factor_cells M d w s poly g rows b idx in
  let next := after_factor (after_operand env (prepared_exit n) d w (Some tail)) in
  exists tau clock args, S d < b /\ fits_wide amount /\
    insert_arguments T_terms L 137 args (V_wide amount) (V_wide amount) /\
    tracked_term open_case i init es z a M tau own (factor_write d b args next) (Automatic b::K) L clock (S d) rows.

Lemma loop_coefficient : forall (open_case : Prop) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own M n a term ty f key d F w s poly j g rows b idx tail fs cf dest ds limits G r St,
  let N := expression_cells M d w s poly g rows 0 in let env := prepared_env a term ty n f key in
  let K := expression_stack d F in let ret := prepared_exit n in let k := factor_callback env ret d w j (Some tail) in
  calling (snd z) = Some dest -> NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  nth_error (fst poly) j = Some (fs,cf) -> fits_wide cf -> fits_index idx ->
  tracked_term open_case i init es z a M tau own (k (as_index idx)) K N b (S d) rows ->
  scalar_raised i init es z own M n F \/
  coefficient_request open_case i init es z own M n a term ty f key d F w s poly g rows b idx tail (Linear.centered w cf).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Below Builder Ty Width Pos Wide Index
    (pre & data & post & site & h & Cut & Beg & Tail & At & [Terms Known]).
  set (L := factor_cells M d w s poly g rows b idx).
  set (J := Automatic b :: K).
  set (next := after_factor (after_operand env ret d w (Some tail))).
  assert (Read : lookup (S d) N = Some (Cell g (enc_expression rows 0))) by apply NativeCxxHeapLogic.lookup_cons_eq.
  pose proof (running_below _ _ _ _ _ _ _ _ At _ _ Read) as Fresh.
  assert (Held : lookup (S d) L = Some (Cell g (enc_expression rows 0))).
  { unfold L,factor_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Read. }
  destruct w as [|w].
  { set (arg := RLoc (NativeCxxValue.member (NativeUnrTablePathValue.item_at d 0 j)
      NativeKernelLinear.F_coefficient)).
    right. exists tau,(S (S b)),[arg]. split;[exact Fresh|]. split;[exact Wide|]. split.
    { apply EmplaceLocal;[|exact (simple_wide _ Wide)].
      assert (Item : lookup d L = Some (Cell 0 (NativeUnrTablePathValue.read_object 0 s poly))).
      { unfold L,factor_cells,expression_cells.
        do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
      eapply NativeCxxLogic.fetch_member;[exact (NativeUnrTablePathValue.read_item _ _ _ _ _ _ _ _ Item Pos)|reflexivity]. }
    destruct (follow_terms_from i init es z Ready Ow Fit Earlier Prior pre data site post tau own h
      K N b (S d) g _ rows 0 (k (as_index idx)) (factor_write d b [arg] next) J L (S (S b)) [] dest
      Cut Beg Tail End At Read Held Terms (exact_write (actual i) M n a term ty f key d K 0 s poly g rows b idx
        (after_terms env ret d true) j tail Index)) as (prefix & D & suffix & live & Flow & Size & Begin & Remain & Here & Saved).
    exists prefix,D,suffix,site,live; exact (conj Size (conj Begin (conj Remain (conj Here (conj Saved
      (current_reads _ _ _ _ _ _ _ _ _ Known Flow)))))). }
  destruct (bounded_write (actual i) M n a term ty f key d K (S w) s poly g rows b idx
    (after_terms env ret d false) j tail cf fs Fresh Pos Wide Index) as (choose & Head & Both).
  destruct (follow_terms_from i init es z Ready Ow Fit Earlier Prior pre data site post tau own h K N b
    (S d) g _ rows 0 (k (as_index idx)) (Choose choose) J L (S b) [] dest Cut Beg Tail End At Read Held Terms Head)
    as (prefix & D & suffix & live & Flow & Size & Begin & Remain & Here & Saved).
  destruct (routed_choice open_case i init es z a M Ready Ow Fit Earlier Prior dest tau own choose J L (S b) (S d) g rows
    End Held ltac:(exists prefix,D,suffix,site,live; exact (conj Size (conj Begin (conj Remain (conj Here (conj Saved
      (current_reads _ _ _ _ _ _ _ _ _ Known Flow))))))))
    as (before & R & later & out & saved & Split & Start & Rem & Seen & [Stored Current]).
  destruct (Both (turn (actual i) (S b))) as (resume & Into & Back).
  set (cmd := choose (turn (actual i) (S b))) in *.
  destruct (expression_builder M a d ds limits G r St ty (S w) s poly g rows 0 Below Builder Ty)
    as [Model TypeAt].
  assert (Build : NativeKernelLinear.builder_at L a ds limits G r St).
  { destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Get].
    pose proof (NativeCxxLogic.fetch_root _ _ _ _ Get Below) as Low. change (a < d) in Low.
    apply builder_above;[exact Model|lia]. }
  assert (Typed : fetch L ty = Some (type_value (S w) s)).
  { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Below).
    unfold L,factor_cells. rewrite NativeCxxLogic.fetch_there by lia. exact TypeAt. }
  pose proof (running_below _ _ _ _ _ _ _ _ Seen) as Small.
  destruct (scalar_report (replying (environment i) (table_reply i (turn (actual i)))) true L (S (S (S b)))
    ty (S w) s cf (NativeCxxLogic.below_later _ _ _ Small (Nat.le_succ_diag_r _)) Typed Width Wide)
    as (clock & answer & Time & Good & Report).
  destruct (helper_synchronized i tau own saved cmd J L (S (S b)) resume clock answer a ds limits G r St 432 _
    Ow Fit Build Seen Time Into ltac:(vm_compute;reflexivity) Report)
    as (picks & kept & gap & Walk & Through & Exit & _).
  destruct (client_prefix _ _ _ Walk R out later z dest Rem End) as (nowAt & rest & Parts & Steps & Rest).
  assert (Whole : es = (before ++ gap) ++ rest) by now rewrite Split,Parts,app_assoc.
  destruct answer as [v|err].
  2: { left. exists picks,clock,err. split;[exact Good|].
       refine (advance_result i init es z picks own resume J L clock (Thrown err)
         (fun v => prepared_exit n (CReturn v)) F (State M clock) (Thrown err) [] dest End _ _).
       - eexists (before ++ gap),_,rest,out,kept.
         exact (conj Whole (conj (routed_join _ _ _ _ _ Start Steps) (conj Rest (conj eq_refl Exit)))).
       - apply pass_drop. apply pass_drop. apply pass_drop. apply resting. }
  cbn [scalar_reply] in Good. subst v.
  set (value := V_wide (Linear.centered (S w) cf)).
  assert (Physical : stored_terms (fst nowAt) (S d) rows).
  { exact (carried_terms _ _ _ Ready Ow Fit Earlier Prior before R out gap _ tau own saved cmd J L (S (S b))
      picks kept (resume (RVal value)) J L clock Start Steps ltac:(rewrite Split,Parts,!length_app;lia)
      eq_refl Seen Exit (proj1 Through) Walk (S d) g _ rows 0 Held Held Stored). }
  right. exists picks,clock,[RVal value]. split;[exact Fresh|].
  pose proof (NativeKernelLinearSteps.centered_wide _ _ _ Width Wide) as Center.
  split;[exact Center|]. split;[apply EmplaceValue;exact (simple_wide _ Center)|].
  destruct (follow_terms_from i init es z Ready Ow Fit Earlier Prior (before ++ gap) nowAt out rest picks own kept
    J L clock (S d) g _ rows 0 (resume (RVal value)) (factor_write d b [RVal value] next) J L clock [] dest
    Whole (routed_join _ _ _ _ _ Start Steps) Rest End Exit Held Held Physical (Back value clock))
    as (first & P & after & final & Flow2 & Cut2 & Beg2 & Rem2 & At2 & Stored2).
  exists first,P,after,out,final.
  refine (conj Cut2 (conj Beg2 (conj Rem2 (conj At2 (conj Stored2 _))))).
  exact (current_reads _ _ _ _ _ _ _ _ _ (current_reads _ _ _ _ _ _ _ _ _ Current
    (through_client _ _ _ _ _ _ _ _ Start (ex_intro _ out eq_refl) Walk)) Flow2).
Qed.

From CppL Require Import NativeUnrTablePathConvertText NativeUnrTableSubtractLoop.

Lemma coefficient_in_run : forall (open_case : Prop) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall own M n a term ty f key d F w s poly g rows b idx tail amount,
  let ps := insert_at (NativeKernelLinear.below_count idx rows) (idx,amount) rows in
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let next := after_operand env (prepared_exit n) d w (Some tail) in
  fits_index idx -> NativeKernelLinear.has_key idx rows = false ->
  LinearCanonical.increasing rows -> rows_fit rows ->
  coefficient_request open_case i init es z own M n a term ty f key d F w s poly g rows b idx tail amount ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  scalar_raised i init es z own M n F \/
  exists tau clock gen, tracked_term open_case i init es z a M tau own (next CNext) K
    (expression_cells M d w s poly gen ps 0) clock (S d) ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End. intros * Index Absent Sorted FitRows
    (tau & c & args & Fresh & Wide & Args & pre & data & suffix & site & h &
      Cut & Beg & Rem & At & (slot & tag & t & Addr & Stored & Rows) & Current).
  set (L := factor_cells M d w s poly g rows b idx) in *.
  set (p := terms (S d)) in *.
  set (top := Automatic b :: K) in *.
  set (cmd := factor_write d b args (after_factor next)) in *.
  set (start := at_host i tau own h cmd top) in *.
  set (dest := at_host i rho held mem op J) in *.
  set (x := (data,(A.outside false site start,0))) in *.
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At) as Mem.
  pose proof (proj2 (NativeUnrTableAllocation.numbered_run _ _ _ _ _ Beg)) as Low.
  assert (Kept : holds_terms (memory (space (fst data))) t rows).
  { destruct Stored as (_ & Nodes & _ & Height & Balance).
    exact (conj Nodes (conj Height (conj Balance (conj Rows (conj FitRows Sorted))))). }
  pose proof (NativeUnrTableSubtractCopy.local_header
    (HStore (State [] c) (State L c) (space (fst data)) (calls (fst data)) (claims (fst data)))
    t rows Kept (NativeUnrTableSubtractCopy.unique_terms _ _ _ Kept) Low) as Aligned.
  pose proof (proj1 (proj2 (proj2 (proj2 Aligned)))) as Keys.
  assert (Map : map_at T_terms (NativeKernelOrderedTable.rows t) g (State L c) p).
  { rewrite Rows. exists (enc_expression rows 0). split;[|split;[now left|reflexivity]].
    cbn [memory]. unfold L,factor_cells.
    rewrite NativeCxxHeapLogic.lookup_cons_ne by (change (S d <> b);lia). apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct suffix as [|e events].
  { assert (Eq : x = z) by now inversion Rem.
    rewrite <- Eq in End. change (Some start = Some dest) in End. unfold start,dest in End.
    injection End as E1 E2 E3 E4 E5. subst rho op J held mem.
    left. left. left. intros _ _ _ _. rewrite <- Eq,Mem.
    refine (AtNumericInsert _ _ _ _ T_terms slot tag t (map fst rows) g p (payload b) idx 137 args
      (V_wide amount) (V_wide amount) (after_factor next) Addr eq_refl eq_refl Stored Keys Map _ _ Index
      Args (wide_coerces _ Wide)).
    - split;[reflexivity|]. constructor;[eexists;reflexivity|constructor].
    - unfold L,factor_cells,fetch. change (root _) with b. rewrite NativeCxxHeapLogic.lookup_cons_eq. reflexivity. }
  assert (Call : calling (snd x) = Some start) by reflexivity.
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior pre data (snd x) tau own h top 137
    (inserting p (payload b) args) (after_factor next)
    ltac:(rewrite Cut,length_app;cbn [List.length];lia) Beg Call) as (_ & _ & View & _).
  rewrite Mem in View.
  destruct (member_until _ _ _ _ _ _ Rem Call End)
    as (from & trace & y & post & out & back & num & Found & Split & Head & Tail & Text & Back & Saved & Done & Time).
  specialize (Time (NativeUnrTablePosted.put_mode i tau own h (after_factor next) top L c 137 p
    (RLoc (payload b)::args) T_terms (NativeKernelOrderedTable.rows t) View (map_fetch _ _ _ _ _ Map))).
  subst num.
  pose proof (located_at (fst data) (actual i) tau own h 137
    (inserting p (payload b) args) (after_factor next) top p slot from eq_refl Addr Found) as Located.
  rewrite Located in Text.
  set (D := HStore (State [] c) (local_store from) (space (fst data)) (calls (fst data)) (claims (fst data))).
  assert (Natural : natural_table T_terms D slot tag t (map fst rows)).
  { exact (conj eq_refl (conj eq_refl (conj Stored (conj Keys Low)))). }
  destruct (insert_factor_segment i (turn (actual i)) tau own h (after_factor next) top
    M d w s poly g rows b idx c D slot tag t (map fst rows) args amount Fresh Index Wide
    Natural Kept Absent Args At)
    as (full & tree & keys' & gen & live & result & ns & body & Walk & Bill & _ & _ & _ & _ & Seen & New & Held).
  destruct (one_receipt _ _ _ Text eq_refl _ _ Walk eq_refl) as [_ Eq].
  injection Eq as E1 E2. subst out back.
  assert (Flow : terms_only i init pre (pre ++ trace)).
  { rewrite <- Located in Text. refine (through_member i init pre x start from trace _ _ tau own h top 137
      (inserting p (payload b) args) (after_factor next) terms_receiver Beg Call eq_refl _ Found Text).
    right. exists (S d). eexists. reflexivity. }
  assert (Whole : es = (pre ++ trace) ++ post) by now rewrite Cut,Split,app_assoc.
  right. destruct result as [v|err].
  2: { left. exists tau,(S c),err. split;[exact (serve_kind _ _ _ _ _ Bill)|].
       refine (advance_result i init es z tau own (after_factor next) top
         (factor_cells M d w s poly gen rows b idx) (S c) (Thrown err)
         (fun v => prepared_exit n (CReturn v)) F (State M (S c)) (Thrown err) [] dest End _ _).
       - eexists (pre ++ trace),y,post,_,live.
         exact (conj Whole (conj (routed_join _ _ _ _ _ Beg Head) (conj Tail (conj Back Seen)))).
       - apply pass_drop. apply pass_drop. apply pass_drop. apply resting. }
  right. exists tau,(S c),gen.
  set (P := factor_cells M d w s poly gen ps b idx).
  set (N := expression_cells M d w s poly gen ps 0).
  set (area := Site p slot (local_store from) (blocks full) (operation full) (asked full)).
  destruct y as [R Y]. cbn [snd] in Back. subst Y.
  assert (NewStored : stored_terms (fst R) (S d) ps).
  { cbn [fst] in Saved. rewrite Saved. exists slot,tag,tree.
    exact (conj Addr (conj (proj1 (proj2 (proj2 New))) (proj1 (proj2 (proj2 (proj2 Held)))))). }
  assert (Before : lookup (S d) P = Some (Cell gen (enc_expression ps 0))).
  { unfold P,factor_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
  destruct (follow_terms_from i init es z Ready Ow Fit Earlier Prior (pre ++ trace) R area post tau own live
    top P (S c) (S d) gen _ ps 0 (Leave (next CNext)) (next CNext) K N (S c) [] dest
    Whole (routed_join _ _ _ _ _ Beg Head) Tail End Seen Before (NativeCxxHeapLogic.lookup_cons_eq _ _ _)
    NewStored ltac:(apply pass_leave;apply resting)) as (prefix & Q & rest & final & NextFlow & Cut2 & Beg2 & Rem2 & At2 & Stored2).
  exists prefix,Q,rest,area,final.
  exact (conj Cut2 (conj Beg2 (conj Rem2 (conj At2 (conj Stored2
    (current_reads _ _ _ _ _ _ _ _ _ (current_through _ _ _ _ _ _ _ _ _ Current Flow) NextFlow)))))).
Qed.

From CppL Require NativeUnrTableBuildCacheExact.

Definition loop_key (open_case : Prop) M key w s poly :=
  open_case \/ (1 < List.length (fst poly) /\
    exists t, Normalize.read w s t = poly /\ NativeKernelLinearValues.key_fits (w,s,t) /\
      fetch M (at_cell key) = Some (enc_typed w s t)).

(* Multiple registrations may replace the variable table. At the actual
   save we need the last variable receipt and the two untouched fields. *)
Definition saved_fields i init a (start : list event) :=
  calls_before (reads_field (NativeCxxValue.member (at_cell a) F_values_)) i init a (List.length start) /\
  calls_before (reads_field (NativeCxxValue.member (at_cell a) F_divisions_)) i init a (List.length start).

Definition loop_saved (open_case : Prop) i init es z a own n F M d key s (poly : Normalize.poly) rows :=
  let x := snd poly in
  caller_read_at (Nat.pred fuel_bound) i init es z a own n F M rows x
    (fun _ _ R pre _ _ => exists start,
      through_calls i init start pre (cache_put a) /\ recorded_cache i init es z a R pre /\
      saved_model a M d key rows x (Nat.pred fuel_bound) fuel_bound R /\
      (open_case \/ exists ds limits G St t ts,
        Normalize.read 0 s t = poly /\ fetch M (at_cell key) = Some (enc_typed 0 s t) /\
        NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) St /\
        expr_same rows x (Linear.mkE ts x) /\
        NativeKernelLinear.builder_at R a ds limits G fuel_bound
          (Linear.with_value St 0 s t (Linear.mkE ts x)) /\
        saved_fields i init a start /\ Linear.sdivs St = [] /\
        variable_guard i init es z a (Linear.svarmap St) start /\
        Linear.svalues St = [] /\ rows_fit rows /\ fits_wide x)).

Lemma exact_loop_exit : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own M n F s poly term ty f key d tau clock gen rows,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let next := after_operand env (prepared_exit n) d 0 (Some []) in
  let L := expression_cells M d 0 s poly gen rows in
  value_frame a n F M -> save_input a d key M 0 s -> a < d ->
  fetch M ty = Some (type_value 0 s) -> fits_wide (snd poly) ->
  gathered_at prefix_rows a M 0 s poly (List.length (fst poly)) rows ->
  loop_key open_case M key 0 s poly -> Syntax.int_ty_ok 0 s = true ->
  tracked_term open_case i init es z a M tau own (next CNext) K (L 0%Z) clock (S d) rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  (cache_write i init es z (src held mem) a /\ open_case) \/ loop_saved open_case i init es z a own n F M d key s poly rows.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Frame Input Low Ty Wide
    (ds & limits & G & St & ts & Model & _ & _ & Run & Sorted & Perm & Fits) KeyInfo Valid
    (pre & data & suffix & site & h & Cut & Beg & Rem & At & [Terms Current]).
  set (cmd := after_read env (prepared_exit n) d).
  set (P := L (snd poly)).
  destruct (follow_terms_from i init es z Ready Ow Fit Earlier Prior pre data site suffix tau own h K
    (L 0%Z) clock (S d) gen _ rows (snd poly) (next CNext) cmd K P clock [] _ Cut Beg Rem End At
    (NativeCxxHeapLogic.lookup_cons_eq _ _ _) (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Terms
    (NativeUnrTableBuildCacheExact.exact_stored (actual i) M n a term ty f key d K 0 s poly gen rows clock
      (prepared_exit n) Wide))
    as (prefix & R & post & live & Flow & Split & Start & Tail & Seen & Stored).
  assert (Source : physical_expression (fst R) (State P clock) (S d) rows (snd poly)).
  { split;[apply NativeCxxLogic.fetch_here|].
    destruct Stored as (slot & stamp & tree & Find & Table & Rows).
    exists slot,stamp,tree. split;[exact Find|]. split;[exact Table|].
    destruct Table as (_ & Nodes & _ & Height & Balanced).
    exact (conj Nodes (conj Height (conj Balanced (conj Rows (conj Fits Sorted))))). }
  assert (Save : cmd = save_call a key (S d)
    (save_resume (expression_names env d) (fun u => Leave (prepared_exit n u)))).
  { exact (save_begin a ty term (at_cell (S n)) (at_cell f) key (at_cell d) (S d) (RClass 9%positive)
      (normalized_type (frame_env a term ty n)) (polynomial_type env) (fun u => Leave (prepared_exit n u))). }
  rewrite Save in Start,Tail,Seen.
  assert (Preserved : prefix = es -> cache_write i init es z (src held mem) a ->
      memory (src held mem) = P -> cache_write i init es z (src held mem) a /\ open_case).
  { intros <- Written Equal. split;[exact Written|].
    destruct (current_reads _ _ _ _ _ _ _ _ _ Current Flow) as [Open|[_ (Reads & Empty & _)]];[exact Open|].
    exfalso. refine (NativeUnrTableSystemResume.cache_not_written _ _ _ _ _ _ Ready Ow Fit Earlier Reads _ Written).
    rewrite Equal. unfold P,L,expression_cells.
    rewrite !NativeCxxLogic.fetch_there by (change (root (NativeCxxValue.member (at_cell a) F_values_)) with a;lia). exact Empty. }
  destruct (save_stored_in_run_with _ _ _ _ _ Ready Ow Fit Earlier Prior own M term ty n f key d F 0 s poly gen
    rows (snd poly) prefix R post site tau live clock rho held mem op J End Path Low Ty Input Split Start Tail Seen Source
    _ Preserved (fun start => start = prefix) eq_refl)
    as [Done|Later];[now left|right].
  destruct Later as [[Changed _]|(start & -> & Ended & Level & _)];[now left|right].
  refine (read_to_caller_at prefix (Nat.pred fuel_bound) _ _ _ _ _ _ _ _ _ _ _ _ d key _
    (Nat.le_refl _) End Frame Level Ended _).
  intros f' w' s' t' k' K' L' R' Stack Heap Move Update path who tick Returned Through Cache.
  exists prefix. split;[exact Through|]. split;[exact Cache|]. split;[exact Update|].
  destruct KeyInfo as [Open|(Many & t & Read & FitsKey & Key)];[now left|].
  destruct (current_reads _ _ _ _ _ _ _ _ _ Current Flow)
    as [Open|[Known (Reads & Empty & Divs & NoDiv)]];[now left|right].
  exists ds,limits,G,St,t,ts. split;[exact Read|]. split;[exact Key|]. split;[exact Model|].
  assert (Same : expr_same rows (snd poly) (Linear.mkE ts (snd poly)))
    by exact (conj Sorted (conj Perm eq_refl)).
  split;[exact Same|]. split.
  2: { split;[exact (conj Reads Divs)|].
       split;[exact (proj1 (empty_division_model _ _ _ _ _ _ _ Model) NoDiv)|].
       split;[exact (variable_guard_from _ _ _ _ _ _ _ _ _ _ _ _ Model Known)|].
       exact (conj (empty_cache_model _ _ _ _ _ _ _ Model Empty) (conj Fits Wide)). }
  refine (Update _ _ _ _ _ _ _ _ Model (proj1 Input) Key FitsKey Same Fits Wide _ Valid).
  split.
  - destruct (NativeKernelLinearValueModel.gathered_keeps (NativeKernelInterface.signature_of ds)
      (NativeKernelInterface.body_of ds) G (S (max_term_depth limits))
      (NativeUnrTableFreshTerms.constraints_only prefix_rows) 0 s (fst poly)
      (proj1 NativeUnrTablePathCoverage.accounted_empty) (List.length (fst poly)) St ts rows
      (conj Run (conj Sorted (conj Perm Fits)))) as (Consistent & _ & Keys).
    exact (LinearConsistency.each_var_bounded _ _ _ _ _ Consistent Keys).
  - rewrite Read. destruct (fst poly) as [|[parts cf] [|p ms]];try (cbn in Many;lia).
    now left.
Qed.

From CppL Require Import NativeUnrTableWrapRegistration NativeUnrTableBuildWrapBound
  NativeUnrTableBuildWrapInsert NativeUnrTablePathWrapTerm NativeUnrTableBuildWrapRange
  NativeUnrTableBuildPush NativeUnrTablePathGuard NativeUnrTableSubtractResult.
From CppL Require NativeUnrTablePathWrapText NativeUnrTableFreshTerms.
From Stdlib Require Permutation.
Local Abbreviation neg_mod := NativeUnrTablePathWrapText.negative_modulus.


Definition wrap_retained (open_case : Prop) i init es z a (origin : list event) (ps : list (nat * Z)) St :=
  NativeUnrTablePathCoverage.cache_room 0 St /\
  Forall (fun j => j < List.length (Linear.svars St)) (map fst ps) /\
  (open_case \/ saved_fields i init a origin /\ Linear.svalues St = [] /\
    Linear.sdivs St = [] /\ variable_guard i init es z a (Linear.svarmap St) origin).

Lemma saved_fields_through : forall i init es z a keys pre later,
  saved_fields i init a pre -> variable_guard i init es z a keys pre ->
  terms_only i init pre later ->
  saved_fields i init a later /\ variable_guard i init es z a keys later.
Proof.
  intros * [Read See] Known Flow. split.
  - split;[exact (other_fields _ _ _ _ Flow a F_values_ ltac:(discriminate) Read)|
           exact (other_fields _ _ _ _ Flow a F_divisions_ ltac:(discriminate) See)].
  - intros state vt Eq Table node Life After. apply (Known state vt Eq Table node Life).
    exact (field_since_join _ _ _ _ _ _ _ (variable_interval _ _ _ _ _ Flow) After).
Qed.

Lemma no_scalar_raised : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall dest own M n F, calling (snd z) = Some dest -> ~ scalar_raised i init es z own M n F.
Proof.
  intros * Ready Ow Fit Earlier. intros * End (tau & c & err & Kind & Past).
  exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Kind Past).
Qed.

Definition wrap_exit_rows open_case i init es z a own M n term ty f key d F w s poly ps :=
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let ret := after_range env (prepared_exit n) d in let x := Linear.centered w (snd poly) in
  (exists tau N c,
    value_released i init es z a own n F M tau N c
      (Normal (diagnostic_value NativeUnrTablePathMove.full_message))) \/
  exists cl tau b lo hi c ds limits G St v g k,
    let U := update a cl M in let ix := List.length (Linear.svars St) in
    let ys := ps ++ [(ix,neg_mod w)] in
    let L := wrap_frame U d w s poly g ys x b lo hi ix in let J := registration_stack b K in
    S d < b /\ 0 < ix /\ fits_index ix /\ NativeKernelLinear.machine_width w /\
    NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound)
      (with_wrap St w s v (Linear.mkE ps x)) /\
    wrap_continues i b J K ret k /\ (exists prefix, wrap_retained open_case i init es z a prefix ps St /\
    limit_item prefix i init es z a L c (S d) ty k J ys tau own g).

Lemma wrap_limit_rows : forall (open_case : Prop) origin i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall own M n term ty f key d F w s poly p amount more rho held mem cmd J,
  let ps := (p,amount)::more in
  calling (snd z) = Some (at_host i rho held mem cmd J) ->
  value_frame a n F M -> save_input a d key M w s -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true -> w <> 0 ->
  wrap_received_rows (wrap_retained open_case i init es z a origin ps) origin i init es z a own M n term ty f key d F w s poly ps ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  wrap_exit_rows open_case i init es z a own M n term ty f key d F w s poly ps.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Frame Input Other Ty OK Nonzero Response.
  destruct Input as (_ & Below & ds0 & limits0 & G0 & St0 & t & Builder & _).
  pose proof (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder) as Same.
  pose proof (NativeKernelLinearConstraints.builder_level _ _ _ _ _ _ _ Builder) as Level.
  destruct Response as [(tau & c & Full)|[Fail|(cl & [Err|Next])]].
  - right;left. exists tau,M,c.
    exact (prepared_to_caller _ _ _ _ _ _ _ _ _ _ _ _ _ _ End Frame Same Level Full).
  - exfalso. exact (no_scalar_raised _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ End Fail).
  - exfalso. exact (no_scalar_raised _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ End (proj1 Err)).
  - destruct Next as (tau & b & lo & hi & pre & data & site & rest & h & c & ds & limits &
      G & St & v & g & k & Flow & Cut & Beg & Tail & At & Fresh & Index & Valid & Width & Model & Table & After & Extra).
    set (U := update a cl M) in *.
    set (ix := List.length (Linear.svars St)) in *.
    set (x := Linear.centered w (snd poly)) in *.
    set (ys := ps ++ [(ix,neg_mod w)]).
    set (L := wrap_frame U d w s poly g ys x b lo hi ix).
    set (K := registration_stack b (expression_stack d F)).
    assert (Typed : fetch U ty = Some (type_value w s)).
    { unfold U,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Other. exact Ty. }
    pose proof (wrap_type_read U d b w s poly g ys x lo hi ix ty
      (NativeCxxHeapLogic.below_update _ _ a cl Below) Fresh Typed) as Read.
    assert (Field : lookup (S d) L = Some (Cell g (enc_expression ys x))).
    { unfold L,wrap_frame,registration_cells,range_cells,wrap_index.
      rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. apply NativeCxxHeapLogic.lookup_cons_eq. }
    destruct (limit_in_run i init es z Ready Ow Fit Earlier Prior pre data site rest tau own h K L c a
      (S d) ty k g p amount (more ++ [(ix,neg_mod w)]) x w s rho held mem cmd J Cut Beg Tail End At Field Table
      Read OK Nonzero) as [Done|Item];[now left|].
    right;right. exists cl,tau,b,lo,hi,c,ds,limits,G,St,v,g,k.
    split;[exact Fresh|]. split;[exact Index|]. split;[exact Valid|]. split;[exact Width|].
    split;[exact Model|]. split;[exact After|].
    exists pre. split;[|exact Item]. destruct Extra as (Room & Keys & Status).
    split;[exact Room|]. split;[exact Keys|].
    destruct Status as [Open|(Fields & Empty & Divs & Known)];[now left|right].
    destruct (saved_fields_through _ _ _ _ _ _ _ _ Fields Known Flow) as [Current Vars].
    exact (conj Current (conj Empty (conj Divs Vars))).
Qed.

Lemma finite_loop_exit : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  forall own M n F w s poly term ty f key d tau clock gen rows,
  let env := prepared_env a term ty n f key in let K := expression_stack d F in
  let next := after_operand env (prepared_exit n) d (S w) (Some []) in
  value_frame a n F M -> save_input a d key M (S w) s ->
  NativeUnrTableFreshTerms.normalized_slot f M -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value (S w) s) -> Syntax.int_ty_ok (S w) s = true ->
  fits_wide (snd poly) -> 0 < List.length (fst poly) ->
  gathered_at prefix_rows a M (S w) s poly (List.length (fst poly)) rows ->
  tracked_term open_case i init es z a M tau own (next CNext) K (expression_cells M d (S w) s poly gen rows 0)
    clock (S d) rows ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  wrap_exit_rows open_case i init es z a own M n term ty f key d F (S w) s poly rows.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End.
  intros * Frame Input Norm Low Away Ty Valid Wide Nonempty
    (ds & limits & G & St & ts & Builder & Paid & Room & Gather)
    (pre & data & post & out & h & Cut & Beg & Rem & At & [Terms Current]).
  pose proof (proj1 (proj2 Input)) as Small.
  pose proof (NativeKernelLinearValueModel.gathered_bound _ _ _ _
              (NativeUnrTableFreshTerms.constraints_only prefix_rows) _ _ _
    (proj1 NativeUnrTablePathCoverage.accounted_empty) _ _ _ _ Gather) as Indices.
  destruct rows as [|[ix amount] more].
  { destruct (NativeKernelLinearValueModel.gathered_keeps _ _ _ _
              (NativeUnrTableFreshTerms.constraints_only prefix_rows) _ _ _
      (proj1 NativeUnrTablePathCoverage.accounted_empty) _ _ _ _ Gather) as (_ & _ & Pairs).
    rewrite firstn_all in Pairs. destruct Gather as (_ & _ & Perm & _).
    apply Permutation.Permutation_nil in Perm. subst ts.
    destruct (fst poly);[cbn in Nonempty;lia|inversion Pairs]. }
  set (ps := (ix,amount)::more) in *.
  destruct Gather as (_ & Inc & _ & Fits). pose proof (ordered_keys ps Inc Fits) as Keys.
  assert (Index : 0 < List.length (Linear.svars St)).
  { pose proof (proj1 Indices) as Key. change (ix < List.length (Linear.svars St)) in Key. lia. }
  assert (Keep : wrap_retained open_case i init es z a pre ps St).
  { split;[exact Room|]. split.
    - apply Forall_map. apply every_forall in Indices. exact Indices.
    - destruct Current as [Open|[Known (Reads & Empty & Divs & NoDiv)]];[now left|right].
      split;[exact (conj Reads Divs)|]. split;[exact (empty_cache_model _ _ _ _ _ _ _ Builder Empty)|].
      split;[exact (proj1 (empty_division_model _ _ _ _ _ _ _ Builder) NoDiv)|].
      exact (variable_guard_from _ _ _ _ _ _ _ _ _ _ _ _ Builder Known). }
  destruct (centered_rows _ _ _ _ Ready Ow Fit Earlier Prior pre data out post tau own h M clock a
    term ty n f key d F (S w) s poly gen ix amount more ds limits G _ St rho held mem op J
    Cut Beg Rem End At Terms Small Builder Ty Valid Wide) as [Done|[Fail|Item]].
  - now left.
  - exfalso. exact (no_scalar_raised _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ End Fail).
  - destruct (wrap_rows_in_run pre _ _ _ _ Ready Ow Fit Earlier Prior a own M n term ty f key d F
      (S w) s poly gen ix amount more rho held mem op J End Low Small Ty Valid (Nat.neq_succ_0 _)
      Fits ltac:(exists ds,limits,G,St;exact (conj Builder Indices)) Item) as [Done|Returned];[now left|].
    destruct (register_rows (wrap_retained open_case i init es z a pre ps) pre _ _ _ _ Ready Ow Fit Earlier Prior a own M n term ty f key d F
      (S w) s poly gen ps rho held mem op J End Low Small Ty Away Valid (Nat.neq_succ_0 _)
      ltac:(exists ds,limits,G,St;exact (conj Builder (conj Index Keep))) Keys Norm Returned)
      as [Done|Ask];[now left|].
    exact (wrap_limit_rows open_case pre _ _ _ _ a Ready Ow Fit Earlier Prior own M n term ty f key d F
      (S w) s poly ix amount more rho held mem op J End Frame Input Away Ty Valid (Nat.neq_succ_0 _)
      (wrap_reply_rows (wrap_retained open_case i init es z a pre ps) pre _ _ _ _ Ready Ow Fit Earlier Prior a own M n term ty f key d F
        (S w) s poly gen ps _ End Low (fun _ Held _ => proj1 (proj2 Held)) Keys Ask)).
Qed.

Definition loop_observed (stop : Prop -> Prop) open_case prefix_rows (finish : nat -> list (nat * Z) -> Prop -> Prop)
    (accept : nat -> Prop -> Prop) i init es z state a own M n F w s poly term ty f key d :=
  (field_write i init (List.length es) z a F_variables_ /\ open_case) \/
  (stop (rejected_at_limit i init es z a own M n F) \/
   exists j g rows c remaining,
     S j + remaining = List.length (fst poly) /\
     ((pending_expression i init es z /\ recorded_factor open_case prefix_rows i init es z a own M n F w s poly j g rows
        term ty f key d (term_locations d (S j) remaining) c) \/
      accept j (registered_bound open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d
       (term_locations d (S j) remaining) c))) \/
  (exists tau clock gen rows,
     let env := prepared_env a term ty n f key in
     let next := after_operand env (prepared_exit n) d w (Some []) in
     gathered_at prefix_rows a M w s poly (List.length (fst poly)) rows /\
     (w = 0 -> (cache_write i init es z state a /\ open_case) \/ loop_saved open_case i init es z a own n F M d key s poly rows) /\
     finish gen rows (tracked_term open_case i init es z a M tau own (next CNext) (expression_stack d F)
       (expression_cells M d w s poly gen rows 0) clock (S d) rows)).

Definition loop_cases := loop_observed (fun P => P).

Definition loop_until open_case prefix_rows := loop_cases open_case prefix_rows (fun _ _ P => P).

Definition loop_result prefix_rows := loop_until True prefix_rows (fun _ P => P).

Definition loop_continued open_case prefix_rows i init es z state a own M n F w s poly term ty f key d :=
  loop_until open_case prefix_rows (fun _ P => P) i init es z state a own M n F w s poly term ty f key d /\
  exists U, NativeKernelLinearMembers.moved a M U /\ save_input a d key U w s /\
    loop_until open_case prefix_rows (fun j P => selection_stop i init es z a own n F U w s poly j /\ P)
      i init es z state a own U n F w s poly term ty f key d.

Lemma loop_both : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own M n F w s poly term ty f key d,
  value_frame a n F M -> save_input a d key M w s -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  (exists t, Normalize.read w s t = poly) -> NativeKernelLinear.polynomial_fits w s poly ->
  forall remaining j g rows c, S j + remaining = List.length (fst poly) ->
  loop_key open_case M key w s poly ->
  next_factor_by (current_variables open_case i init es z a M) prefix_rows i init es z a own M n F w s poly j g rows term ty f key d
    (term_locations d (S j) remaining) c ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  loop_continued open_case prefix_rows i init es z (src held mem) a own M n F w s poly term ty f key d.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Frame Input Low Away Ty Valid Read Poly.
  assert (Here : forall W, save_input a d key W w s ->
    loop_until open_case prefix_rows (fun j P => selection_stop i init es z a own n F W w s poly j /\ P)
      i init es z (src held mem) a own W n F w s poly term ty f key d ->
    loop_continued open_case prefix_rows i init es z (src held mem) a own W n F w s poly term ty f key d).
  { intros W InW Done. split.
    - destruct Done as [Bad|[[Full|(j & g & rows & c & remaining & Size & [Pending|[_ Bound]])]|Finish]].
      + now left.
      + right;left;now left.
      + right;left;right. exists j,g,rows,c,remaining. exact (conj Size (or_introl Pending)).
      + right;left;right. exists j,g,rows,c,remaining. exact (conj Size (or_intror Bound)).
      + right;now right.
    - exists W. split;[|exact (conj InW Done)].
      destruct InW as (_ & _ & ds & limits & G & St & t & Builder & _).
      exact (NativeKernelLinearMembers.moved_refl _ _ _ _ _ _ _ Builder). }
  intro remaining. revert M Frame Input Ty. induction remaining as [remaining IH] using lt_wf_ind.
  intros M0 Frame0 Input0 Ty0 j g rows c Size Key0 Tracked.
  pose proof (next_factor_plain Tracked) as Next.
  set (tail := term_locations d (S j) remaining) in *.
  assert (Continue : forall M, value_frame a n F M -> save_input a d key M w s ->
    fetch M ty = Some (type_value w s) ->
    loop_key open_case M key w s poly ->
    factor_index open_case prefix_rows i init es z a own M n F w s poly j g rows term ty f key d tail c ->
    row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
    loop_continued open_case prefix_rows i init es z (src held mem) a own M n F w s poly term ty f key d).
  { intros M Frame Input Ty KeyInfo Found.
    destruct Found as (tau & b & idx & fs & cf & Pos & Time & Index & Absent & Gather & Resume).
    destruct Next as (pre & data & site & tau0 & h & suffix & parts & factor & _ & _ & _ & _ & _ &
        _ & _ & _ & _ & ds0 & limits0 & G0 & St0 & ts0 & _ & _ & _ & _ & Sorted & _ & FitRows).
    pose proof (proj1 (proj2 Input)) as Small.
    destruct (proj2 (proj2 Input)) as (ds & limits & G & St & t & Builder & _).
    destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly))) Pos) as (_ & _ & Residue & _).
    destruct (loop_coefficient open_case i init es z Ready Ow Fit Earlier Prior tau own M n a term ty f key d F
      w s poly j g rows b idx tail fs cf _ ds limits G _ St End Small Builder Ty Valid Pos
      (NativeKernelLinearSteps.residue_wide _ _ _ Valid Residue) Index Resume)
      as [Raised|Request].
    { exfalso. exact (no_scalar_raised _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ End Raised). }
    set (amount := Linear.centered w cf) in *.
    set (ps := insert_at (NativeKernelLinear.below_count idx rows) (idx,amount) rows) in *.
    destruct (coefficient_in_run open_case i init es z Ready Ow Fit Earlier Prior rho held mem op J End
      own M n a term ty f key d F w s poly g rows b idx tail amount Index Absent Sorted FitRows Request)
      as [Done|[Raised|(picks & clock & gen & Progress)]];[now left| |].
    { exfalso. exact (no_scalar_raised _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ End Raised). }
    assert (Growth : gathered_at prefix_rows a M w s poly (S j) ps).
    { destruct Gather as (ds' & limits' & G' & U & ts & Model & Rest).
      exists ds',limits',G',U,ts. split;[|exact Rest].
      exact (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _
        (NativeKernelLinearConstraints.builder_at_pop _ _ _ _ _ _ _ _ _ Model ltac:(lia)) Low). }
    destruct remaining as [|m].
    - replace (S j) with (List.length (fst poly)) in Growth by lia.
      enough (Finish : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
        (w = 0 -> (cache_write i init es z (src held mem) a /\ open_case) \/
          loop_saved open_case i init es z a own n F M d key s poly ps)).
      { destruct Finish as [Done|Return];[now left|right;apply (Here M Input);right;right].
        exists picks,clock,gen,ps. exact (conj Growth (conj Return Progress)). }
      destruct w as [|w];[|right;discriminate].
      destruct (exact_loop_exit open_case prefix_rows i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
        own M n F s poly term ty f key d picks clock gen ps Frame Input Low Ty
        (NativeKernelLinearSteps.residue_wide _ _ _ Valid (proj1 (proj2 Poly))) Growth KeyInfo Valid Progress)
        as [Done|Return];[now left|right;intros;exact Return].
    - destruct (nth_error (fst poly) (S j)) as [[fs' cf']|] eqn:Pos'.
      2: { apply nth_error_None in Pos'. lia. }
      destruct Progress as (prefix & D & post & out & live & Cut & Beg & Rem & At & [Terms Current]).
      apply (IH m (Nat.lt_succ_diag_r _) M Frame Input Ty (S j) gen ps clock ltac:(lia) KeyInfo).
      exact (next_factor_in_run prefix_rows i init es z Ready Ow Fit Earlier Prior a own M n F w s poly (S j) gen ps
        term ty f key d (term_locations d (S (S j)) m) clock prefix D out picks live post _ fs' cf'
        End Cut Beg Rem At Small Ty Read Pos' Growth Terms _ (fun later => current_reads _ _ _ _ _ _ _ _ later Current)). }
  rename M0 into M. rename Frame0 into Frame. rename Input0 into Input. rename Ty0 into Ty.
  pose proof (factor_search prefix_rows i init es z Ready Ow Fit Earlier Prior a own M n F w s poly
    j g rows term ty f key d tail c _ End Frame Input Low Away Valid Poly
    (current_variables open_case i init es z a M) (current_reads _ _ _ _ _ _ _) Tracked)
    as Lookup.
  destruct (lookup_in_run open_case prefix_rows i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    own M n F w s poly j g rows term ty f key d tail c Frame Input Low Valid Poly Next Lookup)
    as [Done|[Bad|[(ts & clk & err & Kind & Past & _)|[Found|Miss]]]];
    [now left|right;apply (Here M Input);now left| | |].
  { exfalso. exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End Kind Past). }
  2: { destruct (miss_in_run open_case prefix_rows i init es z a Ready Ow Fit Earlier Prior _ own M n F w s poly j g rows
         term ty f key d tail c End Frame Input Low Next Miss) as [Full|Resume].
       { right;apply (Here M Input);right;left;now left. }
       destruct (record_in_run open_case prefix_rows i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
         own M n F w s poly j g rows term ty f key d tail c Frame Low Away Valid Next Resume)
         as [Done|[Bad|Write]];[now left|right;apply (Here M Input);now left|].
       - pose proof (emplace_in_run open_case prefix_rows i init es z a Ready Ow Fit Earlier Prior _ own M n F w s poly j g rows
           term ty f key d tail c End Frame Low Write) as Stored.
         destruct (register_bound_in_run open_case prefix_rows i init es z a Ready Ow Fit Earlier Prior rho held mem op J End
           own M n F w s poly j g rows term ty f key d tail c Frame Low Next Stored)
           as [Done|[Pending|Bound]];[now left| |].
         + right;apply (Here M Input);right;left;right. exists j,g,rows,c,remaining.
           exact (conj Size (or_introl (conj Pending Stored))).
         + destruct (resume_registered open_case prefix_rows i init es z Ready Ow Fit Earlier Prior rho held mem op J a own M n F w s poly j g rows
             term ty f key d tail c End Frame Input Low Away Valid Poly Next Bound)
             as [Done|[Needed|(U & Moved & InU & Found)]];[now left| |].
           { right;apply (Here M Input);right;left;right. exists j,g,rows,c,remaining.
             exact (conj Size (or_intror (conj Needed Bound))). }
           assert (TyU : fetch U ty = Some (type_value w s)).
           { destruct Moved as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
             exact Ty. }
           assert (KeyU : loop_key open_case U key w s poly).
           { destruct Key0 as [Open|(Many & t & ReadKey & KeyFits & AtKey)];[now left|right].
             split;[exact Many|]. exists t. split;[exact ReadKey|]. split;[exact KeyFits|].
             destruct Moved as [cl ->]. unfold fetch. change (root (at_cell key)) with key.
             rewrite NativeCxxHeapLogic.lookup_update_other;[exact AtKey|].
             intros ->. destruct Input as (_ & _ & ds & limits & G & St & v & Builder & _).
             destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as [fields Get].
             rewrite AtKey in Get. discriminate. }
           destruct (Continue U (value_frame_moved _ _ _ _ _ Frame Moved) InU TyU KeyU Found)
             as [Done|[_ (W & [cl Eq] & Stop)]];[now left|right;split].
           * right;left;right. exists j,g,rows,c,remaining. exact (conj Size (or_intror Bound)).
           * exists W. split;[rewrite Eq;now apply NativeKernelLinearMembers.moved_step|exact Stop]. }
  exact (Continue M Frame Input Ty Key0 Found).
Qed.

Lemma loop_in_run : forall prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own M n F w s poly term ty f key d,
  value_frame a n F M -> save_input a d key M w s -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  (exists t, Normalize.read w s t = poly) -> NativeKernelLinear.polynomial_fits w s poly ->
  forall remaining j g rows c, S j + remaining = List.length (fst poly) ->
  next_factor prefix_rows i init es z a own M n F w s poly j g rows term ty f key d
    (term_locations d (S j) remaining) c ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  loop_result prefix_rows i init es z (src held mem) a own M n F w s poly term ty f key d.
Proof.
  intros prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Frame Input Low Away Ty Valid Read Poly.
  intros * Size Next.
  destruct (loop_both True prefix_rows i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    own M n F w s poly term ty f key d Frame Input Low Away Ty Valid Read Poly remaining j g rows c Size (or_introl I)
    ltac:(eapply next_factor_keep;[|exact Next];intros;now left))
    as [Done|[Original More]];[now left|now right].
Qed.



Definition loop_accounted open_case prefix_rows i init es z state a own M n F w s poly term ty f key d :=
  loop_until open_case prefix_rows (fun _ P => P) i init es z state a own M n F w s poly term ty f key d /\
  exists U, NativeKernelLinearMembers.moved a M U /\ save_input a d key U w s /\
    loop_cases open_case prefix_rows (fun _ rows P => P /\
      (w <> 0 -> wrap_exit_rows open_case i init es z a own U n term ty f key d F w s poly rows))
      (fun j P => selection_stop i init es z a own n F U w s poly j /\ P)
      i init es z state a own U n F w s poly term ty f key d.

Lemma loop_after_rows : forall (open_case : Prop) prefix_rows i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall rho held mem op J, calling (snd z) = Some (at_host i rho held mem op J) ->
  declaration_path i init es z (src held mem) a ->
  forall own M n F w s poly term ty f key d,
  value_frame a n F M -> save_input a d key M w s ->
  NativeUnrTableFreshTerms.normalized_slot f M -> a < d -> root ty <> a ->
  fetch M ty = Some (type_value w s) -> Syntax.int_ty_ok w s = true ->
  (exists t, Normalize.read w s t = poly) -> NativeKernelLinear.polynomial_fits w s poly ->
  forall remaining j g rows c, S j + remaining = List.length (fst poly) ->
  loop_key open_case M key w s poly ->
  next_factor_by (current_variables open_case i init es z a M) prefix_rows i init es z a own M n F w s poly j g rows term ty f key d
    (term_locations d (S j) remaining) c ->
  row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
  loop_accounted open_case prefix_rows i init es z (src held mem) a own M n F w s poly term ty f key d.
Proof.
  intros open_case prefix_rows. intros * Ready Ow Fit Earlier Prior. intros * End Path. intros * Frame Input Norm Low Away Ty Valid Read Poly.
  intros * Size KeyInfo Next.
  destruct (loop_both open_case prefix_rows i init es z a Ready Ow Fit Earlier Prior rho held mem op J End Path
    own M n F w s poly term ty f key d Frame Input Low Away Ty Valid Read Poly remaining j g rows c Size KeyInfo Next)
    as [Done|[Original (U & Move & InU & Outcome)]];[now left|].
  assert (Later : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
    loop_cases open_case prefix_rows (fun _ ps P => P /\
      (w <> 0 -> wrap_exit_rows open_case i init es z a own U n term ty f key d F w s poly ps))
      (fun j P => selection_stop i init es z a own n F U w s poly j /\ P)
      i init es z (src held mem) a own U n F w s poly term ty f key d).
  { destruct Outcome as [Bad|[Stopped|(tau & clock & gen & ps & Gather & Exact & Return)]].
    - right;now left.
    - right;right;now left.
    - assert (Reach : row_origin i init (List.length es) (fst (fst z)) op (src held mem) \/
        (w <> 0 -> wrap_exit_rows open_case i init es z a own U n term ty f key d F w s poly ps)).
      { destruct w as [|w];[right;contradiction|].
        assert (NormU : NativeUnrTableFreshTerms.normalized_slot f U).
        { destruct Move as [cl ->]. destruct Input as (_ & _ & ds & limits & G & St & t & Builder & _).
          destruct Norm as (t0 & Fits & Read0).
          exact (NativeUnrTableFreshTerms.normalized_slot_kept _ _ _ _ _ _ _ _ _ Builder Read0 Fits cl). }
        assert (TyU : fetch U ty = Some (type_value (S w) s)).
        { destruct Move as [cl ->]. unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away.
          exact Ty. }
        destruct (finite_loop_exit open_case prefix_rows _ _ _ _ a Ready Ow Fit Earlier Prior rho held mem op J End
          own U n F w s poly term ty f key d tau clock gen ps (value_frame_moved _ _ _ _ _ Frame Move)
          InU NormU Low Away TyU Valid (NativeKernelLinearSteps.residue_wide _ _ _ Valid (proj1 (proj2 Poly)))
          ltac:(lia) Gather Return) as [Done|Exit];[now left|right;intros _;exact Exit]. }
      destruct Reach as [Done|Exit];[now left|]. right;right;right.
      exists tau,clock,gen,ps. exact (conj Gather (conj Exact (conj Return Exit))). }
  destruct Later as [Done|Exit];[now left|]. right. split;[exact Original|]. exists U.
  exact (conj Move (conj InU Exit)).
Qed.

Definition loop_progress prefix_rows i init es z state a own M n F w poly route c amount :=
  progress_with prefix_rows (fun term ty f key d s _ =>
    loop_accounted True prefix_rows i init es z state a own M n F w s poly term ty f key d)
    i init es z state a own M n F w poly route c amount.
