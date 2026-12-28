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
From CppL Require Import NativeUnrTableSubtractResult NativeUnrTableSubtractText NativeUnrTableRangeSteps NativeUnrTableBuildEmpty.
From CppL Require NativeUnrTablePathRepeat NativeKernelSubtractDiagnostic.
From CppL Require NativeCxxFrames Linear Normalize NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableBuildPrefix NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixExit.
From CppL Require Import NativeUnrTableBuildPrefixFlow NativeUnrTableCache.
From CppL Require NativeUnrTablePathConvertScope NativeUnrTablePathValue NativeKernelPolynomial NativeKernelLinearValue NativeKernelLinearSteps.
From CppL Require Import NativeUnrTableBuildPoly NativeUnrTableBuildWrapTail NativeUnrTableBuildWrapRange.
From CppL Require Import NativeUnrTableBuildWrapProduct NativeUnrTableScaleMultiply NativeUnrTableBuildWrapSums.
From CppL Require Import NativeUnrTableBuildBounded NativeUnrTableBuildWrapTools NativeUnrTableDepth.
From CppL Require NativeUnrTablePathMove NativeUnrTableIndexGuard.
From CppL Require Import NativeUnrTableBuildRecord.
From CppL Require Import NativeUnrTableBuildPush NativeUnrTableSubtractLoop NativeUnrTablePathSingleton NativeUnrTableNaturalInsert NativeUnrTableSubtractCopy.
From CppL Require NativeKernelLogic NativeUnrTablePathWrapText NativeUnrTablePathWrapTerm.
Import BodySteps NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
Local Abbreviation diagnostic_cost := NativeUnrTablePathRepeat.diagnostic_cost.

Local Abbreviation fuel_place a := (NativeCxxValue.member (at_cell a) F_fuel_).
Local Abbreviation pushed_frame := NativeKernelLinearRanges.scope_object.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation frame_heap a M n := (memory (frame_at a M n true)).
Local Abbreviation diagnostic_clock := NativeUnrTablePathRepeat.diagnostic_clock.
Local Abbreviation sleeping a M n := (memory (frame_at a M n false)).


Local Abbreviation modulus := NativeUnrTablePathWrapText.negative_modulus.
Local Abbreviation answers := NativeUnrTablePathWrapTerm.reduced_rows.
Definition bounding := Eval vm_compute in match wrapped_terms with
  | SSeq _ tail => tail | _ => SSkip end.
Definition wrap_bound env d b ret :=
  run_statement subtract_kind None (variable_names env d b (wrap_index b)) bounding
    (fun _ => done CNext) (fun u => Leave (Leave (ret u))).
Definition wrap_table env d b ret w :=
  NativeUnrTablePathWrapTerm.reduced_call true (S d) (at_cell (wrap_index b))
    (modulus w) (fun _ => wrap_bound env d b ret).

Lemma wrap_operand : forall E M n a term ty f key d b ret K c w s,
  let env := prepared_env a term ty n f key in
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  passage E [] (Running (registered_wrap env d b ret) K (State M c))
    (Running (wrap_table env d b ret w) K (State M (S c))).
Proof.
  intros * Ty Width.
  pose proof (proj2 (NativeKernelLinear.wide_in_kind _)
     (NativeUnrTablePathWrapText.negative_modulus_fits _ Width)) as Wide.
  unfold modulus in Wide.
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
       (EMember (EId "expression" []) "terms") = true) by (vm_compute; reflexivity).
  expose_source; apply pass_order; intro digit; cbv beta; rewrite Mark.
  eapply NativeUnrTablePathConvertScope.arguments_in_order
    with (rs:=[RLoc (at_cell (wrap_index b));RVal (V_wide (modulus w))]).
  constructor; [intro k; apply resting|]. constructor; [|constructor]. intro k. expose_source.
  refine (passage_join E [] _ _ [] _
    (modulus_passage E (tick (State M c)) _ _ _ Ty Width _ K) _); cbn [ends]; expose_source.
  unfold NativeCxxInteger.negate.
  change (NativeCxxInteger.promote (KI 128)) with (Some (KI 128)).
  cbv beta iota. rewrite (NativeCxxInteger.represent_in_kind _ _ Wide). apply resting.
Qed.

(* Both the structured binding and the wrap index sit above expression.
   Lift a term replacement through each of them, including the refusal
   outcome where the table generation stays unchanged. *)
Lemma term_under : forall own h saved M n v N p g g' t' f,
  root p <> n ->
  term_saved own h saved ((n,v)::M) N p g g' t' ->
  map_at T_terms (rows t') g' (State N f) p ->
  exists U, N = (n,v)::U /\ term_saved own h saved M U p g g' t' /\
     map_at T_terms (rows t') g' (State U f) p.
Proof.
  intros * Other Store (cell0 & There & Rest).
  unfold term_saved,row_saved in *. destruct (Nat.eqb g' g).
  - destruct Store as [-> ->]. exists M. split; [reflexivity|]. split; [now split|].
    cbn [memory] in There. rewrite NativeCxxHeapLogic.lookup_cons_ne in There by exact Other.
    exists cell0. exact (conj There Rest).
  - destruct Store as [Write Put].
    destruct (NativeKernelLinearRanges.assign_below _ _ _ _ _ _ _ Other Put) as (U & SetU & ->).
    exists U. split; [reflexivity|]. split; [now split|].
    cbn [memory] in There. rewrite NativeCxxHeapLogic.lookup_cons_ne in There by exact Other.
    exists cell0. exact (conj There Rest).
Qed.

Definition wrap_frame M d w s poly g rs z b l h ix :=
  registration_cells (expression_cells M d w s poly g rs z) b l h ix.

Lemma wrap_replaced : forall M d w s poly g rs z b l h ix own old saved N g' t' ys f,
  S d < b ->
  term_saved own old saved (wrap_frame M d w s poly g rs z b l h ix)
     N (result_terms (S d)) g g' t' ->
  map_at T_terms (rows t') g' (State N f) (result_terms (S d)) -> rows t' = enc_terms ys ->
  N = wrap_frame M d w s poly g' ys z b l h ix.
Proof.
  intros * Fresh Store Map Rows.
  assert (First : root (result_terms (S d)) <> wrap_index b) by (change (S d <> S (S b));lia).
  assert (Second : root (result_terms (S d)) <> b) by (change (S d <> b);lia).
  destruct (term_under _ _ _ _ _ _ _ _ _ _ _ _ First Store Map) as (U & -> & Store1 & Map1).
  destruct (term_under _ _ _ _ _ _ _ _ _ _ _ _ Second Store1 Map1) as (V & -> & Store2 & Map2).
  now rewrite (saved_working _ _ _ _ _ _ _ _ _ _ _ _ _ Store2 Map2 Rows).
Qed.

Theorem wrap_insert : forall i u sigma own h K M a term ty n f key d w s poly g rs z
    b l high ix c ret D cq t,
  let env := prepared_env a term ty n f key in
  let L := wrap_frame M d w s poly g rs z b l high ix in
  let cmd := registered_wrap env d b ret in
  let before := at_host i sigma own h cmd K in let start := (sigma,Running cmd K (State L c)) in
  S d < b -> fetch L ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  natural_table T_terms D cq 0 t (map fst rs) -> rows t = enc_terms rs -> rows_fit rs ->
  every (fun x => fst x < ix) rs -> fits_index ix -> client_at i before start ->
  exists full tree keys g' held result es events,
    let each := answers rs ix (modulus w) result in
    let N := wrap_frame M d w s poly g' each z b l high ix in
    let k := fun _ : rv => wrap_bound env d b ret in
    let ready := response_point (actual i) sigma own held k K result 0 in
    let target := (sigma,ends k K (State N (S (S c))) result) in
    physical_path before events ready /\ requests es = requests events /\
    requests es = [(S c,0,[Row (i_key T_terms) (i_value T_terms)])] /\
    charged (actual i) result (requests es) /\
    through_call i start (table_reply i u) es target /\ client_at i ready target /\
    natural_table T_terms full cq 0 tree keys /\ holds_terms (memory (blocks full)) tree each.
Proof.
  intros * Fresh Ty Width Table Rows Fit Bounds Index At.
  destruct (reads_client i u sigma own _ _ _ _ _ _
    (wrap_operand (actual i) L n a term ty f key d b ret K c w s Ty Width) h At)
    as (pre & out & front & First & None1 & None2 & Begin & Link).
  set (stored := HStore (State [] (S c)) (State L (S c))
    (State (memory (blocks D)) (next (blocks D))) (operation D) (asked D)).
  assert (Natural : natural_table T_terms stored cq 0 t (map fst rs)) by exact Table.
  assert (Own : own_object (result_terms (S d)))
    by (split; [reflexivity|constructor; [eexists; reflexivity|constructor]]).
  assert (Key : fetch L (at_cell (wrap_index b)) = Some (V_index ix))
    by exact (NativeCxxLogic.fetch_here _ _ _ [] _).
  assert (Map : map_at T_terms (rows t) g (State L (S c)) (result_terms (S d))).
  { rewrite Rows. exists (enc_expression rs z). split; [|split; [left|];reflexivity].
    cbn [memory]. unfold L,wrap_frame,registration_cells,range_cells.
    rewrite NativeCxxHeapLogic.lookup_cons_ne by (change (S d <> S (S b));lia).
    rewrite NativeCxxHeapLogic.lookup_cons_ne by (change (S d <> b);lia).
    cbn [lookup expression_cells result_terms root at_cell member]. now rewrite Nat.eqb_refl. }
  pose proof (NativeUnrTablePathWrapText.negative_modulus_fits _ Width) as Wide.
  destruct (insert_segment i u (autos D) T_terms sigma own front (fun _ => wrap_bound env d b ret) K
    L (S c) (memory (blocks D)) (next (blocks D)) (operation D) (asked D) cq 0 t (map fst rs) g
    (result_terms (S d)) (at_cell (wrap_index b)) ix 137 [RVal (V_wide (modulus w))]
    (V_wide (modulus w)) (V_wide (modulus w)) Natural Map Own Key Index
    (NativeUnrTablePathWrapTerm.reduced_arguments _ true _ Wide) (wide_coerces _ Wide) Link)
    as (full & physical & es & body & ns & saved & N & endc & result & t' & keys & gen &
      Walk & Safe & Costs & Alike & _ & _ & _ & _ & Clock & Later & Charge &
      Through & Ready & New & Field & Written & Body & Put & _).
  assert (Below : Forall (fun n => n < ix) (map fst rs))
    by (rewrite Forall_map; now apply every_forall).
  destruct (NativeUnrTablePathWrapTerm.reduced_append _ stored _ _ rs _ _ _ _ _ _ _ _
    (proj1 (proj2 (proj2 Table))) (proj1 (proj2 (proj2 New))) Rows Below Alike Put)
    as (Spent & Tick & WrittenRows).
  assert (Cost : endc = S (S c)) by exact (eq_trans (eq_sym Clock) Tick). clear Clock. subst endc.
  pose proof (closed_term _ _ _ _ _ _ Body) as Exit.
  pose proof (truns_questions _ _ _ _ _ _ Exit) as Bill. rewrite Spent in Bill.
  pose proof (wrap_replaced _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fresh Written Field WrittenRows)
    as Store. subst N.
  assert (Updated : rows_fit (answers rs ix (modulus w) result)).
  { destruct result; [|exact Fit]. apply NativeKernelLogic.every_app; [exact Fit|exact (conj Index Wide)]. }
  pose proof (held_table _ _ _ _ _ _ New WrittenRows Updated) as Held.
  exists full,t',keys,gen,(at_clock saved (S (S c))),result,(pre ++ es),(out ++ body ++ [exit_event physical]).
  split; [exact (physical_join _ _ _ _ _ First (physical_member _ _ _ _ _ Walk))|].
  split; [unfold requests in *; now rewrite !flat_map_app,None1,None2,Costs,flat_map_app|].
  split; [unfold requests in *; rewrite flat_map_app,None1; exact (eq_trans Costs Bill)|].
  split; [unfold requests; rewrite flat_map_app; change (charged (actual i) result (requests pre ++ requests es));
          now rewrite None1,Costs|].
  split; [|exact (conj Ready (conj New Held))].
  apply keep_course; [eapply course_app; [exact (proj1 Begin)|exact (proj1 Through)]|].
  destruct result;intros [Bad|Bad];discriminate Bad.
Qed.
