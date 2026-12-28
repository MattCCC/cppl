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
From CppL Require NativeKernelLinearStatic LinearCanonical Semantics NativeKernelLinearWrap NativeKernelLinearState Linear Normalize NativeUnrTablePathGuard NativeKernelLinearTranslation NativeKernelCheckRefinement NativeKernelLinearConstraints NativeUnrTablePathRecurse NativeUnrBufferFuel.
From CppL Require Import NativeUnrTableRegistrationInput.
From CppL Require Import NativeUnrTableScaleMultiply NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractRange.
From CppL Require Import NativeUnrTableBuildWrapTools NativeUnrTableSubtractLoop.
From CppL Require Import NativeUnrTableBuildWrapRow.
From CppL Require Import NativeUnrTableBuildWrapProduct.
From CppL Require Import NativeUnrTableBuildWrapSums NativeUnrTableSubtractCopy.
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
Local Opaque NativeUnrMarks.table_here NativeUnrMarks.declared_class NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation converted x := (NativeCxxInteger.convert (KI 128) x).
Local Abbreviation fits x := (NativeCxxInteger.in_kind (KI 128) x).
Local Abbreviation power w := (2 ^ Z.of_nat w)%Z.

Local Abbreviation iter q idx := (RVal (VIter q idx)).
Local Abbreviation turns := (NativeUnrSource.turns_over 123 125).

Lemma terms_above_pair : forall rs g n M p lo hi c,
  NativeCxxLogic.below n M -> map_at T_terms rs g (State M n) p ->
  map_at T_terms rs g (State (wide_pair n lo hi M) c) p.
Proof.
  intros * Below (v & Read & Rest).
  pose proof (Below _ _ Read) as Earlier. exists v.
  split; [cbn [memory]; unfold wide_pair; rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia;
    exact Read|exact Rest].
Qed.

(* Each successful step leaves both arithmetic accumulators live and
   the same donor available to the following iterator increment. *)
Lemma wrapping_rows : forall i u sigma own K M n a q ty ds limits G r St rs g B
    (op part : nat) addr gen donor ret,
  let ps := enc_terms rs in let len := List.length ps in let base := terms_member q in
  let slot := stamped g base in let body := wrap_body a q ty n in
  NativeCxxLogic.below n M -> NativeKernelLinear.builder_at M a ds limits G r St ->
  map_at T_terms ps g (State M n) base -> table_in B addr gen donor -> rows donor = ps ->
  rows_fit rs -> every (fun x => fst x < List.length (Linear.svars St)) rs ->
  forall remaining index m lo hi c,
  let N := wide_pair n lo hi M in
  let cmd := turns remaining (iter slot index) (iter slot len) body ret in
  index + remaining = len -> NativeCxxLogic.below m B ->
  fits_wide lo -> fits_wide hi -> S (S n) <= c ->
  exists f l h ctl,
    c <= f /\ row_outcome ctl l h /\
    reads_to i u sigma own cmd K (State N c) (ret ctl) K (State (wide_pair n l h M) f).
Proof.
  intros i u sigma own K M n a q ty ds limits G r St rs g B op part addr gen donor ret
    ps len base slot body Low Model Map Input Rows Fit Bounds.
  assert (Len : len = List.length (cells donor))
    by (unfold len; rewrite <- Rows; apply NativeUnrTableInsert.rows_cells).
  assert (Size : len = List.length rs) by (unfold len,ps,enc_terms; now rewrite length_map).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Obj].
  assert (Small : a < n) by exact (NativeCxxLogic.fetch_root _ _ _ _ Obj Low).
  induction remaining as [|rem IH]; intros index m lo hi c N cmd Until Below Lo Hi Later.
  - exists c,lo,hi,CNext. split; [lia|]. split; [exact (conj Lo Hi)|].
    unfold cmd. replace index with len by lia.
    rewrite (proj2 (proj2 (range_stop slot len len 0 body ret (RVal VUnit)))).
    apply reads_client. apply resting.
  - destruct (nth_error (cells donor) index) as [node|] eqn:Here.
    2: { apply nth_error_None in Here. lia. }
    destruct (nth_error rs index) as [[ix x]|] eqn:Row.
    2: { apply nth_error_None in Row. lia. }
    pose proof (NativeKernelLinear.nth_terms _ _ _ Row) as Selected.
    pose proof (terms_above_pair ps g n M base lo hi c Low Map) as Source.
    pose proof (map_row _ _ _ _ _ _ _ _ Source Selected) as Read.
    pose proof (NativeKernelObjects.every_nth _ _ _ _ _ Bounds Row) as Valid.
    pose proof (proj2 (NativeKernelObjects.every_nth _ _ _ _ _ Fit Row)) as X.
    set (elt := row_at slot index). set (cont := turn_cont slot index len rem body ret).
    assert (Held : NativeKernelLinear.builder_at N a ds limits G r St).
    { apply NativeUnrTablePathGuard.builder_above; [|lia].
      apply NativeUnrTablePathGuard.builder_above; [exact Model|lia]. }
    destruct (bound_at_row (actual i) N n a q ty elt ix x c cont K ds limits G r St Held Read Valid)
      as (p & w & sign & Ty & OK & _ & Enter).
    pose proof (NativeCxxLogic.fetch_member N elt F_second _ (V_wide x) Read eq_refl) as Coeff.
    destruct (bounds_step (actual i) M n a q ty elt p c cont K lo hi w sign x Low Later Coeff Ty X OK)
      as (d & L & H & out & Clock & End & Sums).
    set (P := wide_pair n L H M).
    assert (Turn : reads_to i u sigma own cmd K (State N c) (cont out) K (State P d)).
    { eapply reads_join with (mid := body elt cont) (L := K) (r := State N c).
      - intros h At.
        destruct (range_read i u (State N c) sigma own h K N c T_terms ps g base B m op part addr gen donor
          index node rem body ret Len Source Below Input Here At)
          as (fs & es & Walk & _ & Free & No & Run & Linked).
        exists es,fs,h. split; [exact (physical_member _ _ _ _ _ Walk)|].
        exact (conj No (conj Free (conj Run Linked))).
      - apply reads_client. exact (passage_join _ [] _ _ [] _ Enter Sums). }
    destruct out as [| | |answer]; try contradiction.
    2: { exists d,L,H,(CReturn answer). exact (conj Clock (conj End Turn)). }
    pose proof (terms_above_pair ps g n M base L H d Low Map) as NextSource.
    pose proof (NativeCxxLogic.below_later _ (S m) _ Below (Nat.le_succ_diag_r _)) as Older.
    destruct (IH (S index) (S (S m)) L H d ltac:(lia)
      (NativeCxxLogic.below_later _ _ _ Older (Nat.le_succ_diag_r _)) (proj1 End) (proj2 End) ltac:(lia))
      as (f & l & h & ctl & Time & Result & Rest).
    exists f,l,h,ctl. split; [lia|]. split; [exact Result|]. eapply reads_join; [exact Turn|].
    eapply reads_join; [|exact Rest]. intros saved At.
    destruct (range_continue i u (State P d) sigma own saved K P d T_terms ps g base B (S m) op part addr gen donor
      index node rem body ret CNext Len NextSource Older Input Here (or_introl eq_refl) At)
      as (fs & es & Walk & _ & Free & No & Run & Linked).
    exists es,fs,saved. split; [exact (physical_member _ _ _ _ _ Walk)|].
    exact (conj No (conj Free (conj Run Linked))).
Qed.

Definition wrap_call a q ty k := Invoke 441 [RLoc (at_cell a);RLoc q;RLoc ty] k.
Definition wrap_range a q ty n :=
  NativeUnrSource.range_from kernel_marks division_scope scale_terms (RLoc (terms_member q)) (wrap_body a q ty n).
Definition wrap_leave ctl :=
  Leave (Leave (then_ (done ctl) (done CNext)
    (fun u => NativeUnrSource.returned wrap_kind u Return))).
Definition wrap_next a q ty n ctl :=
  match ctl with
  | CNext => run_statement wrap_kind None (wrap_env a q ty n) wrap_tail (fun _ => done CNext)
  | _ => done ctl
  end wrap_leave.

Lemma begin_wrap : forall E M n a q ty k K rs z w sign,
  NativeCxxLogic.below n M ->
  fetch M q = Some (enc_expression rs z) -> fits_wide z -> fetch M ty = Some (type_value w sign) ->
  passage E [] (Running (wrap_call a q ty k) K (State M n))
    (Running (wrap_range a q ty n (wrap_next a q ty n)) (pair_stack n (Caller k::K))
      (State (wide_pair n z z M) (S (S n)))).
Proof.
  intros * Below Exp Fit Ty.
  pose proof (NativeCxxLogic.fetch_member _ _ F_constant _ (V_wide z) Exp eq_refl) as Constant.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Constant Below) as Small.
  pose proof (proj2 (NativeKernelLinear.wide_in_kind z) Fit) as Valid.
  unfold wrap_call. nested_call. expose_source. eapply pass_peek; [exact Exp|reflexivity|].
  expose_source. eapply pass_peek; [exact Ty|reflexivity|].
  expose_source. eapply pass_load; [exact Constant|reflexivity|reflexivity|].
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Valid).
  apply pass_begin. expose_source. eapply pass_load.
  { cbn [born memory next]. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Small). exact Constant. }
  { reflexivity. } { reflexivity. }
  expose_source. rewrite (NativeCxxInteger.convert_in_kind _ _ Valid).
  apply pass_begin. apply resting.
Qed.

Theorem wrap_to_tail : forall i u sigma own K M n a q ty k ds limits G r St rs z w sign D donor,
  NativeCxxLogic.below n M -> NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M q = Some (enc_expression rs z) -> fits_wide z -> fetch M ty = Some (type_value w sign) ->
  holds_terms (memory (blocks D)) donor rs -> NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  every (fun x => fst x < List.length (Linear.svars St)) rs ->
  exists f lo hi ctl,
    S (S n) <= f /\ row_outcome ctl lo hi /\
    reads_to i u sigma own (wrap_call a q ty k) K (State M n)
      (wrap_next a q ty n ctl) (pair_stack n (Caller k::K)) (State (wide_pair n lo hi M) f).
Proof.
  intros * Below Model Exp Fit Ty Held Low Bounds.
  pose proof Held as (_ & _ & _ & Rows & Valid & _).
  pose proof (local_header _ _ _ Held (unique_terms _ _ _ Held) Low) as (_ & _ & Table & _ & Small).
  destruct (receiver_terms _ _ _ _ n Exp) as [g Source].
  set (init := placed (table_object donor) D).
  set (F := pair_stack n (Caller k::K)). set (B := memory (blocks init)).
  set (N := wide_pair n z z M). set (c := S (S n)). set (body := wrap_body a q ty n).
  set (ret := wrap_next a q ty n). set (m := next (blocks init)).
  set (ps := enc_terms rs). set (len := List.length ps). set (slot := stamped g (terms_member q)).
  assert (Len : len = List.length (cells donor))
    by (unfold len,ps; rewrite <- Rows; apply NativeUnrTableInsert.rows_cells).
  pose proof (terms_above_pair ps g n M _ z z c Below Source) as Map.
  destruct (wrapping_rows i u sigma own F M n a q ty ds limits G r St rs g B
      (operation init) (asked init) (next (blocks D)) 0 donor ret
      Below Model Source Table Rows Valid Bounds len 0 m z z c eq_refl Small Fit Fit (le_n _))
    as (f & lo & hi & ctl & Later & Result & Done).
  exists f,lo,hi,ctl. split; [exact Later|]. split; [exact Result|].
  eapply reads_join; [apply reads_client; exact (begin_wrap (actual i) M n a q ty k K rs z w sign Below Exp Fit Ty)|].
  eapply reads_join; [|exact Done]. intros h At.
  assert (Here : NativeUnrMarks.table_here kernel_marks division_scope scale_terms = true)
     by (vm_compute; reflexivity).
  destruct (range_begin i u (State N c) sigma own h F N c T_terms ps g (terms_member q)
      B m (operation init) (asked init) (next (blocks D)) 0 donor division_scope scale_terms body ret
      Here Len Map Table At) as (fs & es & Path & _ & Free & No & Run & Linked & _).
  exists es,fs,h. exact (conj Path (conj No (conj Free (conj Run Linked)))).
Qed.
