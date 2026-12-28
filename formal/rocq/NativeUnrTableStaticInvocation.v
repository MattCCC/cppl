From Stdlib Require Import List String Bool ZArith Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTablePickedHost NativeUnrTableCallbacks NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableRank NativeUnrTableValues NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTableDispatch NativeUnrTableSource
  NativeUnrTablePathStep NativeUnrTableClientPath NativeUnrTableRangeSteps.
From CppL Require Import NativeUnrTableSubtractRange NativeUnrTableSubtractText NativeUnrTableSubtractCopy NativeUnrTableQueries.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

From CppL Require Import NativeUnrTableBuildEmpty NativeUnrTableArguments.
From CppL Require Import NativeUnrTableStaticTypes NativeUnrTableStaticSites.
From CppL Require Linear Semantics.
From CppL Require Import NativeUnrTableStaticEntry NativeUnrTableStaticBounds.
From CppL Require NativeKernelLinearWrap.
From CppL Require NativeKernelLinearStatic NativeKernelLinearConstraints.
From CppL Require LinearCanonical.
From CppL Require Import NativeUnrTablePathRanges NativeUnrTableStaticMath.
Local Abbreviation actual i := (allocator (environment i)).
From CppL Require Import NativeUnrTableBuildWrapRange NativeUnrTableStaticRow.
Local Abbreviation iter q idx := (RVal (VIter q idx)).
Local Abbreviation turns := (NativeUnrSource.turns_over 123 125).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation charged := NativeUnrTableStack.charged.
From CppL Require Import NativeUnrTableRegistrationConstrain.
Import BodySteps.
Local Opaque static_math static_found static_body narrowed_start bounds_command.

Lemma static_terms : forall i u sigma own (A : state) B (m op j : nat) cq gq t
    K M n a p ds limits G r St rs g D (ord part : nat) addr gen donor ret,
  let ps := enc_terms rs in let len := List.length ps in let base := terms_member p in
  let slot := stamped g base in let body := static_body n (at_cell a) p in
  NativeKernelLinear.builder_at M a ds limits G r St -> range_link a M B m cq gq t ->
  NativeCxxLogic.below n M -> map_at T_terms ps g (State M n) base ->
  table_in D addr gen donor -> rows donor = ps -> rows_fit rs ->
  forall remaining index h lo hi c,
  let N := static_store n M lo hi in
  let cmd := turns remaining (iter slot index) (iter slot len) body ret in
  index + remaining = len -> NativeCxxLogic.below h D ->
  fits_wide lo -> fits_wide hi -> S (S n) <= c ->
  exists d ll hh ctl,
    c <= d /\ static_result ctl ll hh /\
    reads_to i u sigma own cmd K (State N c) (ret ctl) K (State (static_store n M ll hh) d).
Proof.
  intros i u sigma own A B m op j cq gq t K M n a p ds limits G r St rs g D ord part addr gen donor ret
    ps len base slot body Builder Link Low Map Input Rows Fit.
  assert (Len : len = List.length (cells donor))
    by (unfold len; rewrite <- Rows; apply NativeUnrTableInsert.rows_cells).
  assert (Size : len = List.length rs) by (unfold len,ps,enc_terms; now rewrite length_map).
  induction remaining as [|rem IH]; intros index h lo hi c N cmd Until Below Lo Hi Later.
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
    destruct (NativeKernelObjects.every_nth _ _ _ _ _ Fit Row) as [Ix X].
    set (elt := row_at slot index). set (cont := turn_cont slot index len rem body ret).
    destruct (static_row i u sigma own A B m op j cq gq t M n a p elt cont K lo hi c ds limits G r St ix x
      Builder Link Low Later Read Ix X) as (d & L & H & out & Clock & End & Sums).
    set (P := static_store n M L H).
    assert (Turn : reads_to i u sigma own cmd K (State N c) (cont out) K (State P d)).
    { eapply reads_join; [|exact Sums]. intros saved At.
      destruct (range_read i u A sigma own saved K N c T_terms ps g base D h ord part addr gen donor
          index node rem body ret Len Source Below Input Here At)
          as (fs & es & Walk & _ & Free & No & Run & Linked).
      exists es,fs,saved. split; [exact (physical_member _ _ _ _ _ Walk)|].
      exact (conj No (conj Free (conj Run Linked))). }
    destruct out as [| | |answer]; try contradiction.
    2: { exists d,L,H,(CReturn answer). exact (conj Clock (conj End Turn)). }
    pose proof (terms_above_pair ps g n M base L H d Low Map) as NextSource.
    pose proof (NativeCxxLogic.below_later _ (S h) _ Below (Nat.le_succ_diag_r _)) as Older.
    destruct (IH (S index) (S (S h)) L H d ltac:(lia)
      (NativeCxxLogic.below_later _ _ _ Older (Nat.le_succ_diag_r _)) (proj1 End) (proj2 End) ltac:(lia))
      as (f & ll & hh & ctl & Time & Result & Rest).
    exists f,ll,hh,ctl. split; [lia|]. split; [exact Result|]. eapply reads_join; [exact Turn|].
    eapply reads_join; [|exact Rest]. intros saved At.
    destruct (range_continue i u A sigma own saved K P d T_terms ps g base D (S h) ord part addr gen donor
      index node rem body ret CNext Len NextSource Older Input Here (or_introl eq_refl) At)
      as (fs & es & Walk & _ & Free & No & Run & Linked).
    exists es,fs,saved. split; [exact (physical_member _ _ _ _ _ Walk)|].
    exact (conj No (conj Free (conj Run Linked))).
Qed.

Lemma static_none : forall E M n this p lo hi d ret K,
  passage E [] (Running (static_tail n this p (CReturn (static_option None))) (static_frames n ret K)
      (State (static_store n M lo hi) d))
    (Running (ret (static_option None)) K (State M d)).
Proof. intros. expose_source. apply pass_leave. apply pass_leave. step_control. apply resting. Qed.

Lemma static_range_table : forall i u sigma own (A : state) B (m op j : nat) cq gq t
    K M n a p k ds limits G r St rs z init addr gen donor,
  NativeKernelLinear.builder_at M a ds limits G r St -> range_link a M B m cq gq t ->
  NativeCxxLogic.below n M -> fetch M p = Some (enc_expression rs z) -> fits_wide z ->
  natural_table T_terms init addr gen donor (map fst rs) -> rows donor = enc_terms rs -> rows_fit rs ->
  exists d choice, S (S n) <= d /\
    (forall x y, choice = Some (x,y) -> fits_wide x /\ fits_wide y) /\
    reads_to i u sigma own (Invoke 446 [RLoc (at_cell a);RLoc p] k) K (State M n)
      (k (static_option choice)) K (State M d).
Proof.
  intros i u sigma own A B m op j cq gq t K M n a p k ds limits G r St rs z init addr gen donor
    Builder Link Below Exp Fit (_ & _ & Table & _ & Small) Rows Valid.
  destruct (receiver_terms _ _ _ _ n Exp) as [g Source].
  set (F := static_frames n k K). set (R := memory (blocks init)).
  set (N := static_store n M z z). set (c := S (S n)).
  set (body := static_body n (at_cell a) p). set (ret := static_tail n (at_cell a) p).
  set (h := next (blocks init)). set (ps := enc_terms rs). set (len := List.length ps).
  assert (Len : len = List.length (cells donor))
    by (unfold len,ps; rewrite <- Rows; apply NativeUnrTableInsert.rows_cells).
  pose proof (terms_above_pair ps g n M _ z z c Below Source) as Map.
  destruct (static_terms i u sigma own A B m op j cq gq t F M n a p ds limits G r St rs g R
      (operation init) (asked init) addr gen donor ret
      Builder Link Below Source Table Rows Valid len 0 h z z c eq_refl Small Fit Fit (le_n _))
    as (d & l & v & ctl & Later & Result & Done).
  assert (Walk : reads_to i u sigma own (Invoke 446 [RLoc (at_cell a);RLoc p] k) K (State M n)
      (ret ctl) F (State (static_store n M l v) d)).
  { eapply reads_join; [apply reads_client; exact (static_entry (actual i) M n (at_cell a) p rs z k K Below Exp Fit)|].
    eapply reads_join; [|exact Done]. intros saved At.
    assert (Here : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope static_rows = true)
      by (vm_compute; reflexivity).
    destruct (range_begin i u A sigma own saved F N c T_terms ps g (terms_member p)
      R h (operation init) (asked init) addr gen donor division_scope static_rows body ret
      Here Len Map Table At) as (fs & es & Path & _ & Free & No & Run & Linked & _).
    exists es,fs,saved. exact (conj Path (conj No (conj Free (conj Run Linked)))). }
  destruct ctl as [| | |answer]; try contradiction.
  - exists d,(Some (l,v)). split; [exact Later|]. split; [intros x y Eq; inversion Eq; subst; exact Result|].
    eapply reads_join; [exact Walk|]. apply reads_client. apply static_leave.
  - change (answer = static_option None) in Result. subst answer.
    exists d,None. split; [exact Later|]. split; [intros; discriminate|].
    eapply reads_join; [exact Walk|]. apply reads_client. apply static_none.
Qed.

Lemma static_range_run : forall i u sigma own (A : state) B (m op j : nat) cq gq t
    K M n a p k ds limits G r St rs z D donor,
  NativeKernelLinear.builder_at M a ds limits G r St -> range_link a M B m cq gq t ->
  NativeCxxLogic.below n M -> fetch M p = Some (enc_expression rs z) -> fits_wide z ->
  holds_terms (memory (blocks D)) donor rs -> NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  exists d choice, S (S n) <= d /\
    (forall x y, choice = Some (x,y) -> fits_wide x /\ fits_wide y) /\
    reads_to i u sigma own (Invoke 446 [RLoc (at_cell a);RLoc p] k) K (State M n)
      (k (static_option choice)) K (State M d).
Proof.
  intros i u sigma own A B m op j cq gq t K M n a p k ds limits G r St rs z D donor
    Builder Link Below Exp Fit Held Low.
  pose proof Held as (_ & _ & _ & Rows & Valid & _).
  exact (static_range_table i u sigma own A B m op j cq gq t K M n a p k ds limits G r St rs z
    (placed (table_object donor) D) (next (blocks D)) 0 donor Builder Link Below Exp Fit
    (local_header _ _ _ Held (unique_terms _ _ _ Held) Low) Rows Valid).
Qed.

Theorem static_range_site : forall i u sigma own (A : state) B (m op j : nat) cq gq t
    K M n a p k ds limits G r St rs z D donor h,
  let cmd := Invoke 446 [RLoc (at_cell a);RLoc p] k in
  let origin := (sigma,Running cmd K (State M n)) in
  NativeKernelLinear.builder_at M a ds limits G r St -> range_link a M B m cq gq t ->
  NativeCxxLogic.below n M -> fetch M p = Some (enc_expression rs z) -> fits_wide z ->
  holds_terms (memory (blocks D)) donor rs -> NativeCxxLogic.below (next (blocks D)) (memory (blocks D)) ->
  client_at i (at_host i sigma own h cmd K) origin ->
  exists d choice es events final,
    let result := static_option choice in
    let dest := k result in let target := (sigma,Running dest K (State M d)) in
    S (S n) <= d /\ (forall x y, choice = Some (x,y) -> fits_wide x /\ fits_wide y) /\
    physical_path (at_host i sigma own h cmd K) events (at_host i sigma own final dest K) /\
    requests es = [] /\ requests events = [] /\
    through_call i origin (table_reply i u) es target /\
    client_at i (at_host i sigma own final dest K) target /\
    charged (actual i) (Normal result) (requests es).
Proof.
  intros i u sigma own A B m op j cq gq t K M n a p k ds limits G r St rs z D donor h cmd origin
    Builder Link Below Exp Fit Held Low At.
  destruct (static_range_run i u sigma own A B m op j cq gq t K M n a p k ds limits G r St rs z D donor
    Builder Link Below Exp Fit Held Low) as (d & choice & Later & Valid & Run).
  destruct (Run h At) as (es & events & final & Walk & No & Free & Trace & Linked).
  exists d,choice,es,events,final. split; [exact Later|]. split; [exact Valid|].
  split; [exact Walk|]. split; [exact No|]. split; [exact Free|].
  split; [exact Trace|]. split; [exact Linked|]. intros e Bad. discriminate.
Qed.
