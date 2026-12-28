(* Project both outcomes of Builder's term reference and erasure through
   the same suspended call. Only a change of membership ages the map. *)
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
From CppL Require Import NativeUnrTableSubtractCalls NativeUnrTableSubtractBridge.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.

Lemma receive_term : forall E sigma c p g t keys v erase f t' keys' g' physical r reqs
    own h saved M N cq gq q A k K full,
  term_change E c p g t keys v erase f t' keys' g' physical r reqs ->
  term_saved own h saved M N p g g' t' ->
  table_in (memory (blocks full)) cq gq t' ->
  next (client full) = f ->
  receive_site E sigma (waiting_term (term_id erase) p cq g t A q k K own h) (exit_state full physical) =
    Some (Site p cq A (blocks full) (operation full) (asked full),
      response_point E sigma own (at_clock saved f) k K r 0).
Proof.
  intros * Change Written Table Clock.
  pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
  assert (Fresh : (S g =? g) = false) by (apply Nat.eqb_neq; lia).
  destruct Change as [j b Rank Here|j b t' Rank Ticket Rows Cells Here|j err Rank Fail|j Rank|j b t' Rank Here Rows Cells];
    unfold term_saved,row_saved in Written; rewrite ?Nat.eqb_refl,?Fresh in Written;
    destruct Written as [Store _]; cbn [receive_site exit_state]; unfold resume_site;
    cbn [read_end waiting_term saved_call term_id NativeUnrBufferHost.p_index header];
    rewrite ?(read_table_exact _ _ _ _ Table),Clock.
  - subst saved. cbn [read_term mapped_spot NativeCxxValue.member at_cell root version NativeCxxValue.path app old_count].
    rewrite (ResourceCall.index_of_nth _ _ _ Unique Here), Nat.eqb_refl. reflexivity.
  - assert (Len : List.length (cells t') = S (List.length (cells t))).
    { rewrite Cells. unfold insert_at. rewrite app_length,firstn_length. cbn [List.length]. rewrite skipn_length. lia. }
    cbn [read_term mapped_spot NativeCxxValue.member at_cell root version NativeCxxValue.path app old_count].
    rewrite (ResourceCall.index_of_nth _ _ _ Unique Here), Len.
    rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_l _)).
    cbn [Pos.eqb orb andb saved_call waiting_term negb term_result NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held object]. rewrite Store. reflexivity.
  - subst saved. reflexivity.
  - subst saved. reflexivity.
  - cbn [Pos.eqb orb andb Z.eqb saved_call waiting_term read_erasure VBool term_result NativeUnrBufferHost.p_store NativeUnrBufferHost.p_held object].
    rewrite Store. reflexivity.
Qed.

Theorem term_segment : forall i u A sigma own h k K M c B m op part cq gq t keys g p q ix erase,
  let stored := HStore (State [] c) (State M c) (State B m) op part in
  let cmd := Invoke (term_id erase) [RLoc p;RLoc q] k in
  let start := (sigma,Running cmd K (State M c)) in
  natural_table T_terms stored cq gq t keys ->
  map_at T_terms (rows t) g (State M c) p -> own_object p ->
  fetch M q = Some (V_index ix) -> fits_index ix -> (erase = true -> rows_inert (actual i) t) ->
  client_at i (at_host i sigma own h cmd K) start ->
  exists full physical es fs saved N f r t' keys' g',
    let before := Site p cq A (State B m) op part in
    let after := Site p cq A (blocks full) (operation full) (asked full) in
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
    natural_table T_terms full cq gq t' keys' /\
    map_at T_terms (rows t') g' (State N f) p /\
    term_saved own h saved M N p g g' t' /\
    term_change (actual i) c p g t keys ix erase f t' keys' g' physical r (requests fs).
Proof.
  intros * Table Map Own Key Fit Inert At.
  destruct (term_call i u sigma own h k K M c B m op part cq gq t keys g p q ix erase
    Table Map Own Key Fit Inert At)
    as (full & physical & es & fs & saved & N & f & r & t' & keys' & g' &
        Walk & Safe & Cost & Same & Autos & Later & Op & Part & Clock & Time & Paid &
        Call & Back & Tbl & Next & Written & Change).
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & View & _).
  exists full,physical,es,(fs ++ [exit_event physical]),saved,N,f,r,t',keys',g'. split.
  { eapply member_complete with (ctx := Context (root q) t M p q g) (last := c).
    - apply (dispatch_term (actual i) sigma (term_id erase) p cq A (State B m) op part g q k K own h M c t);
        [destruct erase; [right|left]; reflexivity|exact Map|exact View].
    - unfold context_at,waiting_term.
      cbn [node_store NativeUnrTableProjection.slot memory saved_call NativeUnrBufferHost.p_store
           NativeUnrBufferHost.p_args NativeUnrBufferHost.p_held].
      pose proof (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 Table)))) as Before.
      unfold stored in Before. cbn [blocks memory] in Before. rewrite Before,View. reflexivity.
    - exact (Walk (Context (root q) t M p q g)).
    - exact (receive_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        Change Written (proj1 (proj2 (proj2 Tbl))) Clock). }
  split; [apply Forall_app; split; [exact Safe|constructor; [destruct physical; exact I|constructor]]|].
  pose proof (exit_requests fs physical 0) as Bill. cbn [List.repeat] in Bill. rewrite Bill.
  split; [exact Cost|]. split; [exact Same|]. split; [exact Autos|]. split; [exact Later|].
  split; [exact Op|]. split; [exact Part|]. split; [exact Clock|]. split; [exact Time|].
  split; [exact Paid|]. split; [exact Call|]. split; [exact Back|].
  exact (conj Tbl (conj Next (conj Written Change))).
Qed.
