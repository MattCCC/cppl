(* The expression cache stores owning trees in the physical rows. The
   marked call resumes the caller with the rank read from the returned
   node and the logical copies of the two arguments. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableMachine NativeUnrTableTree NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableAgreement
  NativeUnrTableCompared NativeUnrTablePickedPolicy NativeUnrTablePickedWalk NativeUnrTableCallbacks
  NativeUnrTablePickedDivisions NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTablePicks
  NativeUnrTableBuilder NativeUnrTableBirth NativeUnrTableArguments NativeUnrTableDepth NativeUnrTableRegistration
  NativeUnrTableRegistrationInput NativeUnrTableRegistrationFlow NativeUnrTableRegistrationBound
  NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain NativeUnrTableRegistrationTerms
  NativeUnrTableRegistrationHost NativeUnrTableRegistrationPhysical NativeUnrTableRegistrationNext
  NativeUnrTableClientPath
  NativeUnrSpecialSource NativeUnrSpecialCode NativeUnrTableQuestions NativeUnrTableMembers
  NativeUnrTableInsertCalls NativeUnrTableParked NativeUnrTableSites NativeUnrTableCode NativeUnrTableTurns.
From CppL Require Syntax NativeCxxLogic NativeCxxHeapLogic NativeKernelLinear NativeKernelTrees NativeKernelValues NativeKernelLinearMembers
  NativeUnrBufferEndpoint NativeUnrBufferHost NativeUnrBufferEvidence NativeKernelLinearRanges
  NativeUnrBufferJoin NativeUnrBufferSteps NativeUnrBufferSource NativeUnrBufferClient
  NativeCxxOperands NativeUnrMarks NativeUnrRun NativeUnrRunWithin NativeUnrSource NativeUnrTableDispatch
  NativeUnrTableInsert NativeUnrTableStack NativeUnrTableStable NativeKernelLinearValues NativeUnrOpaque
  NativeUnrTableSource NativeUnrTableRank NativeCxxInteger NativeCxxMaps NativeUnrTableBound NativeCxxOrderBridge NativeUnrCalls NativeUnrBufferTags.
From CppL Require Import NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind NativeUnrTablePathMove.
From CppL Require Import NativeUnrTableIterators NativeUnrTablePathEmplace NativeUnrTableValuesPhysical NativeUnrTableValuesClient.
From CppL Require Import NativeUnrTableValuesReceipt NativeUnrTableRecorded.
From CppL Require NativeUnrTablePathCoverage.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation view_at := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy).

Lemma receive_values : forall E tau own h saved A p g cq gq t rs addr idx k K
    c M kv ex final physical rs' t' N g' f r,
  let b := next (client final) in
  let w := waiting_values p cq g t A addr idx k K own h in
  let back := response_point E tau own (at_clock saved b) k K r (f - b) in
  view_at own h = State M c -> map_at T_values rs g (State M c) p ->
  fetch M (at_cell addr) = Some kv -> fetch M (at_cell idx) = Some ex ->
  List.length rs = List.length (cells t) ->
  table_in (memory (blocks final)) cq gq t' ->
  ends_alike t' (stamped g' p) physical r ->
  values_saved own h saved rs t M p g (kv,ex) rs' t' N g' f final r ->
  read_end w final physical = Some (saved,r,f - b) /\
  receive_site E tau w (exit_state final physical) =
    Some (Site p cq A (blocks final) (operation final) (asked final), back) /\
  host_walk back (List.repeat Tick (f - b)) (response_point E tau own (at_clock saved f) k K r 0).
Proof.
  intros * View Map Key Expr Size Table Same Stored.
  pose proof (map_fetch _ _ _ _ _ Map) as Before.
  assert (End : read_end w final physical = Some (saved,r,f - b) /\
       b <= f /\ (forall e, r = Thrown e -> f - b = 0)).
  { unfold w. destruct physical as [v|e],r as [a|err]; [|contradiction|contradiction|].
    - destruct Stored as (j & made & -> & Effect).
      pose proof (proj2 (proj1 (NoDup_cons_iff _ _) (proj1 (proj2 (proj2 Table))))) as Unique.
      cbn [read_end waiting_values saved_call NativeUnrBufferHost.p_index header].
      rewrite (read_table_exact _ _ _ _ Table), (read_put_exact _ _ _ _ _ Unique Same).
      destruct made.
      + destruct Effect as (Write & Rows & -> & _ & Time & _).
        rewrite Rows in Write.
        cbn [write_rows NativeUnrBufferHost.p_args NativeUnrBufferHost.p_held NativeUnrBufferHost.p_store object].
        rewrite View. cbn [waiting_values object memory] in *. rewrite Before,Key,Expr. cbn [map_value]. rewrite Write.
        change (f = b + digits (List.length rs)) in Time. rewrite Time,Nat.add_comm,Nat.add_sub,Size.
        split; [reflexivity|]. split; [lia|intros; discriminate].
      + destruct Effect as (-> & _ & _ & _ & -> & Time).
        change (f = b) in Time. rewrite Time,Nat.sub_diag.
        split; [reflexivity|]. split; [lia|auto].
    - cbn [ends_alike] in Same. subst err.
      destruct Stored as (-> & _ & _ & _ & _ & Time).
      change (f = b) in Time. rewrite Time,Nat.sub_diag.
      split; [reflexivity|]. split; [lia|auto]. }
  destruct End as (Read & Time & No). split; [exact Read|]. split.
  - destruct physical; cbn [receive_site exit_state]; unfold resume_site; rewrite Read; reflexivity.
  - pose proof (finish_digits E tau own (at_clock saved b) k K r (f - b) No) as Done.
    rewrite digits_store in Done.
    replace (next (client (at_clock saved b)) + (f - b)) with f in Done
      by (change (f = b + (f - b)); lia).
    exact Done.
Qed.

(* A physical copy reads the same local cells, replacing only the
   local expression by its concrete tree. Preserve the generation. *)
Definition expression_locals M idx te x :=
  match lookup idx M with
  | Some cl => update idx (Cell (generation cl) (expression_at te x)) M
  | None => M
  end.

Lemma expression_reads : forall M addr idx w s v rows x te,
  fetch M (at_cell addr) = Some (enc_typed w s v) ->
  fetch M (at_cell idx) = Some (enc_expression rows x) ->
  let A := expression_locals M idx te x in
  fetch A (at_cell addr) = Some (enc_typed w s v) /\
  fetch A (at_cell idx) = Some (expression_at te x).
Proof.
  intros * Key Expr.
  assert (Away : addr <> idx) by (intro Eq; subst addr; rewrite Expr in Key; discriminate).
  unfold fetch in Expr. cbn [root at_cell] in Expr. unfold expression_locals.
  destruct (lookup idx M) as [cl|] eqn:Here; [|discriminate].
  split.
  - unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Away. exact Key.
  - eapply NativeCxxHeapLogic.fetch_cell. eapply NativeCxxHeapLogic.lookup_update_same. exact Here.
Qed.

Theorem values_insert_segment_ranked : forall i a ds L G budget st rs M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K base count,
  let p := values_field a in let key := at_cell addr in let expr := at_cell idx in
  let kv := enc_typed w s v in let ex := enc_expression rows x in
  let cmd := Invoke 137 [RLoc p;RLoc key;RLoc expr] k in
  let start := (sigma,Running cmd K (State M c)) in
  NativeKernelLinear.builder_at M a ds L G budget st ->
  NativeUnrTablePathCoverage.cache_room count st -> (Z.of_nat count <= 3 * 2 ^ 63)%Z ->
  table_in B cq gq t -> values_kept B t rs ->
  map_at T_values rs g (State M c) p -> NativeCxxLogic.below m B ->
  VKeys.key_fits (w,s,v) -> fetch M key = Some kv ->
  fetch M expr = Some ex -> holds_terms B te rows ->
  client_at i (at_host i sigma own h cmd K) start ->
  exists full physical policy es fs tau saved N f r rs' t' g',
    let A := expression_locals M idx te x in
    let site_at := Site p cq (State A c) (State B m) op part in
    let after := Site p cq (State A c) (blocks full) (operation full) (asked full) in
    let target := (tau,ends k K (State N f) r) in
    let d := next (client full) in
    let back := response_point (actual i) tau own (at_clock saved d) k K r (f - d) in
    let ready := response_point (actual i) tau own (at_clock saved f) k K r 0 in
    let emitted := fs ++ exit_event physical :: List.repeat Tick (f - d) in
    value_position t (enc_typed w s v) r /\
    receipt (AtSite site_at (at_host i sigma own h cmd K)) (fs ++ [exit_event physical]) (f - d) /\
    through_call i start (table_reply i (answers site_at (at_host i sigma own h cmd K)
      (fs ++ [exit_event physical]))) es target /\
    walk segment event segment_step (AtSite site_at (at_host i sigma own h cmd K))
      (fs ++ [exit_event physical]) (AtClient after back) /\
    host_walk back (List.repeat Tick (f - d)) ready /\
    Forall defined emitted /\ copy_cost (actual i) es emitted /\
    (forall e, caused (actual i) es e -> caused (actual i) emitted e) /\
    ends_alike t' (stamped g' p) physical r /\
    memory (autos full) = A /\ c <= next (autos full) /\
    NativeCxxLogic.below (next (blocks full)) (memory (blocks full)) /\
    (forall donor ys, holds_terms B donor ys -> holds_terms (memory (blocks full)) donor ys) /\
    outside c f base policy /\ c <= f /\
    NativeUnrTableStack.charged (actual i) r (requests es) /\
    NativeUnrTableStack.charged (actual i) r (requests emitted) /\
    through_call i start (table_reply i policy) es target /\
    client_at i ready target /\
    table_in (memory (blocks full)) cq gq t' /\
    values_kept (memory (blocks full)) t' rs' /\
    map_at T_values rs' g' (State N f) p /\
    values_saved own h saved rs t M p g (kv,ex) rs' t' N g' f full r.
Proof.
  intros * Builder Room Bound Table Kept Map Small Fit Key Expr Terms At.
  pose proof (values_depth _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Builder Table Kept Map Room Bound) as Depth.
  destruct (expression_reads _ _ _ _ _ _ _ _ te Key Expr) as [Phys Physical].
  set (A := expression_locals M idx te x) in *.
  destruct (values_emplace_ranked i a ds L G budget st rs A M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K base Builder Table Depth Kept Map Small Fit Key Phys Expr Physical Terms At)
    as (full & physical & policy & es & fs & tau & clock & saved & N & f & r & rs' & t' & g' &
        Position & Recorded & Walk & Safe & Cost & Cause & Same & Autos & Later & Below & Keep & Out & Time & Charged & Paid &
        Call & Back & Table' & Kept' & Map' & Store).
  pose proof (shown_length _ _ _ _ (proj1 Kept)) as Size.
  destruct (entering _ _ _ _ _ _ _ _ _ _ At) as (_ & View & _).
  destruct (receive_values (actual i) tau own h saved (State A c) p g cq gq t rs addr idx k K
    c M kv ex full physical rs' t' N g' f r View Map Key Expr Size Table' Same Store) as (Read & Leave & Finish).
  set (site := Site p cq (State A c) (State B m) op part).
  set (here := at_host i sigma own h cmd K).
  pose proof (dispatch_values (actual i) sigma p cq (State A c) (State B m) op part g addr idx k K own h M c t rs
    Size Map View) as Send.
  assert (Setup : context_at site (waiting_values p cq g t (State A c) addr idx k K own h) =
    Some (Context addr t M p key g)).
  { unfold context_at,waiting_values,site.
    cbn [node_store NativeUnrTableProjection.slot memory saved_call NativeUnrBufferHost.p_store NativeUnrBufferHost.p_args
         NativeUnrBufferHost.p_held at_cell].
    rewrite (read_table_exact _ _ _ _ Table),View. reflexivity. }
  exists full,physical,policy,es,fs,tau,saved,N,f,r,rs',t',g'. split; [exact Position|]. split.
  { exact (receipt_member site here _ _ _ _ _ _ _ _ _ _ _ Send Setup Walk _ _ _ Read). }
  split.
  { change (through_call i start (table_reply i (answers site here (fs ++ [exit_event physical]))) es
      (tau, ends k K (State N f) r)).
    rewrite (answers_member site here _ _ _ _ _ _ _ _ _ _ _ Send Setup Walk). exact Recorded. }
  split; [exact (member_complete site here _ _ _ _ _ _ _ _ _ _ _ Send Setup Walk _ _ Leave)|].
  split; [exact Finish|]. split.
  { apply Forall_app. split; [exact Safe|]. constructor; [destruct physical; exact I|].
    apply Forall_forall. intros ev InTicks. apply repeat_spec in InTicks. subst ev. exact I. }
  split; [unfold copy_cost; rewrite exit_requests; exact Cost|]. split.
  { intros e Bad. eapply causes_transfer; [apply exit_requests|exact (Cause e Bad)]. }
  split; [exact Same|]. split; [exact Autos|]. split; [exact Later|]. split; [exact Below|].
  split; [exact Keep|]. split; [exact Out|]. split; [exact Time|]. split; [exact Charged|]. split; [rewrite exit_requests; exact Paid|].
  split; [exact Call|]. split; [exact Back|]. exact (conj Table' (conj Kept' (conj Map' Store))).
Qed.

Theorem values_insert_segment : forall i a ds L G budget st rs M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K base count,
  let p := values_field a in let key := at_cell addr in let expr := at_cell idx in
  let kv := enc_typed w s v in let ex := enc_expression rows x in
  let cmd := Invoke 137 [RLoc p;RLoc key;RLoc expr] k in
  let start := (sigma,Running cmd K (State M c)) in
  NativeKernelLinear.builder_at M a ds L G budget st ->
  NativeUnrTablePathCoverage.cache_room count st -> (Z.of_nat count <= 3 * 2 ^ 63)%Z ->
  table_in B cq gq t -> values_kept B t rs ->
  map_at T_values rs g (State M c) p -> NativeCxxLogic.below m B ->
  VKeys.key_fits (w,s,v) -> fetch M key = Some kv ->
  fetch M expr = Some ex -> holds_terms B te rows ->
  client_at i (at_host i sigma own h cmd K) start ->
  exists full physical policy es fs tau saved N f r rs' t' g',
    let A := expression_locals M idx te x in
    let site_at := Site p cq (State A c) (State B m) op part in
    let after := Site p cq (State A c) (blocks full) (operation full) (asked full) in
    let target := (tau,ends k K (State N f) r) in
    let d := next (client full) in
    let back := response_point (actual i) tau own (at_clock saved d) k K r (f - d) in
    let ready := response_point (actual i) tau own (at_clock saved f) k K r 0 in
    let emitted := fs ++ exit_event physical :: List.repeat Tick (f - d) in
    walk segment event segment_step (AtSite site_at (at_host i sigma own h cmd K))
      (fs ++ [exit_event physical]) (AtClient after back) /\
    host_walk back (List.repeat Tick (f - d)) ready /\
    Forall defined emitted /\ copy_cost (actual i) es emitted /\
    (forall e, caused (actual i) es e -> caused (actual i) emitted e) /\
    ends_alike t' (stamped g' p) physical r /\
    memory (autos full) = A /\ c <= next (autos full) /\
    NativeCxxLogic.below (next (blocks full)) (memory (blocks full)) /\
    (forall donor ys, holds_terms B donor ys -> holds_terms (memory (blocks full)) donor ys) /\
    outside c f base policy /\ c <= f /\
    NativeUnrTableStack.charged (actual i) r (requests es) /\
    NativeUnrTableStack.charged (actual i) r (requests emitted) /\
    through_call i start (table_reply i policy) es target /\
    client_at i ready target /\
    table_in (memory (blocks full)) cq gq t' /\
    values_kept (memory (blocks full)) t' rs' /\
    map_at T_values rs' g' (State N f) p /\
    values_saved own h saved rs t M p g (kv,ex) rs' t' N g' f full r.
Proof.
  intros * Builder Room Bound Table Kept Map Small Fit Key Expr Terms At.
  destruct (values_insert_segment_ranked i a ds L G budget st rs M c B m op part cq gq t w s v addr idx g
    x te rows sigma own h k K base count
    Builder Room Bound Table Kept Map Small Fit Key Expr Terms At)
    as (full & physical & policy & es & fs & tau & saved & N & f & r & rs' & t' & g' & _ & _ & _ & Run).
  exists full,physical,policy,es,fs,tau,saved,N,f,r,rs',t',g'. exact Run.
Qed.
