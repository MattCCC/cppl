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
From CppL Require Import NativeUnrTableAllocation NativeUnrTableSecured NativeUnrTableRegistrationTerms
  NativeUnrTablePathSingleton NativeUnrTableSearch.
From CppL Require NativeUnrTableCacheTag NativeUnrTableRecorded NativeUnrTablePosted NativeCxxHeapLogic
  NativeUnrTableCallbacks NativeUnrMarks NativeUnrRun NativeCxxOperands NativeKernelCells.
From CppL Require Import NativeUnrTableCoefficientReturn NativeUnrTableScaleReturn NativeUnrTableExpressionFrame.
From CppL Require NativeKernelLinearConstraints.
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
From CppL Require Import NativeUnrTableCopiedRows NativeUnrTableRegionUpdate NativeUnrTableLogic.
From CppL Require NativeUnrTableBuilder NativeUnrBufferEvidence.
From CppL Require Import NativeUnrTableRegistrationConstrain NativeUnrTableBuildLimitText NativeUnrTableBuildNegated
  NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractResult NativeUnrTableRangeSteps NativeUnrTableArguments
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationInput NativeUnrTableClientPath.
From CppL Require NativeCxxInteger NativeKernelLinear NativeUnrSource NativeUnrRun NativeUnrMarks.
Import BodySteps.

Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
From CppL Require Import NativeUnrTableBuildConstrain NativeUnrTableBuildText
  NativeUnrTableFinishText NativeUnrTableFinishInvocation NativeUnrTableSumCalls.
From CppL Require NativeCxxOrderBridge Semantics.
From CppL Require Import NativeUnrTableCopyReceipt NativeUnrTableInput.
From CppL Require Import NativeUnrTableBirth NativeUnrTableSubtractRange NativeUnrTableSubtractLoop.
From CppL Require Import NativeUnrTableConstraintRange NativeUnrTablePathStep
  NativeUnrTableRegistrationBound NativeUnrTableBuildLimitRun.

Lemma local_constraint_rows_with : forall (keep : bool) i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a f code n y P G ret H g cs stamp ix val more value rho held mem cmd J,
  let ps := (ix,val)::more in let q := at_cell f in
  let first := at_host i tau own h code K in let x := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running code K (State M c)) ->
  lookup a M = Some (Cell g (around H cs)) -> lookup f M = Some (Cell stamp (enc_expression ps value)) ->
  c <= n -> NativeCxxLogic.below n P -> fits_wide y ->
  (forall d cl, lookup d M = Some cl -> lookup d P = Some cl) ->
  (if keep then direct_recording (actual i) [] else passage (actual i) []) (Running code K (State M c))
    (Running (Invoke 459 (argument_code a q (RVal (V_wide y))) ret) G (State P n)) ->
  stored_terms (fst data) f ps -> rows_fit ps -> fits_wide value ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists R, (keep = true -> outgoing (fst data) = None -> snd (snd data) = None -> outgoing R = None) /\
    keeps_terms M (fst data) R /\
    constraint_response (outgoing R = None) prefix i init es z a n P ps (value + y) tau own ret G (factor_memory n y P) R.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Get Read Time BelowP Safe Holds InvokeAt
    (slot & tag & t & Addr & Stored & Rows) Valid Wide.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  pose proof (Low _ _ Get) as Early. pose proof (Low _ _ Read) as Old.
  set (p := terms f).
  set (j := S (S n)). set (k := S (S j)). set (N := factor_memory n y P).
  set (L := building j y N 0 [] 0).
  set (F := scale_stack j (constrain_after a q n) (result_stack n ret G)).
  set (body := finish_body j q). set (back := finish_ret j q).
  set (start := scan_begin p (List.length (enc_terms ps)) body back).
  assert (Below : NativeCxxLogic.below j N).
  { unfold N,factor_memory.
    apply NativeCxxLogic.below_cons;[|unfold j;lia].
    exact (NativeCxxLogic.below_later n j P BelowP ltac:(unfold j;lia)). }
  pose proof (Holds _ _ Read) as CellP.
  assert (CellN : lookup f N = Some (Cell stamp (enc_expression ps value))).
  { unfold N,factor_memory. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact CellP. }
  assert (Here : fetch N q = Some (enc_expression ps value))
    by exact (NativeCxxHeapLogic.fetch_cell _ _ _ _ CellN).
  assert (Base : map_at T_terms (enc_terms ps) stamp (State N j) p).
  { exists (enc_expression ps value). exact (conj CellN (conj (or_introl eq_refl) eq_refl)). }
  pose proof (map_under_constraint j y N p _ stamp 0 [] k Below Base) as Map.
  pose proof (constrain_scan_entries (actual i) P n a q ps value y ret G stamp
    (NativeCxxHeapLogic.fetch_cell _ _ _ _ CellP) Safe Here Map) as Open.
  assert (Text : exists gap, client_trace (actual i) (Running code K (State M c)) gap (Running start F (State L k)) /\
    (keep = true -> @client_trace_in BeforeGive (actual i) (Running code K (State M c)) gap
      (Running start F (State L k)) /\ effects gap = [])).
  { destruct keep.
    - destruct (seen_passage_join ask_event write_event (actual i) [] _ _ [] _ InvokeAt Open
        (turn (actual i))) as (gap & Steps & Quiet).
      replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
        by (generalize (actual i);intros [];reflexivity).
      exists gap. split;[exact (before_give_client _ _ _ _ Steps)|intros _;exact (conj Steps Quiet)].
    - destruct (passage_join (actual i) [] _ _ [] _ InvokeAt
        (recording_cost _ _ _ _ (recorded_client _ _ _ _ Open)) (turn (actual i))) as (gap & Steps & _).
      replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Steps
        by (generalize (actual i);intros [];reflexivity).
      exists gap. split;[exact Steps|discriminate]. }
  destruct Text as (gap & Steps & Quiet).
  destruct (traced_client i tau own h code K M c gap start F L k At Steps) as (live & Walk & Seen).
  destruct (client_prefix _ _ _ Walk data site post z dest Tail End)
    as (now & rest & Parts & More & Remaining).
  set (last := at_host i tau own live start F). set (pt := (now,(A.outside false site last,0))).
  assert (Len : es = (prefix ++ gap) ++ rest) by now rewrite Cut,Parts,app_assoc.
  pose proof (routed_join _ _ _ _ _ Beg More) as Start.
  assert (Length : List.length prefix + List.length gap <= List.length es) by (rewrite Len,!length_app;lia).
  assert (CellL : lookup f L = Some (Cell stamp (enc_expression ps value))).
  { unfold L,building,factor_memory.
    do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold j;lia). exact CellN. }
  destruct (expression_frame i init (List.length es) Ready Ow Fit Earlier Prior
    prefix data site gap pt tau own h code K M c live start F L k
    Beg More Length eq_refl At Seen Steps Walk f stamp _ ps value slot tag t Read CellL Addr Stored)
    as [Location Table].
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ Seen) as View.
  destruct rest as [|e rest].
  - assert (Eq : pt = z) by now inversion Remaining.
    assert (Same : Some dest = Some last) by (rewrite <- End,<- Eq;reflexivity).
    unfold dest,last in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
    left. left. left. rewrite <- Eq. unfold local_attachment,start,scan_begin. rewrite View. intros.
    refine (AtQuery _ _ _ _ T_terms (enc_terms ps) stamp p 133 t slot tag _
      Location (or_intror (or_introl eq_refl)) _ Map Table).
    rewrite <- Rows. apply NativeUnrTableInsert.rows_cells.
  - destruct (first_body i init es z Ready Ow Fit Earlier Prior (prefix ++ gap) pt e rest tau own live F
      L k p stamp T_terms (V_index ix) (V_wide val) (enc_terms more) body back rho held mem cmd J
      Len Start Remaining eq_refl End View Map I)
      as [Done|(before & [entry state] & suffix & out & saved & Scan & Split & Before & Keep & Place & Live & Transfer & Headers & Blocks)].
    { now left. }
    cbn [snd] in Place. subst state. cbn [fst] in Headers,Blocks.
    destruct (finish_rows_in_run i init es z Ready Ow Fit Earlier Prior tau own
      (result_stack n ret G) N j q y (constrain_after a q n) stamp ps value slot tag t rho held mem cmd J
      End Below Here Base Rows Valid Wide Safe more [] ix val 0 0 [] k before entry out suffix saved
      eq_refl eq_refl Split Before Keep Live ltac:(unfold addresses;now rewrite Headers) ltac:(now rewrite Blocks))
      as [Done|Finished];[now left|].
    right. exists (fst entry). split.
    { intros On Empty Mark. destruct (Quiet On) as [Direct SafeGap].
      pose proof (proj1 Transfer) as EqOut. cbn [fst] in EqOut. rewrite EqOut.
      refine (proj1 (transfer_trace _ _ _ Ready Ow Fit Earlier Prior
        prefix data site tau own h code K M c gap _ pt At Beg More Length Direct I _ Empty Mark)).
      rewrite SafeGap. constructor. }
    split.
    { intros p0 stamp0 ys x0 Field (slot' & tag' & t' & Addr' & Store' & Rows').
      pose proof (Low _ _ Field) as Bound.
      assert (Other : lookup p0 L = Some (Cell stamp0 (enc_expression ys x0))).
      { unfold L,building,N,factor_memory. unfold j.
        rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. now apply Holds. }
      destruct (expression_frame i init (List.length es) Ready Ow Fit Earlier Prior
        prefix data site gap pt tau own h code K M c live start F L k
        Beg More Length eq_refl At Seen Steps Walk p0 stamp0 _ ys x0 slot' tag' t' Field Other Addr' Store')
        as [Location' Table'].
      exists slot',tag',t'. split;[unfold addresses;now rewrite Headers|]. split;[now rewrite Blocks|exact Rows']. }
    refine (constraint_in_run (outgoing (fst entry) = None) _ _ _ _ prefix a q n y P ps value tau own ret G N (fst entry) dest
      Ready Ow Fit Earlier Prior End _ _ _).
    + lia.
    + exists g,H,cs. now apply Holds.
    + destruct Finished as (past & x0 & tail & where_ & entry0 & Flow & Eq & Reach & Later & Pos & Return & Idle & Frame).
      exists past,x0,tail,where_,entry0. split.
      2: { split;[exact Eq|]. split;[exact Reach|]. split;[exact Later|]. split;[exact Pos|].
           split;[exact Return|]. split;[|exact Frame]. intros answer OK Sum Clear.
           apply (Idle answer OK Sum Clear). change (snd (snd entry) = None). exact (f_equal snd (proj2 Transfer)). }
      exact (through_join _ _ _ _ _ _
        (through_client _ _ _ _ _ _ _ _ Beg (ex_intro _ site eq_refl) Walk)
        (through_join _ _ _ _ _ _ Scan Flow)).
Qed.

Lemma local_constraint_rows : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a f code n y P G ret H g cs stamp ix val more value rho held mem cmd J,
  let ps := (ix,val)::more in let q := at_cell f in
  let first := at_host i tau own h code K in let x := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running code K (State M c)) ->
  lookup a M = Some (Cell g (around H cs)) -> lookup f M = Some (Cell stamp (enc_expression ps value)) ->
  c <= n -> NativeCxxLogic.below n P -> fits_wide y ->
  (forall d cl, lookup d M = Some cl -> lookup d P = Some cl) ->
  passage (actual i) [] (Running code K (State M c))
    (Running (Invoke 459 (argument_code a q (RVal (V_wide y))) ret) G (State P n)) ->
  stored_terms (fst data) f ps -> rows_fit ps -> fits_wide value ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists R, keeps_terms M (fst data) R /\
    constraint_response (outgoing R = None) prefix i init es z a n P ps (value + y) tau own ret G (factor_memory n y P) R.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Get Read Time Below Safe Holds Entry Stored Valid Wide.
  destruct (local_constraint_rows_with false i init es z Ready Ow Fit Earlier Prior
    prefix data site post tau own h K M c a f code n y P G ret H g cs stamp ix val more value rho held mem cmd J
    Cut Beg Tail End At Get Read Time Below Safe Holds Entry Stored Valid Wide) as [Done|(R & _ & Paid)].
  - now left.
  - right. now exists R.
Qed.

(* The upper constraint reads the original rows retained across the lower call. *)
Lemma upper_rows_framed : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a f ty d w s H g cs stamp ix val more value rho held mem cmd J,
  let ps := (ix,val)::more in let q := at_cell f in
  let code := lower_entry a q ty d (accepted VUnit) in
  let first := at_host i tau own h code K in let x := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  let n := upper_clock c in let y := high_amount w s in
  let P := upper_frame c w s M in let G := Automatic (S c)::K in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running code K (State M c)) ->
  lookup a M = Some (Cell g (around H cs)) -> lookup f M = Some (Cell stamp (enc_expression ps value)) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  stored_terms (fst data) f ps -> rows_fit ps -> fits_wide value ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists R, keeps_terms M (fst data) R /\
    constraint_response (outgoing R = None) prefix i init es z a n P ps (value + y) tau own high_entry G (factor_memory n y P) R.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Get Read Ty Width
    Data Valid Wide.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Low.
  assert (Safe : fits_wide y).
  { pose proof (NativeKernelLinearConstraints.bounds_wide _ s Width).
    unfold y,high_amount,fits_wide;lia. }
  refine (local_constraint_rows i init es z Ready Ow Fit Earlier Prior
    prefix data site post tau own h K M c a f code n y P G high_entry H g cs stamp ix val more value
    rho held mem cmd J Cut Beg Tail End At Get Read _ _ Safe _
    (limit_higher (actual i) M c a q ty d w s K H g cs Low Get Ty Width) Data Valid Wide).
  - unfold n,upper_clock;lia.
  - unfold P,upper_frame,factor_memory. apply NativeCxxLogic.below_cons;[|unfold n,upper_clock;lia].
    exact (NativeCxxLogic.below_later c n M Low ltac:(unfold n,upper_clock;lia)).
  - intros b cl Field. pose proof (Low _ _ Field).
    unfold P,upper_frame,factor_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
Qed.

Lemma upper_rows : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a f ty d w s H g cs stamp ix val more value rho held mem cmd J,
  let ps := (ix,val)::more in let q := at_cell f in
  let code := lower_entry a q ty d (accepted VUnit) in
  let first := at_host i tau own h code K in let x := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  let n := upper_clock c in let y := high_amount w s in
  let P := upper_frame c w s M in let G := Automatic (S c)::K in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running code K (State M c)) ->
  lookup a M = Some (Cell g (around H cs)) -> lookup f M = Some (Cell stamp (enc_expression ps value)) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  stored_terms (fst data) f ps -> rows_fit ps -> fits_wide value ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists R, stored_terms R f ps /\
    constraint_response (outgoing R = None) prefix i init es z a n P ps (value + y) tau own high_entry G (factor_memory n y P) R.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Get Read Ty Width Donor Valid Wide.
  destruct (upper_rows_framed i init es z Ready Ow Fit Earlier Prior prefix data site post tau own h K M
    c a f ty d w s H g cs stamp ix val more value rho held mem cmd J Cut Beg Tail End At Get Read Ty Width
    Donor Valid Wide) as [Done|(R & Keep & Response)];[now left|right].
  exists R. exact (conj (Keep _ _ _ _ Read Donor) Response).
Qed.

Lemma upper_constraint : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site post tau own h K M c a f ty d w s H g cs rho held mem cmd J,
  let ps := [(0,1%Z)] in let q := at_cell f in
  let code := lower_entry a q ty d (accepted VUnit) in
  let first := at_host i tau own h code K in let x := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  let n := upper_clock c in let y := high_amount w s in
  let P := upper_frame c w s M in let G := Automatic (S c)::K in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  calling (snd z) = Some dest -> client_at i first (tau,Running code K (State M c)) ->
  lookup a M = Some (Cell g (around H cs)) -> lookup f M = Some (Cell 1 (enc_expression ps 0)) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w ->
  stored_terms (fst data) f ps ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists R, constraint_response (outgoing R = None) prefix i init es z a n P ps y tau own high_entry G (factor_memory n y P) R.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End At Get Read Ty Width Donor.
  destruct (upper_rows _ _ _ _ Ready Ow Fit Earlier Prior prefix data site post tau own h K M c a f ty d w s
    H g cs 1 0 1%Z [] 0%Z rho held mem cmd J Cut Beg Tail End At Get Read Ty Width Donor)
    as [Done|(R & _ & Constraint)].
  - split;[split;[unfold fits_index;cbn;lia|cbn [snd];unfold fits_wide;lia]|exact I].
  - unfold fits_wide;lia.
  - now left.
  - right. now exists R.
Qed.

Definition bound_response origin i init es z a M tau own ret K H P :=
  exists N c answer pre w suffix out saved,
    let r := Normal answer in
    let target := response_point (actual i) tau own saved ret K r 0 in
    only_reads i init origin pre /\
    es = pre ++ suffix /\ runs (initial i init) pre w /\ runs w suffix z /\
    snd w = (A.outside false out target,0) /\
    client_at i target (tau,ends ret K (State N c) r) /\
    limit_reply r /\ limit_state a M H P N r.

Definition kept_at i init es z a M tau own ret K H P (keep : heap -> Prop)
    N c answer pre w suffix out saved :=
    let r := Normal answer in
    let target := response_point (actual i) tau own saved ret K r 0 in
    es = pre ++ suffix /\ runs (initial i init) pre w /\ runs w suffix z /\
    snd w = (A.outside false out target,0) /\
    client_at i target (tau,ends ret K (State N c) r) /\
    limit_reply r /\ (r = Normal (accepted VUnit) -> keep (fst (fst w))) /\
    limit_state a M H P N r.

Definition bound_response_kept i init es z a M tau own ret K H P keep :=
  exists N c r pre w suffix out saved,
    kept_at i init es z a M tau own ret K H P keep N c r pre w suffix out saved.

Definition bound_along origin i init es z a M tau own ret K H P keep :=
  exists N c r pre w suffix out saved, only_reads i init origin pre /\
    kept_at i init es z a M tau own ret K H P keep N c r pre w suffix out saved.

Lemma bound_forget_reads : forall origin i init es z a M tau own ret K H P keep,
  bound_along origin i init es z a M tau own ret K H P keep ->
  bound_response_kept i init es z a M tau own ret K H P keep.
Proof.
  intros * (N & c & r & pre & w & post & out & h & _ & Run).
  now exists N,c,r,pre,w,post,out,h.
Qed.

Lemma bound_kept : forall origin i init es z a M tau own ret K H P keep,
  bound_along origin i init es z a M tau own ret K H P keep ->
  bound_response origin i init es z a M tau own ret K H P.
Proof.
  intros * (N & c & r & pre & w & post & out & h & Flow & Cut & Beg & Tail & Back & At & Reply & _ & Result).
  exists N,c,r,pre,w,post,out,h. split;[exact Flow|].
  exact (conj Cut (conj Beg (conj Tail (conj Back (conj At (conj Reply Result)))))).
Qed.

Lemma upper_return_framed : forall origin i init es z a M tau own ret K d w s c H g cs R dest ps x rs u,
  let P := limit_frame c d w s rs u M in
  let G := limit_stack c d ret K in let n := upper_clock c in let y := high_amount w s in
  calling (snd z) = Some dest -> a < d -> d < c -> lookup a M = Some (Cell g (around H cs)) ->
  constraint_response (outgoing R = None) origin i init es z a n P ps (x + y) tau own high_entry G (factor_memory n y P) R ->
  bound_along origin i init es z a M tau own ret K H (upper_written g cs ps x w s)
    (fun U => ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
      receivers_before i init (List.length es) ->
      forall addr stamp terms0 value, a < addr -> addr < d -> lookup addr M = Some (Cell stamp (enc_expression terms0 value)) ->
        stored_terms R addr terms0 -> stored_terms U addr terms0).
Proof.
  intros * End Early Later Read (gen & header & other & N & f & r & prefix & [data state] & post &
    site & h & Seen & Flow & Cut & Beg & Tail & Place & At & Time & Record & _ & Frame).
  cbn [snd] in Place. subst state.
  assert (Get : lookup a P = Some (Cell g (around H cs))).
  { unfold P,limit_frame,upper_frame,factor_memory,held_sub.
    rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. exact Read. }
  rewrite Get in Seen.
  assert (Same : g = gen /\ H = header /\ cs = other).
  { destruct H,header. unfold around in Seen. cbn in Seen. injection Seen as <- <- <- <- <- <- <- <- <-.
    repeat split. }
  destruct Same as [<- [<- <-]].
  destruct (constraint_effect _ _ _ _ _ _ _ _ _ Get Record) as [Bound (j & list & Eq & Exact)].
  assert (Changed : N = limit_frame c d w s rs u (update a (Cell j (around H list)) M)).
  { rewrite Eq. unfold P,limit_frame,upper_frame,factor_memory,held_sub.
    now rewrite !NativeUnrTableTree.update_cons_ne by lia. }
  set (L := update a (Cell j (around H list)) M).
  rewrite Changed in At.
  destruct (returned_in_run i init es z prefix data site post tau own h high_entry G
    (limit_frame c d w s rs u L) f (Normal r) ret K (State L f) (Normal r) [] dest Cut Beg Tail End At
    (limit_return (actual i) L f c d w s rs u ret K (Normal r) Bound))
    as (pre & z0 & suffix & out & saved & ReturnPath & Len & Start & Path & Back & Done & Keep).
  exists L,f,r,pre,z0,suffix,out,saved. split;[exact (through_join _ _ _ _ _ _ Flow ReturnPath)|].
  split;[exact Len|]. split;[exact Start|]. split;[exact Path|].
  split;[exact Back|]. split;[exact Done|]. split.
  - destruct Bound as [->| ->];[now left|right;exists constant_message;now split;[|left]].
  - split.
    { intros Ok Ready Ow Fit Earlier Prior addr stamp terms0 value Other Small CellAt Held.
      injection Ok as ->. rewrite Changed in Frame.
      assert (Base : lookup addr L = Some (Cell stamp (enc_expression terms0 value))).
      { unfold L. now rewrite NativeCxxHeapLogic.lookup_update_other by lia. }
      assert (Next : lookup addr (limit_frame c d w s rs u L) = Some (Cell stamp (enc_expression terms0 value))).
      { unfold limit_frame,upper_frame,factor_memory,held_sub.
        now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
      assert (Old : lookup addr P = Some (Cell stamp (enc_expression terms0 value))).
      { unfold P,limit_frame,upper_frame,factor_memory,held_sub.
        now rewrite !NativeCxxHeapLogic.lookup_cons_ne by lia. }
      refine (Keep _ _ eq_refl eq_refl Ready Ow Fit Earlier Prior addr stamp _ terms0 value Next Base _).
      refine (Frame _ eq_refl addr stamp terms0 value ltac:(unfold n,upper_clock;lia) _ Old Next Held).
      unfold factor_memory. now rewrite NativeCxxHeapLogic.lookup_cons_ne by (unfold n,upper_clock;lia). }
    exists j,list. exact (conj eq_refl Exact).
Qed.

Lemma kept_response_mono : forall origin i init es z a M tau own ret K H P (keep result : heap -> Prop),
  (forall R, keep R -> result R) ->
  bound_along origin i init es z a M tau own ret K H P keep ->
  bound_along origin i init es z a M tau own ret K H P result.
Proof.
  intros * Apply (N & c & r & pre & w & post & out & h & Flow & Cut & Beg & Tail & Back & At & Reply & Keep & Result).
  exists N,c,r,pre,w,post,out,h. split;[exact Flow|].
  split;[exact Cut|]. split;[exact Beg|]. split;[exact Tail|]. split;[exact Back|]. split;[exact At|].
  split;[exact Reply|]. split;[intros OK;exact (Apply _ (Keep OK))|exact Result].
Qed.

Lemma upper_rows_return : forall origin i init es z a M tau own ret K d w s c H g cs R dest ps x rs u,
  let P := limit_frame c d w s rs u M in
  let G := limit_stack c d ret K in let n := upper_clock c in let y := high_amount w s in
  calling (snd z) = Some dest -> a < d -> d < c -> lookup a M = Some (Cell g (around H cs)) ->
  constraint_response (outgoing R = None) origin i init es z a n P ps (x + y) tau own high_entry G (factor_memory n y P) R ->
  bound_along origin i init es z a M tau own ret K H (upper_written g cs ps x w s)
    (fun U => ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
      receivers_before i init (List.length es) ->
      forall addr stamp, a < addr -> addr < d -> lookup addr M = Some (Cell stamp (enc_expression ps x)) ->
        stored_terms R addr ps -> stored_terms U addr ps).
Proof.
  intros * End Early Later Read Upper.
  refine (kept_response_mono origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (upper_return_framed origin i init es z a M tau own ret K d w s c H g cs R dest ps x rs u End Early Later Read Upper)).
  intros U Keep Ready Ow Fit Earlier Prior addr stamp.
  exact (Keep Ready Ow Fit Earlier Prior addr stamp ps x).
Qed.

Lemma upper_return : forall origin i init es z a M tau own ret K d w s c H g cs R dest,
  let ps := [(0,1%Z)] in let P := limit_frame c d w s negative_terms 0 M in
  let G := limit_stack c d ret K in let n := upper_clock c in let y := high_amount w s in
  calling (snd z) = Some dest -> a < d -> d < c -> lookup a M = Some (Cell g (around H cs)) ->
  constraint_response (outgoing R = None) origin i init es z a n P ps y tau own high_entry G (factor_memory n y P) R ->
  bound_response origin i init es z a M tau own ret K H (upper_written g cs ps 0 w s).
Proof.
  intros * End Early Later Read Upper.
  eapply bound_kept. exact (upper_rows_return origin i init es z a M tau own ret K d w s c H g cs R dest ps 0%Z negative_terms 0%Z
    End Early Later Read Upper).
Qed.

Lemma bounds_framed : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall origin a M f ty w s d tau own ret K R stamp ix val more value rs u rho held mem cmd J,
  let ps := (ix,val)::more in let q := at_cell f in let L := held_sub d rs u M in
  let k := lower_entry a q ty d in let F := result_stack d ret K in
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> NativeCxxLogic.below d M ->
  a < f -> root ty <> a -> lookup f M = Some (Cell stamp (enc_expression ps value)) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w -> stored_terms R f ps ->
  rows_fit ps -> fits_wide value -> rows_fit rs -> LinearCanonical.increasing rs ->
  constraint_response True origin i init es z a (S (S d)) L rs (u + Semantics.min_int w s) tau own k F M R ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists g H cs, lookup a M = Some (Cell g (around H cs)) /\
    bound_along origin i init es z a M tau own ret K H (bounds_written g cs ps value w s rs u)
      (fun last => forall addr gen ys v, a < addr -> lookup addr M = Some (Cell gen (enc_expression ys v)) ->
        stored_terms R addr ys -> stored_terms last addr ys).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Early Apart CellAt Ty Width Donor Valid Safe FitRows Order
    (g & H & cs & N & c & r & prefix & [data state] & post & site & h &
     Get & Flow & Cut & Beg & Tail & Place & At & Time & Record & _ & Frame).
  cbn [snd] in Place. subst state.
  pose proof (Low _ _ CellAt) as Old.
  assert (Read : lookup a M = Some (Cell g (around H cs))).
  { unfold L,held_sub in Get. rewrite NativeCxxHeapLogic.lookup_cons_ne in Get by lia. exact Get. }
  destruct Record as [[-> [Wide [Size Eq]]]|[-> Eq]].
  + subst N. set (lo := (u + Semantics.min_int w s)%Z).
    set (ys := cs ++ [constraint_value (kept_pairs rs) lo]).
    set (next := Cell (S g) (around H ys)).
    set (U := update a next L).
    assert (Layout : U = held_sub d rs u (update a next M)).
    { unfold U,L,held_sub. now rewrite NativeUnrTableTree.update_cons_ne by lia. }
    assert (Stored : lookup f L = Some (Cell stamp (enc_expression ps value))).
    { unfold L,held_sub. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
    assert (New : lookup f U = Some (Cell stamp (enc_expression ps value))).
    { unfold U. now rewrite NativeCxxHeapLogic.lookup_update_other by lia. }
    assert (TypeAt : fetch U ty = Some (type_value w s)).
    { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Ty Low).
      unfold U,L,held_sub,fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Apart.
      rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact Ty. }
    pose proof (Frame _ eq_refl f stamp ps value ltac:(lia) CellAt Stored New Donor) as Held.
    destruct (upper_rows_framed i init es z Ready Ow Fit Earlier Prior prefix data site post tau own h F
      U c a f ty d w s H (S g) ys stamp ix val more value rho held mem cmd J Cut Beg Tail End At
      (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Get) New TypeAt Width Held Valid Safe) as [Done|(RR & Available & Upper)].
    { now left. }
    right. exists g,H,cs. split;[exact Read|].
    rewrite Layout in Upper.
    destruct (upper_return_framed prefix i init es z a (update a next M) tau own ret K d w s c H (S g) ys RR dest ps value rs u
      End ltac:(lia) ltac:(lia) (NativeCxxHeapLogic.lookup_update_same _ _ _ _ Read) Upper)
      as (B & n & ans & pre & point & suffix & out & saved & ReturnPath & Split & Before & After & Here & Live &
          Reply & Preserved & gen & list & Change & Exact).
    exists B,n,ans,pre,point,suffix,out,saved. split;[exact (through_join _ _ _ _ _ _ Flow ReturnPath)|].
    split;[exact Split|]. split;[exact Before|].
    split;[exact After|]. split;[exact Here|]. split;[exact Live|]. split;[exact Reply|].
    split.
    { intros Ok addr gen0 terms0 val0 Apart0 Cell0 Held0.
      pose proof (Low _ _ Cell0) as Before0.
      assert (InL : lookup addr L = Some (Cell gen0 (enc_expression terms0 val0))).
      { unfold L,held_sub. now rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. }
      assert (InU : lookup addr U = Some (Cell gen0 (enc_expression terms0 val0))).
      { unfold U. now rewrite NativeCxxHeapLogic.lookup_update_other by lia. }
      refine (Preserved Ok Ready Ow Fit Earlier Prior addr gen0 terms0 val0 Apart0 Before0 _
        (Available _ _ _ _ InU (Frame _ eq_refl addr gen0 terms0 val0 ltac:(lia) Cell0 InL InU Held0))).
      now rewrite NativeCxxHeapLogic.lookup_update_other by lia. }
    exists gen,list. rewrite NativeCxxHeapLogic.update_update in Change. split;[exact Change|].
    intro OK. split.
    * exact FitRows.
    * split;[exact Order|]. split;[exact (conj Wide (conj Size (conj eq_refl eq_refl)))|].
      exact (Exact OK).
  + subst N. right. exists g,H,cs. split;[exact Read|].
    set (bad := Normal (rejected (NativeKernelSubtractDiagnostic.malformed constant_message))).
    destruct (returned_in_run i init es z prefix data site post tau own h k F L c bad ret K
      (State M (S c)) bad [] dest Cut Beg Tail End At (limit_low_error _ _ _ _ _ _ _ _ _ _ _))
      as (pre & x & suffix & out & saved & ReturnPath & Split & Before & After & Here & Live & _).
    exists M,(S c),(rejected (NativeKernelSubtractDiagnostic.malformed constant_message)),pre,x,suffix,out,saved. split;[exact (through_join _ _ _ _ _ _ Flow ReturnPath)|].
    split;[exact Split|]. split;[exact Before|].
    split;[exact After|]. split;[exact Here|]. split;[exact Live|]. split.
    * right. exists constant_message. now split;[|left].
    * split;[discriminate|]. eapply failed_limit;[exact Read|discriminate].
Qed.

Lemma bounds_rows : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall origin a M f ty w s d tau own ret K R stamp ix val more value rs u rho held mem cmd J,
  let ps := (ix,val)::more in let q := at_cell f in let L := held_sub d rs u M in
  let k := lower_entry a q ty d in let F := result_stack d ret K in
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> NativeCxxLogic.below d M ->
  a < f -> root ty <> a -> lookup f M = Some (Cell stamp (enc_expression ps value)) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w -> stored_terms R f ps ->
  rows_fit ps -> fits_wide value -> rows_fit rs -> LinearCanonical.increasing rs ->
  constraint_response True origin i init es z a (S (S d)) L rs (u + Semantics.min_int w s) tau own k F M R ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists g H cs, lookup a M = Some (Cell g (around H cs)) /\
    bound_along origin i init es z a M tau own ret K H (bounds_written g cs ps value w s rs u)
      (fun last => stored_terms last f ps).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Early Apart CellAt Ty Width Donor Valid Safe FitRows Order Response.
  destruct (bounds_framed i init es z Ready Ow Fit Earlier Prior origin a M f ty w s d tau own ret K R stamp ix val
    more value rs u rho held mem cmd J End Low Early Apart CellAt Ty Width Donor Valid Safe FitRows Order Response)
    as [Done|(g & H & cs & Read & Both)];[now left|right].
  exists g,H,cs. split;[exact Read|].
  refine (kept_response_mono origin _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Both).
  intros last Keep. exact (Keep f stamp ps value Early CellAt Donor).
Qed.

Lemma bounds_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall origin a M f ty w s d tau own ret K R rho held mem cmd J,
  let ps := [(0,1%Z)] in let q := at_cell f in let L := held_sub d negative_terms 0 M in
  let k := lower_entry a q ty d in let F := result_stack d ret K in
  let dest := at_host i rho held mem cmd J in
  calling (snd z) = Some dest -> NativeCxxLogic.below d M ->
  a < f -> root ty <> a -> lookup f M = Some (Cell 1 (enc_expression ps 0)) ->
  fetch M ty = Some (type_value w s) -> NativeKernelLinear.machine_width w -> stored_terms R f ps ->
  constraint_response True origin i init es z a (S (S d)) L negative_terms (Semantics.min_int w s) tau own k F M R ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists g H cs, lookup a M = Some (Cell g (around H cs)) /\
    bound_response origin i init es z a M tau own ret K H (bounds_written g cs ps 0 w s negative_terms 0).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Low Early Apart CellAt Ty Width Donor Result.
  destruct (bounds_rows _ _ _ _ Ready Ow Fit Earlier Prior origin a M f ty w s d tau own ret K R
    1 0 1%Z [] 0%Z negative_terms 0%Z rho held mem cmd J End Low Early Apart CellAt Ty Width Donor)
    as [Done|(g & H & cs & Read & Upper)].
  - split;[split;[unfold fits_index;cbn;lia|cbn [snd];unfold fits_wide;lia]|exact I].
  - unfold fits_wide;lia.
  - unfold negative_terms,rows_fit. cbn. split;[split;[unfold fits_index;cbn;lia|unfold fits_wide;lia]|exact I].
  - constructor;constructor.
  - exact Result.
  - now left.
  - right. exists g,H,cs. split;[exact Read|]. eapply bound_kept. exact Upper.
Qed.

From CppL Require Import NativeUnrTableSingleReturn.

Definition result_at pre i init es z tau own ret K u r :=
  exists y suffix out saved,
    let target := response_point (actual i) tau own saved ret K r 0 in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out target,0) /\ client_at i target (tau,ends ret K u r).

Definition past_result i init es z tau own ret K u r :=
  exists pre, result_at pre i init es z tau own ret K u r.

Definition clear_result i init es z a tau own ret K u r :=
  exists pre, clear_fields i init a pre /\ result_at pre i init es z tau own ret K u r.

Lemma clear_result_forget : forall i init es z a tau own ret K u r,
  clear_result i init es z a tau own ret K u r -> past_result i init es z tau own ret K u r.
Proof. intros * (pre & _ & Run). now exists pre. Qed.

Export NativeUnrTableConstraintRange (no_storage_before_table).

Section UnwindingCalls.
Local Abbreviation table_call := NativeUnrTableRouting.calling.
Lemma no_thrown_result : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall tau own ret K u ex dest, table_call (snd z) = Some dest ->
  NativeCxxLogic.only_allocation ex ->
  ~ past_result i init es z tau own ret K u (Thrown ex).
Proof.
  intros * Ready Ow Fit Earlier. intros * Call Fail (pre & y & post & out & h & Cut & Beg & Tail & Here & At).
  exact (no_storage_before_table _ _ _ Ready Ow Fit Earlier pre y post z out tau own h K u ex dest
    ltac:(now rewrite Cut,length_app) Beg Tail Here At Call Fail).
Qed.

End UnwindingCalls.

Lemma advance_result_at : forall pre i init es z tau own k K M d prior ret J u result cost dest,
  calling (snd z) = Some dest ->
  result_at pre i init es z tau own k K (State M d) prior ->
  passage (actual i) cost (ends k K (State M d) prior) (ends ret J u result) ->
  exists prefix, only_reads i init pre prefix /\ result_at prefix i init es z tau own ret J u result.
Proof.
  intros * End ([data point] & post & out & h & Cut & Beg & Tail & Here & At) Text.
  cbn [snd] in Here. subst point.
  destruct (returned_in_run i init es z pre data out post tau own h k K M d prior ret J u result cost dest
    Cut Beg Tail End At Text) as (prefix & y & suffix & site & saved & ReturnPath & Split & Before & After & Back & Live & _).
  exists prefix. split;[exact ReturnPath|]. exists y,suffix,site,saved. exact (conj Split (conj Before (conj After (conj Back Live)))).
Qed.

Lemma advance_result : forall i init es z tau own k K M d prior ret J u result cost dest,
  calling (snd z) = Some dest ->
  past_result i init es z tau own k K (State M d) prior ->
  passage (actual i) cost (ends k K (State M d) prior) (ends ret J u result) ->
  past_result i init es z tau own ret J u result.
Proof.
  intros * End [pre Run] Text.
  destruct (advance_result_at pre i init es z tau own k K M d prior ret J u result cost dest End Run Text)
    as (next & _ & At). now exists next.
Qed.

Lemma advance_clear : forall i init es z a tau own k K M d prior ret J u result cost dest,
  calling (snd z) = Some dest ->
  clear_result i init es z a tau own k K (State M d) prior ->
  passage (actual i) cost (ends k K (State M d) prior) (ends ret J u result) ->
  clear_result i init es z a tau own ret J u result.
Proof.
  intros * End (pre & Clear & Run) Text.
  destruct (advance_result_at pre i init es z tau own k K M d prior ret J u result cost dest End Run Text)
    as (next & Flow & At).
  exists next. exact (conj (clear_through_reads _ _ _ _ _ Clear Flow) At).
Qed.

Lemma negation_aborted : forall i init es z origin f n L tau own ret resume K e dest,
  calling (snd z) = Some dest ->
  serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))] = Some e ->
  negation_reached origin i init es z f n L tau own ret (Caller resume :: K) ->
  past_result i init es z tau own resume K (State L (after_product n)) (Thrown e).
Proof.
  intros * End Failure Reached.
  unfold negation_reached in Reached. cbv zeta in Reached. rewrite Failure in Reached.
  destruct Reached as (prefix & data & post & site & h & Cut & Beg & Tail & At).
  set (c := S (S n)).
  set (M := product_memory (working (S n) (factor_memory n (-1) L) 0 [] 0) c (-1)).
  set (F := Automatic c :: scale_stack n negated_return (Caller ret :: Caller resume :: K)).
  refine (advance_result i init es z tau own resume F M (after_product n) (Thrown e)
    resume K _ _ [] dest End _ _).
  - exists prefix, (data,(A.outside false site (actual i,(tau,NativeUnrBufferHost.PUnwound e F own h)),0)),post,site,h.
    exact (conj Cut (conj Beg (conj Tail (conj eq_refl At)))).
  - unfold F,M. do 3 apply pass_drop.
    do 3 (refine (crossing _ _ (Action Unwind) _ _ [] _ _ _);[exact I|intros;reflexivity|]).
    apply resting.
Qed.

Definition registered_bounds i init es z a tau own K M f w ty k :=
  let n := S (S (S (S f))) in
  let L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M in
  match snd (single_result i M f 0) with
  | Thrown _ => False
  | Normal _ => (w = 0 /\ exists start, clear_fields i init a start /\
      zero_bound start i init es z a tau own (Automatic f :: K) M f ty k) \/
    match serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))] with
    | Some _ => False
    | None => exists resume sign g H cs start, clear_fields i init a start /\
        bound_continues a f ty k resume /\
        fetch L ty = Some (type_value w sign) /\ NativeKernelLinear.machine_width w /\
        lookup a L = Some (Cell g (around H cs)) /\
        bound_response start i init es z a L tau own resume (Automatic f :: K) H
          (bounds_written g cs [(0,1%Z)] 0 w sign negative_terms 0)
    end
  end.

Lemma registered_return : forall i init es z a idx tau own K k M f w ty rho held mem cmd J,
  let dest := at_host i rho held mem cmd J in
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  calling (snd z) = Some dest -> root ty <> a -> arranged a M ->
  past_single i init es z a idx tau own K k M f w ty ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
    (registered_limit i init es z a tau own K M f w ty k /\
     registered_bounds i init es z a tau own K M f w ty k).
Proof.
  intros * Ready Ow Fit Earlier Prior End Apart Layout Single.
  pose proof (registered_in_run i init es z a idx tau own K k M f w ty dest
    Ready Ow Fit Earlier Prior End Layout Single) as Limit.
  destruct Single as (prefix & data & site & e & rest & h & Cut & Beg & Steps & _ & Early & Old & _ & _ &
    events & y & suffix & out & saved & Pieces & Mid & Tail & Here & _ & Live & _).
  pose proof Limit as Response. unfold registered_limit in Response. unfold registered_bounds.
  cbv zeta in Response |- *. destruct (snd (single_result i M f 0)) as [v|err] eqn:Cost.
  2: { exfalso. refine (no_thrown_result _ _ _ _ Ready Ow Fit Earlier tau own (fun _ => k) (Automatic f :: K)
         (fst (single_result i M f 0)) err dest End _ _).
       { unfold single_result in Cost.
         destruct (serve (actual i) (S (S f)) 0 [Row (i_key T_terms) (i_value T_terms)]) eqn:Charge;
           [injection Cost as <-;exact (serve_kind _ _ _ _ _ Charge)|discriminate]. }
       exists (prefix ++ events),y,suffix,out,saved. split;[now rewrite Cut,Pieces,app_assoc|].
       split;[exact (routed_join _ _ _ _ _ Beg Mid)|].
       exact (conj Tail (conj Here Live)). }
  destruct Response as [Zero|Bound];[right;split;[exact Limit|now left]|].
  set (n := S (S (S (S f)))) in *.
  destruct (serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))]) as [err|] eqn:Alloc.
  { exfalso. destruct Bound as (resume & start & Reached).
    exact (no_thrown_result _ _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ End
      (serve_kind _ _ _ _ _ Alloc) (negation_aborted _ _ _ _ start _ _ _ _ _ _ _ _ _ _ End Alloc Reached)). }
  destruct Bound as (resume & sign & R & start & Clear & Resume & Low & Donor & TypeAt & Width & Change).
  set (L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M).
  destruct (bounds_in_run i init es z Ready Ow Fit Earlier Prior
    start a L f ty w sign (after_negation n) tau own resume (Automatic f :: K) R rho held mem cmd J
    End Low ltac:(lia) Apart (NativeCxxHeapLogic.lookup_cons_eq _ _ _) TypeAt Width Donor Change)
    as [Done|(g & H & cs & Read & Returned)];[now left|].
  right. split;[exact Limit|]. right. exists resume,sign,g,H,cs,start. split;[exact Clear|]. split;[exact Resume|].
  exact (conj TypeAt (conj Width (conj Read Returned))).
Qed.

From CppL Require Import NativeUnrTableVariableFailure NativeUnrTablePathRecurse NativeUnrTableCompared.

Lemma resume_after_bound : forall a index key frame t ty factors conversion result yes no rest cont ret b f resume,
  let tail := SSeq (division_selection conversion result yes no) rest in
  let c := with_bound a index key frame t ty factors variable_kind None tail cont ret (at_cell b) f in
  let dest := select_code a index key frame t ty factors (at_cell b) (at_cell f) variable_kind None
    conversion result yes no (fun env => run_statement variable_kind None env rest cont) (fun u => Leave (Leave (ret u))) in
  bound_continues a f ty c resume ->
  forall E K M d,
    passage E [] (Running (resume (accepted VUnit)) K (State M d)) (Running dest K (State M (S d))) /\
    forall err, NativeKernelInterface.core_error err ->
      passage E (copy_request err (S d)) (Running (resume (rejected err)) K (State M d))
        (ends (fun v => Leave (Leave (ret (CReturn v)))) K
          (State M (after err (S d))) (refused_index E d err)).
Proof.
  intros a index key frame t ty factors conversion result yes no rest cont ret b f resume tail c dest (peek & Start & Apply) E K M d.
  let hd := eval hnf in c in change c with hd in Start.
  injection Start as <-. specialize (Apply []).
  lazymatch type of Apply with ?lhs = _ => let hd := eval hnf in lhs in change lhs with hd in Apply end.
  unfold bound_code in Apply. injection Apply as <-.
  split.
  - expose_source. apply pass_begin. expose_source.
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
    apply pass_leave. apply resting.
  - intros err Error. expose_source. apply pass_begin. expose_source.
    eapply pass_load;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
    exact (handle_rejected E a index key frame t ty factors tail cont ret b f d K M err Error).
Qed.

Definition selected_response i init es z a tau own K select ret M c (r : ending rv) :=
  match r with
  | Normal (RVal (VExp _ _ false err)) =>
      past_result i init es z tau own (fun v => Leave (Leave (ret (CReturn v)))) K
        (State M (after err (S c))) (refused_index (actual i) c err)
  | Normal _ => clear_result i init es z a tau own (fun _ => select) K (State M (S c)) r
  | Thrown _ => past_result i init es z tau own (fun _ => select) K (State M c) r
  end.

Definition selection_reached i init es z a tau own K M f w ty index key frame t factors
    conversion result yes no rest cont ret b :=
  let select := select_code a index key frame t ty factors (at_cell b) (at_cell f) variable_kind None
    conversion result yes no (fun env => run_statement variable_kind None env rest cont) (fun u => Leave (Leave (ret u))) in
  let k := with_bound a index key frame t ty factors variable_kind None
    (SSeq (division_selection conversion result yes no) rest) cont ret (at_cell b) f in
  registered_bounds i init es z a tau own K M f w ty k /\
  let n := S (S (S (S f))) in let F := Automatic f :: K in
  let L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M in
  match snd (single_result i M f 0) with
  | Thrown _ => False
  | Normal _ => (w = 0 /\ selected_response i init es z a tau own F select ret L (S (S (S f))) (Normal (accepted VUnit))) \/
    match serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))] with
    | Some _ => False
    | None => exists sign g H cs N c value, let r := Normal value in
        fetch L ty = Some (type_value w sign) /\ NativeKernelLinear.machine_width w /\
        lookup a L = Some (Cell g (around H cs)) /\ limit_reply r /\
        limit_state a L H (bounds_written g cs [(0,1%Z)] 0 w sign negative_terms 0) N r /\
        selected_response i init es z a tau own F select ret N c r
    end
  end.

Lemma selection_in_run : forall i init es z a tau own K M f w ty index key frame t factors
    conversion result yes no rest cont ret b dest,
  let tail := SSeq (division_selection conversion result yes no) rest in
  let k := with_bound a index key frame t ty factors variable_kind None tail cont ret (at_cell b) f in
  let sel := select_code a index key frame t ty factors (at_cell b) (at_cell f) variable_kind None
    conversion result yes no (fun env => run_statement variable_kind None env rest cont) (fun u => Leave (Leave (ret u))) in
  calling (snd z) = Some dest ->
  registered_bounds i init es z a tau own K M f w ty k ->
  selection_reached i init es z a tau own K M f w ty index key frame t factors conversion result yes no rest cont ret b.
Proof.
  intros i init es z a tau own K M f w ty index key frame t factors conversion result yes no rest cont ret b dest
    tail k sel End Bounds. unfold selection_reached. cbv zeta. split;[exact Bounds|].
  fold sel. unfold registered_bounds in Bounds. cbv zeta in Bounds.
  set (F := Automatic f :: K) in *. set (L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M) in *.
  destruct (snd (single_result i M f 0));[|exact Bounds].
  pose proof (resume_after_bound a index key frame t ty factors conversion result yes no rest cont ret b f) as Next.
  destruct Bounds as [(Zero & start & Before & resume & pre & y & post & out & saved & Resume & Flow & Run)|Positive].
  - left. split;[exact Zero|]. set (c := S (S (S f))).
    refine (advance_clear i init es z a tau own resume F L c (Normal (accepted VUnit)) (fun _ => sel)
      F (State L (S c)) (Normal (accepted VUnit)) [] dest End _ (proj1 (Next resume Resume (actual i) F L c))).
    exists pre. split;[exact (clear_through_reads _ _ _ _ _ Before Flow)|]. now exists y,post,out,saved.
  - right. set (n := S (S (S (S f)))) in *.
    destruct (serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))]);[exact Positive|].
    destruct Positive as (resume & sign & g & H & cs & start & Before & Resume & TypeAt & Width & Get & N & c & r &
      pre & y & post & out & saved & Flow & Cut & Beg & Tail & Here & At & Reply & Change).
    exists sign,g,H,cs,N,c,r. split;[exact TypeAt|]. split;[exact Width|]. split;[exact Get|].
    split;[exact Reply|]. split;[exact Change|].
    assert (Returned : past_result i init es z tau own resume F (State N c) (Normal r))
      by (exists pre,y,post,out,saved; exact (conj Cut (conj Beg (conj Tail (conj Here At))))).
    destruct (Next resume Resume (actual i) F N c) as [Pass Reject].
    destruct Reply as [->|(msg & -> & _)].
    + exact (advance_clear i init es z a tau own resume F N c _ (fun _ => sel) F (State N (S c))
        (Normal (accepted VUnit)) [] dest End ltac:(exists pre;split;[exact (clear_through_reads _ _ _ _ _ Before Flow)|];
          exists y,post,out,saved;exact (conj Cut (conj Beg (conj Tail (conj Here At))))) Pass).
    + set (err := NativeKernelSubtractDiagnostic.malformed msg) in *.
      assert (Error : NativeKernelInterface.core_error err) by (exists 6%Z,msg;split;[lia|reflexivity]).
      exact (advance_result i init es z tau own resume F N c _ (fun v => Leave (Leave (ret (CReturn v))))
        F (State N (after err (S c))) (refused_index (actual i) c err) _ dest End Returned (Reject err Error)).
Qed.
