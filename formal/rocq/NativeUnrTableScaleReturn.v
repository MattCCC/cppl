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
From CppL Require Import NativeUnrTableRegistrationFlow NativeUnrTableSubtractText
  NativeUnrTableSubtractReference NativeUnrTableSites NativeUnrTableInitialBuilder NativeUnrTableCacheMiss NativeUnrTableRegistrationTerms
  NativeUnrTableBirth NativeUnrTableAllocation NativeUnrTableSearch NativeUnrTableLogic.
From CppL Require NativeUnrTableCacheTag NativeUnrTableRecorded NativeCxxHeapLogic
  NativeUnrSource NativeUnrMarks NativeUnrTableBuilder NativeKernelLinearConstraints.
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

From CppL Require Import NativeUnrTableBuildNegated NativeUnrTableScaleProduct NativeUnrTableScaleText
  NativeUnrTableSubtractResult NativeUnrTableRangeSteps NativeUnrTablePathStep NativeUnrTableInsert
  NativeUnrTableScaleInvocation NativeUnrTableSubtractLoop NativeUnrTableCopiedRows NativeUnrTableSumCalls.
Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.
Local Abbreviation row_iter q j := (RVal (VIter q j)).
Local Abbreviation range_loop := (NativeUnrSource.turns_over 123 125).

Definition bound_loop f n :=
  let q := stamped 1 (terms f) in
  turn_cont q 0 1 0 (scale_body (S n) n (at_cell f)) (scale_ret n (at_cell f)).
Definition negative_terms : list (nat * Z) := [(0,(-1)%Z)].
Definition product_frame L n := working (S n) (factor_memory n (-1) L) 1 negative_terms 0.
Definition after_product n := S (product_clock (S (S n))).
Definition after_negation n := S (S (S (S (after_product n)))).

Lemma retained_single : forall f n L,
  let N := product_frame L n in
  f < n -> lookup f L = Some (Cell 1 (enc_expression [(0,1%Z)] 0)) ->
  map_at T_terms [(V_index 0,V_wide 1)] 1 (State N (after_product n)) (terms f) /\
  fetch N (constant_field (at_cell f)) = Some (V_wide 0).
Proof.
  intros * Old CellAt.
  assert (There : lookup f N = Some (Cell 1 (enc_expression [(0,1%Z)] 0))).
  { unfold N,product_frame,working,factor_memory.
    do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by lia. exact CellAt. }
  split.
  - exists (enc_expression [(0,1%Z)] 0). exact (conj There (conj (or_introl eq_refl) eq_refl)).
  - exact (NativeCxxLogic.fetch_member _ _ F_constant _ _
      (NativeCxxHeapLogic.fetch_cell _ _ _ _ There) eq_refl).
Qed.

Lemma advance_bound : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K f n L ret dest,
  let M := product_frame L n in let c := after_product n in
  let cmd := bound_loop f n CNext in let G := Caller ret :: K in let F := scale_stack n negated_return G in
  let first := at_host i tau own h cmd F in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix x -> runs x (e::rest) z ->
  calling (snd z) = Some dest -> src own h = State M c ->
  f < n -> lookup f L = Some (Cell 1 (enc_expression [(0,1%Z)] 0)) ->
  exists pre y suffix out saved,
    let start := at_host i tau own saved (ret (successful negative_terms 0)) K in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\
    client_at i start (tau,Running (ret (successful negative_terms 0)) K (State L (after_negation n))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End Source Old CellAt.
  destruct (retained_single f n L Old CellAt) as [Map Zero].
  set (p := terms f). set (q := stamped 1 p).
  set (code := scale_body (S n) n (at_cell f)). set (leave := scale_ret n (at_cell f)).
  set (resume := fun it => range_loop 0 it (row_iter q 1) code leave).
  assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (read_rows _ _ _ Ready Ow Fit Earlier Prior prefix data (snd x) e rest z dest tau own h F
    125 [row_iter q 0] resume M c p T_terms [(V_index 0,V_wide 1)] Lt Beg eq_refl Tail End
    Source eq_refl eq_refl (map_fetch _ _ _ _ _ Map))
    as (At & s & slot & tag & fs & y & post & out & back & tree & Parts & Head & More & Found & Text &
      Returned & Saved & _ & Addr & Stored & Count & Blocks).
  pose proof (located_at (fst data) (actual i) tau own h 125 [row_iter q 0] resume F
    p slot s eq_refl Addr Found) as Located.
  pose proof (proj2 (numbered_run _ _ _ _ _ Beg)) as Low.
  rewrite Located in Text. destruct (space (fst data)) as [D m] eqn:Heap.
  destruct (nth_error (cells tree) 0) as [node|] eqn:Here.
  2: { apply nth_error_None in Here. cbn [List.length] in Count. lia. }
  destruct (range_continue i (turn (actual i)) (local_store s) tau own h F M c T_terms _ 1 p D m
     (calls (fst data)) (claims (fst data)) slot tag tree 0 node 0 code leave CNext
      Count Map Low Stored Here (or_introl eq_refl) At)
    as (events & ns & Path & _ & _ & _ & Trace & Seen).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Path eq_refl) as [_ Eq].
  injection Eq as Site Back. subst back.
  assert (AtLeave : client_at i (at_host i tau own h (leave CNext) F) (tau,Running (leave CNext) F (State M c))).
  { exact Seen. }
  assert (Return : passage (actual i) [] (Running (leave CNext) F (State M c))
    (Running (ret (successful negative_terms 0)) K (State L (after_negation n)))).
  { refine (passage_join (actual i) [] _ _ [] _
      (end_scale (actual i) L c n (at_cell f) 1 negative_terms 0 (-1) negated_return G
        (running_below _ _ _ _ _ _ _ _ AtLeave) Zero _ _) _).
    - unfold NativeKernelObjects.fits_wide;lia.
    - unfold NativeKernelObjects.fits_wide;lia.
    - refine (negate_exit (actual i) L (after_negation n) negative_terms 0
        (Normal (successful negative_terms 0)) ret K _).
      left. split;[unfold NativeKernelObjects.fits_wide;lia|reflexivity]. }
  destruct (client_progress i _ ns (turn (actual i)) tau own h (leave CNext) F M c ret K
    (State L (after_negation n)) (Normal (successful negative_terms 0)) [] Trace AtLeave Return)
    as (pre & gap & final & _ & _ & Walk & _ & Last).
  destruct y as [before state]. cbn [snd] in Returned. subst state.
  destruct (client_prefix _ _ _ Walk before out post z dest More End)
    as (now & suffix & Split & Next & Remaining).
  exists ((prefix ++ fs) ++ gap), (now,(A.outside false out
    (at_host i tau own final (ret (successful negative_terms 0)) K),0)),suffix,out,final.
  split;[now rewrite Cut,Parts,Split,!app_assoc|].
  split;[exact (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Beg Head) Next)|].
  exact (conj Remaining (conj eq_refl Last)).
Qed.

Definition coefficient_at f := NativeUnrSource.row_at (stamped 1 (terms f)) 0.
Definition scaled_put f n := put_product (S n) (coefficient_at f) (S (S n)) (bound_loop f n).

Definition product_request i init es z f n M tau own K :=
  exists prefix data e rest site h slot tag,
    let c := S (S n) in let N := product_memory M c (-1) in
    let cmd := scaled_put f n in let F := Automatic c :: K in
    let first := at_host i tau own h cmd F in let x := (data,(A.outside false site first,0)) in
    es = prefix ++ e :: rest /\ runs (initial i init) prefix x /\ runs x (e::rest) z /\
    src own h = State N (product_clock c) /\ addresses (fst data) (terms (S n)) = Some slot /\
    table_in (memory (space (fst data))) slot tag Leaf /\ local_attachment i (fst data) cmd (src own h) /\
    exists events y suffix out saved donor version tree,
      let reply := coefficient_result (actual i) (State N (product_clock c)) (S n) 0 (-1) in
      let k := drop_product (bound_loop f n) in
      let back := response_point (actual i) tau own saved k F (snd reply) 0 in
      e :: rest = events ++ suffix /\ runs x events y /\ runs y suffix z /\
      snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
      client_at i back (tau,ends k F (fst reply) (snd reply)) /\
      addresses (fst (fst y)) (terms f) = Some donor /\
      table_in (memory (space (fst (fst y)))) donor version tree /\ rows tree = [(V_index 0,V_wide 1)].

Definition negation_reached i init es z n L tau own ret K :=
  let c := S (S n) in let d := after_product n in
  let M := product_memory (working (S n) (factor_memory n (-1) L) 0 [] 0) c (-1) in
  let F := Automatic c :: scale_stack n negated_return (Caller ret :: K) in
  match serve (actual i) (product_clock c) 0 [Row (RInt (KU 32)) (RInt (KI 128))] with
  | Some err =>
      exists prefix data post site h,
        let back := (actual i,(tau,NativeUnrBufferHost.PUnwound err F own h)) in
        let y := (data,(A.outside false site back,0)) in
        es = prefix ++ post /\ runs (initial i init) prefix y /\ runs y post z /\
        client_at i back (tau,Unwound err F (State M d))
  | None =>
      exists prefix y post site h,
        let next := at_host i tau own h (ret (successful negative_terms 0)) K in
        es = prefix ++ post /\ runs (initial i init) prefix y /\ runs y post z /\
        snd y = (A.outside false site next,0) /\
        client_at i next (tau,Running (ret (successful negative_terms 0)) K (State L (after_negation n)))
  end.

Lemma product_resumed : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall tau own K f n L ret r b st u rho cmd J held mem,
  let N := working (S n) (factor_memory n (-1) L) 0 [] 0 in
  let F := scale_stack n negated_return (Caller ret :: K) in
  let dest := at_host i rho held mem cmd J in
  f < n -> lookup f L = Some (Cell 1 (enc_expression [(0,1%Z)] 0)) ->
  product_request i init es z f n N tau own F ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> calling (snd z) = Some dest ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/ negation_reached i init es z n L tau own ret K.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Old CellAt Posted End Call.
  destruct Posted as (pre & data & e & rest & site & h & slot & tag & Split & Before & _ & _ & _ & _ & _ &
    events & y & post & out & saved & donor & version & tree & Parts & Head & Tail & Back & _ & At & Addr & Stored & Rows).
  set (c := S (S n)). set (d := after_product n).
  set (M := product_frame L n). set (turning := bound_loop f n CNext).
  set (cleanup := Leave turning). set (G := Automatic c :: F).
  set (mem0 := (c,Cell 0 (V_wide (-1))) :: M).
  assert (Len : es = (pre ++ events) ++ post) by now rewrite Split,Parts,app_assoc.
  pose proof (routed_join _ _ _ _ _ Before Head) as Start.
  destruct y as [before state]. cbn [snd] in Back. subst state.
  unfold coefficient_result in At,Start,Tail. unfold negation_reached. cbn [next memory] in At,Start,Tail.
  destruct (serve (actual i) (product_clock (S (S n))) 0 [Row (RInt (KU 32)) (RInt (KI 128))]) as [err|] eqn:Serve.
  { right. exists (pre ++ events),before,post,out,saved. exact (conj Len (conj Start (conj Tail At))). }
  assert (Protected : update (S n) (Cell 1 (enc_expression negative_terms 0))
    (product_memory N c (-1)) = mem0).
  { unfold product_memory,N,working. rewrite NativeCxxHeapLogic.update_cons_ne by (unfold c;lia).
    now rewrite NativeCxxHeapLogic.update_cons_eq. }
  set (client0 := at_host i tau own saved cleanup G).
  change (client_at i client0 (tau,Running cleanup G
    (State (update (S n) (Cell 1 (enc_expression negative_terms 0)) (product_memory N c (-1))) d))) in At.
  rewrite Protected in At.
  destruct (read_only_walk i tau own saved cleanup G mem0 d turning F M d At
    (seen_pass_leave ask_event write_event (actual i) c (Cell 0 (V_wide (-1))) M d turning F [] _
      (seen_resting ask_event write_event _ _))) as (gap & live & Path & Quiet & StateAt).
  destruct (client_prefix _ _ _ Path before out post z dest Tail Call)
    as (now & suffix & Cut & More & Remaining).
  set (current := at_host i tau own live turning F). set (pt := (now,(A.outside false out current,0))).
  assert (Length : es = ((pre ++ events) ++ gap) ++ suffix) by now rewrite Len,Cut,app_assoc.
  destruct suffix as [|e0 rest0].
  2: { right. exact (advance_bound i init es z Ready Ow Fit Earlier Prior ((pre ++ events) ++ gap)
      now out e0 rest0 tau own live K f n L ret dest Length (routed_join _ _ _ _ _ Start More)
      Remaining Call StateAt Old CellAt). }
  assert (Same : Some dest = Some current).
  { rewrite <- Call. inversion Remaining;subst;reflexivity. }
  unfold dest,current in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
  assert (Heap : fst r = fst now).
  { assert (Eq : pt = z) by (inversion Remaining;reflexivity).
    rewrite End in Eq. inversion Eq. reflexivity. }
  rewrite Heap. left. left. left. rewrite StateAt.
  destruct (retained_single f n L Old CellAt) as [Map Zero].
  set (entry := (before,(A.outside false out client0,0))).
  assert (Small : List.length (pre ++ events) + List.length gap <= List.length es)
    by (rewrite Length,!length_app;lia).
  assert (Early : f < P.clock (snd entry)).
  { change (f < next (client saved) + 0).
    assert (Time : next (client saved) = d).
    { destruct At as ([_ Base] & _). cbn [snd] in Base. inversion Base. reflexivity. }
    rewrite Time. unfold d,after_product,product_clock. lia. }
  assert (Kept : client_suffix (terms f) entry gap).
  { exists out,client0,current. split;[reflexivity|]. split;[exact Path|].
    refine (terms_quiet _ _ _ Ready Ow Fit Earlier (pre ++ events) entry out client0 gap pt
      false out (turn (actual i)) tau turning F own live current f [(V_index 0,V_wide 1)]
      Small Start More eq_refl Path Quiet Early eq_refl _).
    rewrite StateAt. exact (map_fetch _ _ _ _ _ Map). }
  destruct (table_path_frame NativeUnrTableCacheTag.launched_cache
    _ _ _ Ready Ow Fit Earlier Prior entry gap pt More (pre ++ events) (terms f) donor version tree Small Start
    (client_table_frame _ _ _ Ready Ow Fit Earlier entry gap pt More _ (terms f) donor Start Small Early Kept)
    Addr Stored) as (Found & Table & _).
  intros _ _ _ _. refine (AtCursor _ _ _ _ T_terms [(V_index 0,V_wide 1)] 1 (terms f) 125 tree donor version
    (fun it => range_loop 0 it (row_iter (stamped 1 (terms f)) 1) (scale_body (S n) n (at_cell f))
      (scale_ret n (at_cell f))) (at_cell f) 0 Found (or_intror (or_intror eq_refl)) eq_refl _ Map Table _ _).
  - now rewrite <- rows_cells,Rows.
  - cbn [List.length];lia.
  - discriminate.
Qed.
