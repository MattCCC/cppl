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

Lemma single_ready : forall E a index key frame t ty factors kind cur tail cont ret q K M f,
  let c := after_variables a index key frame t ty factors kind cur tail cont ret q in
  let k := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let s := born (enc_expression [] 0) (State M f) in
  exists resume,
    c = Begin (enc_expression [] 0) resume /\
    recording E [] (Running c K (State M f)) (Running (single_call f index k) (Automatic f :: K) (tick s)).
Proof.
  intros. eexists. split;[reflexivity|].
  apply (seen_pass_begin ask_event write_event).
  lazymatch goal with |- context [Running ?next_cmd _ _] =>
    let reduced := eval hnf in next_cmd in change next_cmd with reduced
  end.
  apply (seen_pass_order ask_event write_event).
  intro choice. cbn [born next].
  assert (Mark : NativeUnrMarks.table_here NativeUnrRun.kernel_marks division_scope
    (EMember (EId "single" []) "terms") = true) by (vm_compute; reflexivity).
  rewrite Mark.
  assert (Order : choice mod 2 = 0 \/ choice mod 2 = 1)
    by (pose proof (Nat.mod_upper_bound choice 2 ltac:(discriminate)); lia).
  lazymatch goal with |- context [in_any_order _ ?us _ _] =>
    let head := eval hnf in us in
    lazymatch head with ?x :: ?tail =>
      let rest := eval hnf in tail in
      lazymatch rest with ?y :: _ => change us with [x;y] end
    end
  end.
  unfold in_any_order.
  cbn [map List.length NativeCxxOperands.indexed NativeCxxOperands.ordered].
  destruct Order as [-> | ->];cbn [NativeCxxOperands.taken_out];
    apply (seen_resting ask_event write_event).
Qed.

Lemma single_leaf : forall R M c D f idx k,
  NativeUnrTableReceivers.linked R M c D (single_call f (at_cell idx) k) ->
  fetch M (terms f) = Some (map_value T_terms []) ->
  exists slot tag, addresses R (terms f) = Some slot /\ table_in D slot tag Leaf.
Proof.
  intros * Link Empty.
  inversion Link;subst.
  match goal with At : map_at _ (rows ?t) _ _ _ |- _ =>
    pose proof (map_fetch _ _ _ _ _ At) as Get;
    cbn [memory] in Get; rewrite Empty in Get; unfold map_value in Get;
    injection Get as _ _ _ Zero; destruct t
  end.
  - do 2 eexists. split;eassumption.
  - cbn [rows] in Zero. destruct (rows t1);discriminate.
Qed.

Local Abbreviation body := (walk segment event segment_step).
Lemma single_return : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall prefix data site e rest z dest tau own h K k L f idx,
  let c := S (S f) in let M := (f,Cell 0 (enc_expression [] 0)) :: L in
  let cmd := single_call f (at_cell idx) k in let first := at_host i tau own h cmd K in
  let x := (data,(A.outside false site first,0)) in
  let reply := single_result i L f 0 in
  List.length prefix < n -> runs (initial i init) prefix x ->
  runs x (e::rest) z -> calling (snd z) = Some dest ->
  src own h = State M c -> fetch M (at_cell idx) = Some (V_index 0) ->
  fetch M (terms f) = Some (map_value T_terms []) ->
  exists events y suffix out saved,
    let target := (tau, ends (fun _ => k) K (fst reply) (snd reply)) in
    let back := response_point (actual i) tau own saved (fun _ => k) K (snd reply) 0 in
    e::rest = events ++ suffix /\ runs x events y /\ runs y suffix z /\
    snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
    client_at i back target /\
    exists from, locate (fst data) first = Some from /\ body (AtSite from first) events (AtClient out back).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Path End Source Index Empty.
  assert (Call : calling (snd x) = Some first) by reflexivity.
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior prefix data (snd x) tau own h K 137
    [RLoc (terms f);RLoc (at_cell idx);RVal (V_wide 1)] (fun _ => k) Lt Run Call)
    as (pi & Past & View & _ & Link).
  rewrite Source in Link,View.
  assert (Client : client_at i first (tau,Running cmd K (State M c))).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (single_leaf (fst data) M c _ f idx k Link Empty) as (slot & tag & Addr & Stored).
  destruct (member_until _ _ _ _ _ _ Path Call End)
    as (s & fs & y & post & out & back & num & Found & Cut & Head & Tail & Text & Back & Saved & Done & Time).
  specialize (Time (NativeUnrTablePosted.put_mode i tau own h (fun _ => k) K M c 137
     (terms f) [RLoc (at_cell idx);RVal (V_wide 1)] T_terms [] View Empty)).
  subst num.
  pose proof (located_at (fst data) (actual i) tau own h 137
    [RLoc (terms f);RLoc (at_cell idx);RVal (V_wide 1)] (fun _ => k) K
    (terms f) slot s eq_refl Addr Found) as Located.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  pose proof Text as Raw. rewrite Located in Text.
  destruct (space (fst data)) as [D m] eqn:Heap.
  set (stored := HStore (State [] c) (State M c) (State D m) (calls (fst data)) (claims (fst data))).
  assert (Natural : natural_table T_terms stored slot tag Leaf []).
  { split;[reflexivity|]. split;[reflexivity|]. split;[exact Stored|].
    split;[|exact Small]. split;[reflexivity|]. split;constructor. }
  assert (Map : map_at T_terms (rows Leaf) 0 (State M c) (terms f)).
  { exists (enc_expression [] 0). split;[apply NativeCxxHeapLogic.lookup_cons_eq|].
    split;[now left|reflexivity]. }
  assert (Own : own_object (terms f)).
  { split;[reflexivity|]. constructor;[eexists;reflexivity|constructor]. }
  assert (Wide : NativeKernelObjects.fits_wide 1) by (unfold NativeKernelObjects.fits_wide;lia).
  assert (Size : fits_index 0) by (unfold fits_index;cbn;lia).
  destruct (insert_segment i (turn (actual i)) (local_store s) T_terms tau own h (fun _ => k) K
     M c D m (calls (fst data)) (claims (fst data)) slot tag Leaf [] 0 (terms f) (at_cell idx) 0 137
     [RVal (V_wide 1)] (V_wide 1) (V_wide 1) Natural Map Own Index Size
     (EmplaceValue T_terms M _ (simple_wide _ Wide)) (wide_coerces _ Wide) Client)
    as (full & answer & es & physical & ns & saved & N & d & r & tree & keys & version &
       Walk & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & At & _ & _ & _ & _ & _ & body & _ & Trace).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Walk eq_refl) as [_ Same].
  injection Same as -> ->.
  assert (Result : (State N d,r) = reply).
  { pose proof (coefficient_passage (actual i) (State M c) f (at_cell idx) 0 (RVal (V_wide 1)) 1
      (NativeCxxHeapLogic.lookup_cons_eq _ _ _) Index Size (or_introl eq_refl) Wide) as Insert.
    unfold coefficient_result in Insert. cbn [next memory] in Insert.
    unfold reply,single_result. fold c.
    change [Row (i_key T_terms) (i_value T_terms)] with [Row (RInt (KU 32)) (RInt (KI 128))].
    destruct (serve (actual i) c 0 [Row (RInt (KU 32)) (RInt (KI 128))]) as [err|].
    2: unfold M in Insert;rewrite NativeUnrTableTree.update_cons_eq in Insert.
    all: destruct (stopped_table _ _ _ _ _ _ _ _ _ _ _ _ Insert Trace) as (Eq & -> & _);
      rewrite Eq;reflexivity. }
  rewrite <- Result.
  eexists fs,y,post,_,(NativeUnrTableCallbacks.at_clock saved d).
  split;[exact Cut|]. split;[exact Head|]. split;[exact Tail|].
  split;[rewrite Back;destruct r;reflexivity|]. split;[exact Saved|]. split;[exact At|].
  exists s. split;[exact Found|]. destruct r;exact Raw.
Qed.

From CppL Require Import NativeUnrTableCopiedRows NativeUnrTableRegionUpdate NativeUnrTableLogic.
From CppL Require NativeUnrTableBuilder NativeUnrBufferEvidence.
From CppL Require Import NativeUnrTableRegistrationConstrain NativeUnrTableBuildLimitText NativeUnrTableBuildNegated
  NativeUnrTableScaleProduct NativeUnrTableScaleText NativeUnrTableSubtractResult NativeUnrTableRangeSteps NativeUnrTableArguments
  NativeUnrTableRegistrationFlow NativeUnrTableRegistrationInput NativeUnrTableClientPath.
From CppL Require NativeCxxInteger NativeKernelLinear NativeUnrSource NativeUnrRun NativeUnrMarks.
Import BodySteps.

Local Opaque NativeUnrMarks.iterator_here NativeUnrMarks.table_here NativeUnrMarks.declared_class
  NativeUnrMarks.table_entry NativeUnrMarks.given_here.

Lemma machine_bound_reads : forall E M n a p ty w s rows x ret K,
  fetch M p = Some (enc_expression rows x) -> fetch M ty = Some (type_value (S w) s) ->
  Syntax.int_ty_ok (S w) s = true ->
  recording E [] (Running (limit_call a p ty ret) K (State M n))
    (Running (Invoke 461 [RLoc p] (below_entry a p ty)) (Caller ret::K) (State M n)).
Proof.
  intros * Get Ty OK. unfold limit_call. nested_call. expose_source.
  eapply (seen_pass_peek ask_event write_event);[exact Get|reflexivity|expose_source].
  eapply (seen_pass_peek ask_event write_event);[exact Ty|reflexivity|expose_source].
  eapply (seen_passage_join ask_event write_event _ [] _ _ [] _
    (machine_observed ask_event write_event E (State M n) ty w s _ _ Ty OK)).
  expose_source. apply (seen_resting ask_event write_event).
Qed.

Lemma negation_reads : forall E M n q rhs x ret K,
  fetch M q = Some (enc_expression rhs x) ->
  recording E [] (Running (Invoke 461 [RLoc q] ret) K (State M n))
    (Running (negate_call q) (Caller ret :: K) (State M (S n))).
Proof.
  intros * Get. nested_call. expose_source.
  eapply (seen_pass_peek ask_event write_event);[exact Get|reflexivity|].
  expose_source. apply (seen_pass_order ask_event write_event).
  intro digit. cbv beta. binary_arguments. expose_source. apply (seen_resting ask_event write_event).
Qed.

Lemma negative_scale_reads : forall E M n q rhs x K,
  let N := working (S n) (factor_memory n (-1) M) 0 [] 0 in
  fetch M q = Some (enc_expression rhs x) ->
  recording E [] (Running (negate_call q) K (State M n))
    (Running (scale_range n q (scale_ret n q)) (scale_stack n negated_return K) (State N (S (S n)))).
Proof.
  intros * Get. unfold negate_call. nested_call. expose_source.
  eapply (seen_pass_peek ask_event write_event);[exact Get|reflexivity|].
  expose_source. apply (seen_pass_begin ask_event write_event).
  expose_source. apply (seen_pass_begin ask_event write_event).
  assert (NoClass : NativeUnrSource.constructed_class NativeUnrRun.kernel_marks (TyName "Expression" []) INone = None)
    by (vm_compute; reflexivity).
  assert (NoDtor : destructor kernel_tables (RClass C_Expression) = None) by (vm_compute; reflexivity).
  rewrite NoClass, NoDtor. expose_source. apply (seen_resting ask_event write_event).
Qed.

Definition bound_first f n :=
  let p := at_cell f in
  Invoke 133 [RLoc (terms f)] (fun first =>
    Invoke 134 [RLoc (terms f)] (fun last =>
      NativeUnrSource.turns_over 123 125 1 first last (scale_body (S n) n p) (scale_ret n p))).

Lemma bound_scan : forall E M n a f ty w sign fields K index key frame t factors kind cur tail cont ret q,
  let c := with_bound a index key frame t ty factors kind cur tail cont ret q f in
  let p := at_cell f in let next := S n in
  let N := working (S next) (factor_memory next (-1) M) 0 [] 0 in
  f < n ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M p = Some (enc_expression [(0,1%Z)] 0) ->
  fetch M ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  exists resume,
    let start := Running c K (State M n) in
    let cmd := bound_first f next in
    let F := scale_stack next negated_return (Caller (below_entry a p ty) :: Caller resume :: K) in
    recording E [] start (Running cmd F (State N (S (S next)))) /\
    fetch N (terms f) = Some (map_value T_terms [(V_index 0,V_wide 1)]).
Proof.
  intros * Fresh Builder Get Typed OK.
  assert (Rows : fetch N (terms f) = Some (map_value T_terms [(V_index 0,V_wide 1)])).
  { unfold N,working,factor_memory. do 2 rewrite NativeCxxLogic.fetch_there by (cbn;lia).
    eapply NativeCxxLogic.fetch_member;[exact Get|reflexivity]. }
  eexists. split;[|exact Rows].
  refine (seen_passage_join ask_event write_event E [] _ _ [] _
    _ (seen_passage_join ask_event write_event E [] _ _ [] _
      (machine_bound_reads E M n a p ty w sign _ _ _ K Get Typed OK) _)).
  { unfold c. expose_source.
    eapply (seen_pass_peek ask_event write_event);[exact Builder|reflexivity|apply (seen_resting ask_event write_event)]. }
  refine (seen_passage_join ask_event write_event E [] _ _ [] _
    (negation_reads E M n p _ _ _ _ Get) _).
  refine (seen_passage_join ask_event write_event E [] _ _ [] _
    (negative_scale_reads E M next p _ _ _ Get) _).
  destruct range_marks as (Here & _ & First & Past & Star & Next).
  unfold scale_range,scale_terms,NativeUnrSource.range_from. rewrite Here,First,Past,Star,Next.
  cbn [sequel load]. eapply (seen_pass_load ask_event write_event);
    [exact Rows|reflexivity|reflexivity|apply (seen_resting ask_event write_event)].
Qed.

Lemma single_history : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall prefix data site tau own h K k idx f from events y out back gap z
    flag st u rho cmd J held mem last rows,
  let c := single_call f (at_cell idx) k in
  let first := at_host i tau own h c K in
  let x := (data,(A.outside false site first,0)) in
  let dest := at_host i rho held mem cmd J in
  List.length prefix < n -> runs (initial i init) prefix x ->
  fetch (memory (src own h)) (at_cell idx) = Some (V_index 0) ->
  locate (fst data) first = Some from ->
  body (AtSite from first) events (AtClient out back) ->
  runs x events y -> fst (fst y) = save (fst data) out ->
  snd y = (A.outside false out back,0) ->
  List.length (prefix ++ events) + List.length gap <= n ->
  runs y gap z -> walk NativeUnrBufferEndpoint.point event non_table_step back gap last ->
  effects gap = [] -> f < P.clock (snd y) ->
  z = (fst z,(A.Point (flag,AtClient st dest) dest [] u,0)) ->
  fetch (memory (src held mem)) (terms f) = Some (map_value T_terms rows) ->
  indexed_history i init n (fst (fst z)) (src held mem) (terms f) T_terms rows.
Proof.
  intros * Ready Ow Fit Earlier. intros * Lt Run Ix Found Text Head Store Back Bound Tail Walk Safe Old End Get.
  pose proof (routed_join _ _ _ _ _ Run Head) as Before.
  split;[exact Get|]. apply IndexedHere. right. right.
  exists prefix,data,(snd x),tau,own,h,K,137%positive,(at_cell idx),0,[RVal (V_wide 1)],(fun _ => k),
    from,events,out,back,out,(response_memory back),(prefix ++ events),y,gap,z.
  split;[exact Lt|]. split;[exact Run|]. split;[reflexivity|]. split;[reflexivity|].
  split;[exact Ix|]. split;[exact Found|]. split;[exact Text|]. split.
  - left. exact (conj (or_introl (conj eq_refl eq_refl)) Store).
  - split;[exact Bound|]. split;[exact Before|]. split;[exact Tail|]. split;[reflexivity|].
    right. split;[exact I|]. split.
    + exists out,back,last. split;[exact Back|]. split;[exact Walk|].
      exact (terms_quiet _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ flag st u rho cmd J held mem last f rows
        Bound Before Tail Back Walk Safe Old End Get).
    + split.
      * exists out,back. now rewrite Back.
      * exists flag,st,u,rho,held,mem,cmd,J. split;[reflexivity|]. now rewrite End.
Qed.

Definition bound_item f n g :=
  let q := stamped g (terms f) in
  let body := scale_body (S n) n (at_cell f) in let ret := scale_ret n (at_cell f) in
  body (NativeUnrSource.row_at q 0) (turn_cont q 0 1 0 body ret).

Lemma bound_dereference : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site e rest tau own h K M c f n g dest,
  let p := terms f in let q := stamped g p in
  let code := scale_body (S n) n (at_cell f) in let ret := scale_ret n (at_cell f) in
  let cmd := NativeUnrSource.turns_over 123 125 1 (RVal (VIter q 0)) (RVal (VIter q 1)) code ret in
  let first := at_host i tau own h cmd K in let x := (data,(A.outside false site first,0)) in
  es = prefix ++ e :: rest -> runs (initial i init) prefix x -> runs x (e::rest) z ->
  calling (snd z) = Some dest -> src own h = State M c ->
  map_at T_terms [(V_index 0,V_wide 1)] g (State M c) p ->
  exists pre y suffix out,
    let start := at_host i tau own h (bound_item f n g) K in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (bound_item f n g) K (State M c)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail End Source Map.
  set (resume := fun x => (match x with RLoc l => code l | _ => fault Control end)
    (turn_cont q 0 1 0 code ret)).
  assert (Lt : List.length prefix < List.length es) by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (read_rows _ _ _ Ready Ow Fit Earlier Prior prefix data (snd x) e rest z dest tau own h K
    123 [RVal (VIter q 0)] resume M c p T_terms [(V_index 0,V_wide 1)] Lt Beg eq_refl Tail End
    Source eq_refl eq_refl (map_fetch _ _ _ _ _ Map))
    as (At & s & slot & tag & fs & y & post & out & back & tree & Parts & Head & More & Found & Text &
      Returned & _ & _ & Addr & Stored & Count).
  pose proof (located_at (fst data) (actual i) tau own h 123 [RVal (VIter q 0)] resume K
    p slot s eq_refl Addr Found) as Located.
  pose proof (proj2 (numbered_run _ _ _ _ _ Beg)) as Low.
  rewrite Located in Text. destruct (space (fst data)) as [D m] eqn:Heap.
  destruct (nth_error (cells tree) 0) as [node|] eqn:Here.
  2: { apply nth_error_None in Here. cbn [List.length] in Count. lia. }
  destruct (range_read i (turn (actual i)) (local_store s) tau own h K M c T_terms _ g p D m
     (calls (fst data)) (claims (fst data)) slot tag tree 0 node 0 code ret Count Map Low Stored Here At)
    as (events & ns & Path & _ & _ & _ & _ & Seen).
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Text eq_refl _ _ Path eq_refl) as [_ Eq].
  injection Eq as Site Back. subst back.
  exists (prefix ++ fs),y,post,out. split;[now rewrite Cut,Parts,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Beg Head)|]. exact (conj More (conj Returned Seen)).
Qed.

Lemma bound_body : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry e rest tau own h K M c f n g rho held mem cmd J,
  let first := at_host i tau own h (bound_first f n) K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ e :: rest -> runs (initial i init) prefix entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some first -> calling (snd z) = Some dest -> src own h = State M c ->
  map_at T_terms [(V_index 0,V_wide 1)] g (State M c) (terms f) ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
  exists pre y suffix out saved,
    let start := at_host i tau own saved (bound_item f n g) K in
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    snd y = (A.outside false out start,0) /\ client_at i start (tau,Running (bound_item f n g) K (State M c)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End Source Map.
  set (p := terms f). set (q := stamped g p).
  set (code := scale_body (S n) n (at_cell f)). set (ret := scale_ret n (at_cell f)).
  set (k := fun it => Invoke 134 [RLoc p] (fun last => NativeUnrSource.turns_over 123 125 1 it last code ret)).
  set (read := NativeUnrSource.turns_over 123 125 1 (RVal (VIter q 0)) (RVal (VIter q 1)) code ret).
  destruct (range_in_run i init es z Ready Ow Fit Earlier Prior prefix entry e rest tau own h K p k
    M c T_terms _ g read rho held mem cmd J Cut Beg Tail Here End Source Map I
    ltac:(eexists;split;reflexivity))
    as [Done|(pre & [r state] & suffix & saved & site & Length & Start & Path & Back & At & Test)].
  { now left. }
  cbn [snd] in Back. subst state.
  destruct suffix as [|j post].
  - specialize (Test eq_refl).
    pose proof (map_row _ _ _ _ _ 0 (V_index 0) (V_wide 1) Map eq_refl) as Hit.
    change (fetch M (NativeUnrSource.row_at q 0) = Some (VPair (V_index 0) (V_wide 1))) in Hit.
    assert (Obs : observed_receiver (State M c) read = Some p).
    { change (match fetch M (NativeUnrSource.row_at q 0) with
      | Some _ => Some p | None => None end = Some p). now rewrite Hit. }
    unfold reads_again in Test. rewrite Obs in Test.
    change (same_place p p && true = false) in Test.
    rewrite NativeKernelCells.same_place_refl in Test. discriminate.
  - assert (View : src own saved = State M c).
    { destruct At as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
    destruct (bound_dereference i init es z Ready Ow Fit Earlier Prior pre r site j post tau own saved K
      M c f n g dest Length Start Path End View Map)
      as (before & y & later & out & Return).
    right. now exists before,y,later,out,saved.
Qed.

Definition bound_request i init es z f M :=
  exists prefix data e rest site tau own h F,
    let start := at_host i tau own h (bound_first f (S (S (S (S f))))) F in
    let x := (data,(A.outside false site start,0)) in
    es = prefix ++ e :: rest /\ runs (initial i init) prefix x /\ runs x (e::rest) z /\
    indexed_history i init (List.length es) (fst data) (src own h) (terms f) T_terms [(V_index 0,V_wide 1)] /\
    exists pre y suffix out saved,
      let n := S (S (S (S f))) in let item := bound_item f n 1 in
      let L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M in
      let N := working (S n) (factor_memory n (-1) L) 0 [] 0 in
      let point := at_host i tau own saved item F in
      es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
      snd y = (A.outside false out point,0) /\ client_at i point (tau,Running item F (State N (S (S n)))).

Lemma bound_in_run : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix data site tau own h K idx f from events y suffix out saved
    a key frame t ty factors kind cur tail cont ret q M w sign fields r b st u rho cmd J held mem,
  let k := with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f in
  let c := single_call f (at_cell idx) k in
  let first := at_host i tau own h c K in
  let x := (data,(A.outside false site first,0)) in
  let back := at_host i tau own saved k K in
  let dest := at_host i rho held mem cmd J in
  let n := S (S (S f)) in
  let L := (f,Cell 1 (enc_expression [(0,1%Z)] 0)) :: M in
  es = (prefix ++ events) ++ suffix -> List.length prefix < List.length es ->
  runs (initial i init) prefix x ->
  fetch (memory (src own h)) (at_cell idx) = Some (V_index 0) ->
  locate (fst data) first = Some from ->
  body (AtSite from first) events (AtClient out back) ->
  runs x events y -> fst (fst y) = save (fst data) out ->
  snd y = (A.outside false out back,0) -> runs y suffix z ->
  client_at i back (tau,Running k K (State L n)) ->
  NativeCxxLogic.below f M -> a < f ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M ty = Some (type_value (S w) sign) ->
  Syntax.int_ty_ok (S w) sign = true ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> calling (snd z) = Some dest ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/ bound_request i init es z f M.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Lt Run Ix Found Text Head Store Back Tail Client
    Below Low Builder Typed Width End Call.
  assert (Build : fetch L (at_cell a) = Some (VObj C_Builder fields)).
  { unfold L. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Low). exact Builder. }
  assert (Ty : fetch L ty = Some (type_value (S w) sign)).
  { unfold L. rewrite NativeCxxLogic.fetch_there by exact
      (Nat.lt_neq _ _ (NativeCxxLogic.fetch_root _ _ _ _ Typed Below)). exact Typed. }
  destruct (bound_scan (actual i) L n a f ty w sign fields K (at_cell idx) key frame t factors
    kind cur tail cont ret q ltac:(unfold n;lia) Build (NativeCxxLogic.fetch_here _ _ _ [] _) Ty Width)
    as (resume & Read & Get).
  set (F := scale_stack (S n) negated_return (Caller (below_entry a (at_cell f) ty)::Caller resume::K)).
  set (N := working (S (S n)) (factor_memory (S n) (-1) L) 0 [] 0).
  destruct (read_only_walk i tau own saved k K L n (bound_first f (S n)) F N (S (S (S n))) Client Read)
    as (gap & final & Walk & Safe & StateAt).
  assert (Old : f < P.clock (snd y)).
  { rewrite Back. change (f < next (client saved) + 0).
    destruct Client as ([_ Base] & _). cbn [snd] in Base. inversion Base.
    unfold n. lia. }
  destruct y as [before state]. cbn [snd] in Back. subst state.
  destruct (client_prefix _ _ _ Walk before out suffix z dest Tail Call)
    as (now & rest & Parts & More & Remaining).
  set (prior := at_host i tau own final (bound_first f (S n)) F).
  set (pt := (now,(A.outside false out prior,0))).
  assert (Length : es = ((prefix ++ events) ++ gap) ++ rest) by now rewrite Len,Parts,app_assoc.
  assert (History : indexed_history i init (List.length es) (fst now) (src own final) (terms f)
      T_terms [(V_index 0,V_wide 1)]).
  { refine (single_history _ _ _ Ready Ow Fit Earlier prefix data site tau own h K k idx f from events
      _ out back gap pt false out (turn (actual i)) tau (bound_first f (S n)) F own final prior _
      Lt Run Ix Found Text Head Store eq_refl _ More Walk Safe Old eq_refl _).
    - rewrite Length,!length_app. lia.
    - rewrite StateAt. exact Get. }
  destruct rest as [|e rest].
  - assert (Same : Some dest = Some prior).
    { rewrite <- Call. inversion Remaining;subst;reflexivity. }
    unfold dest,prior in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
    assert (Heap : fst r = fst now).
    { assert (Here : pt = z) by (inversion Remaining;reflexivity).
      rewrite End in Here. inversion Here. reflexivity. }
    rewrite Heap. left. do 6 right. exists (terms f). split;[reflexivity|]. right.
    exists (terms f),T_terms,[(V_index 0,V_wide 1)].
    split;[apply NativeKernelCells.same_place_refl|]. now left.
  - pose proof (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Run Head) More) as Start.
    assert (Map : map_at T_terms [(V_index 0,V_wide 1)] 1 (State N (S (S (S n)))) (terms f)).
    { exists (enc_expression [(0,1%Z)] 0). split.
      - unfold N,working,factor_memory,L. cbn [memory].
        do 2 rewrite NativeCxxHeapLogic.lookup_cons_ne by (change (root (terms f)) with f;unfold n;lia).
        apply NativeCxxHeapLogic.lookup_cons_eq.
      - split;[now left|reflexivity]. }
    destruct (bound_body i init es z Ready Ow Fit Earlier Prior ((prefix ++ events) ++ gap) pt e rest
      tau own final F N (S (S (S n))) f (S n) 1 rho held mem cmd J Length Start Remaining eq_refl Call
      StateAt Map) as [Done|Later].
    + left. now rewrite End in Done.
    + right. exists ((prefix ++ events) ++ gap),now,e,rest,out,tau,own,final,F.
      split;[exact Length|]. split;[exact Start|]. split;[exact Remaining|]. exact (conj History Later).
Qed.

Definition past_single i init es z a idx tau own K k L f (w : nat) :=
  exists prefix data site e rest h,
    let cmd := single_call f (at_cell idx) k in
    let first := at_host i tau own h cmd (Automatic f :: K) in
    let M := (f,Cell 0 (enc_expression [] 0)) :: L in
    let entry := (data,(A.outside false site first,0)) in
    es = prefix ++ e :: rest /\ runs (initial i init) prefix entry /\
    runs entry (e::rest) z /\
    src own h = State M (S (S f)) /\ a < idx /\ idx < f /\
    fetch M (at_cell idx) = Some (V_index 0) /\ fetch M (terms f) = Some (map_value T_terms []) /\
    exists events y suffix out saved,
      let r := single_result i L f 0 in
      let F := Automatic f :: K in
      let target := (tau, ends (fun _ => k) F (fst r) (snd r)) in
      let back := response_point (actual i) tau own saved (fun _ => k) F (snd r) 0 in
      e::rest = events ++ suffix /\ runs entry events y /\ runs y suffix z /\
      snd y = (A.outside false out back,0) /\ fst (fst y) = save (fst data) out /\
      client_at i back target /\
      match snd r with
      | Normal _ => w = 0 \/ bound_request i init es z f L
      | Thrown _ => True
      end.

Lemma single_in_run : forall i init es z a idx,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix x post site tau own h K M f key frame t ty factors kind cur tail cont ret q
    r b st u rho cmd J held mem w sign fields,
  let c := after_variables a (at_cell idx) key frame t ty factors kind cur tail cont ret q in
  let first := at_host i tau own h c K in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x ->
  snd x = (A.outside false site first,0) -> runs x post z ->
  client_at i first (tau,Running c K (State M f)) ->
  a < idx -> idx < f -> fetch M (at_cell idx) = Some (V_index 0) ->
  NativeCxxLogic.below f M -> fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M ty = Some (type_value w sign) -> Syntax.int_ty_ok w sign = true ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> calling (snd z) = Some dest ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
  pending_expression i init es z \/ past_single i init es z a idx tau own K
    (with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f) M f w.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Split Start Place Tail At Older Fresh Index Below Builder Typed Width End Call.
  destruct (single_ready (actual i) a (at_cell idx) key frame t ty factors kind cur tail cont ret q K M f)
    as (resume & BeginAt & Read).
  set (k := with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f).
  set (member := single_call f (at_cell idx) k).
  set (F := Automatic f :: K).
  set (L := (f,Cell 0 (enc_expression [] 0)) :: M).
  destruct (read_only_walk i tau own h c K M f member F L (S (S f)) At Read)
    as (events & final & Move & Safe & StateAt).
  assert (Addr : f = next (client h)).
  { destruct At as ([_ Base] & _). cbn [snd] in Base. inversion Base. reflexivity. }
  assert (Get : fetch L (terms f) = Some (map_value T_terms [])).
  { unfold L,terms. eapply NativeCxxLogic.fetch_member;[exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity]. }
  assert (Ix : fetch L (at_cell idx) = Some (V_index 0)).
  { unfold L. rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Fresh). exact Index. }
  destruct x as [data state]. cbn [snd] in Place. subst state.
  destruct (client_prefix _ _ _ Move data site post z dest Tail Call)
    as (x & suffix & Cut & Prefix & Rest).
  set (request := at_host i tau own final member F).
  assert (Length : es = (prefix ++ events) ++ suffix) by now rewrite Split,Cut,app_assoc.
  destruct suffix as [|e suffix].
  2: { pose proof (routed_join _ _ _ _ _ Start Prefix) as Reach.
       assert (Lt : List.length (prefix ++ events) < List.length es)
         by (rewrite Length,!length_app;cbn [List.length];lia).
       destruct (single_return i init (List.length es) Ready Ow Fit Earlier Prior
         (prefix ++ events) x site e suffix z dest tau own final F k M f idx
         Lt Reach Rest Call StateAt Ix Get)
         as (fs & y & afterPut & out & saved & Back & Head & Tail' & ReturnAt & Save & EndAt & from & Found & Text).
       assert (Next : row_origin i init (List.length es) (fst r) cmd (src held mem) \/
         match snd (single_result i M f 0) with
         | Normal _ => w = 0 \/ bound_request i init es z f M
         | Thrown _ => True
         end).
       { unfold single_result in ReturnAt, EndAt, Text |- *.
         destruct (serve (actual i) (S (S f)) 0 [Row (i_key T_terms) (i_value T_terms)]) as [err|];[now right|].
         destruct w as [|w];[right;now left|].
         destruct (bound_in_run i init es z Ready Ow Fit Earlier Prior
           (prefix ++ events) x site tau own final F idx f from fs y afterPut out saved
           a key frame t ty factors kind cur tail cont ret q M w sign fields r b st u rho cmd J held mem
           ltac:(now rewrite Length,Back,app_assoc) Lt Reach ltac:(rewrite StateAt;exact Ix) Found Text
           Head Save ReturnAt Tail' EndAt Below ltac:(lia) Builder Typed Width End Call)
           as [Done|Later];[now left|right;now right]. }
       destruct Next as [Done|Later];[now left|].
       right. right. exists (prefix ++ events),x,site,e,suffix,final.
       split;[exact Length|]. split;[exact Reach|]. split;[exact Rest|]. split;[exact StateAt|].
       split;[exact Older|]. split;[exact Fresh|]. split;[exact Ix|]. split;[exact Get|].
       exists fs,y,afterPut,out,saved. split;[exact Back|]. split;[exact Head|]. split;[exact Tail'|].
       split;[exact ReturnAt|]. split;[exact Save|]. exact (conj EndAt Later). }
  rewrite app_nil_r in Cut,Length. subst post.
  assert (Same : Some dest = Some request).
  { rewrite <- Call. inversion Rest;subst. reflexivity. }
  unfold dest,request in Same. injection Same as Rho Op Stack Held Mem. subst rho cmd J held mem.
  assert (Done : runs (data,(A.outside false site first,0)) events z) by exact Tail.
  change (c = Begin (enc_expression [] 0) resume) in BeginAt.
  unfold first in Start,Done. rewrite BeginAt in Start,Done,Move.
  assert (Short : List.length prefix <= List.length es) by (rewrite Length,length_app;lia).
  destruct (detached (fst data)) as [|left0 pos key0 val height right0] eqn:Clean.
  2: { right. left. eexists prefix,_,events,tau,own,h,K,resume,(at_host i tau own final member F).
       split;[exact Length|]. split;[exact Start|]. split;[exact Done|].
       split;[now exists site|]. split;[exact Move|]. split;[exact Call|]. split;[exact Safe|]. split.
       - destruct (reads_from_launch _ _ _ Ready Ow Fit Earlier Prior _ _ _ Start Short
           (ex_intro _ site eq_refl)) as [Write|[[_ Empty] _]];[exact Write|].
         change (detached (fst data) = Leaf) in Empty. congruence.
       - change (detached (fst data) <> Leaf). congruence. }
  left.
  assert (History : indexed_history i init (List.length es) (fst r) (src own final) (terms f) T_terms []).
  { unfold terms. rewrite Addr. replace (fst r) with (fst (fst z)) by now rewrite End.
    refine (kept_expression_at _ _ _ Ready Ow Fit Earlier prefix data site tau own h resume K events z
      b st u tau member F own final _ _ Start Done Move Safe eq_refl _ Clean _).
    - now rewrite Length,length_app.
    - now rewrite End.
    - rewrite <- Addr,StateAt. exact Get. }
  right. left. exists (terms f),T_terms,[]. split;[exact History|]. left. left.
  split;[reflexivity|]. split;[reflexivity|]. exists (at_cell idx),0.
  split;[rewrite StateAt;exact Ix|]. split;[unfold fits_index;cbn;lia|]. right.
  split.
  - split;[reflexivity|]. constructor;[eexists;reflexivity|constructor].
  - exists 137%positive,[RVal (V_wide 1)],(fun _ => k),(V_wide 1),(V_wide 1).
    split;[reflexivity|]. split.
    + apply EmplaceValue. exact (simple_wide 1 ltac:(unfold NativeKernelObjects.fits_wide;lia)).
    + exact (wide_coerces 1 ltac:(unfold NativeKernelObjects.fits_wide;lia)).
Qed.

From CppL Require Import NativeUnrTablePathMove NativeUnrTableDepth NativeUnrTableRegistrationPhysical.

Lemma registered_type : forall M N T a addr c b cl v ty w sign key fields,
  let L := (b,cl) :: N in
  NativeCxxLogic.below c M -> S c < b ->
  fetch M ty = Some (type_value w sign) -> root ty <> a -> root ty <> addr ->
  assign true (new_local M (S c) []) (variables_at a) v = Some N ->
  NativeUnrTableRegistrationFlow.recorded a addr Leaf (enc_typed w sign key) 0 L T ->
  NativeCxxLogic.below (S b) L ->
  fetch L (at_cell a) = Some (VObj C_Builder fields) ->
  fetch L (at_cell addr) = Some (enc_typed w sign key) ->
  NativeCxxLogic.below (S b) T /\ (exists fs, fetch T (at_cell a) = Some (VObj C_Builder fs)) /\
  fetch T ty = Some (type_value w sign).
Proof.
  intros * Below Older Typed Apart Other Put Update Bound Builder Get.
  destruct (recording_frame _ _ _ _ _ _ _ _ _ Update Bound Builder Get) as (Low & Kept & _).
  split;[exact Low|]. split;[exact Kept|].
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Typed Below) as Fresh.
  assert (Read : fetch L ty = Some (type_value w sign)).
  { unfold L. rewrite NativeCxxLogic.fetch_there by lia.
    rewrite (proj2 (registered_variables _ _ _ _ Put) ty Apart).
    unfold new_local. now rewrite NativeCxxLogic.fetch_there by lia. }
  destruct Update as [->|(P & j & Move & SetAt)];[exact Read|].
  unfold fetch. rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ (root ty) SetAt Apart).
  rewrite (NativeUnrBufferEvidence.assign_spares _ _ _ _ _ (root ty) Move Other). exact Read.
Qed.

Lemma kept_index : forall M N a addr idx w sign key fields c,
  NativeUnrTableRegistrationFlow.recorded a addr Leaf (enc_typed w sign key) 0 M N ->
  NativeCxxLogic.below c M ->
  fetch M (at_cell a) = Some (VObj C_Builder fields) ->
  fetch M (at_cell addr) = Some (enc_typed w sign key) ->
  fetch M (at_cell idx) = Some (V_index 0) ->
  a < addr -> addr < idx -> fetch N (at_cell idx) = Some (V_index 0).
Proof.
  intros * Update Below Builder Key Index Older Newer.
  destruct (recording_frame _ _ _ _ _ _ _ _ _ Update Below Builder Key) as (_ & _ & Keep & _).
  rewrite Keep by lia. exact Index.
Qed.
