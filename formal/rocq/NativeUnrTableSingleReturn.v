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
    client_at i back target.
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
  rewrite Located in Text.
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
  split;[rewrite Back;destruct r;reflexivity|]. exact (conj Saved At).
Qed.

Definition past_single i init es z a idx tau own K k L f :=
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
      client_at i back target.

Lemma single_in_run : forall i init es z a idx,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix x post site tau own h K M f key frame t ty factors kind cur tail cont ret q
    r b st u rho cmd J held mem,
  let c := after_variables a (at_cell idx) key frame t ty factors kind cur tail cont ret q in
  let first := at_host i tau own h c K in let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x ->
  snd x = (A.outside false site first,0) -> runs x post z ->
  client_at i first (tau,Running c K (State M f)) ->
  a < idx -> idx < f -> fetch M (at_cell idx) = Some (V_index 0) ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> calling (snd z) = Some dest ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
  pending_expression i init es z \/ past_single i init es z a idx tau own K
    (with_bound a (at_cell idx) key frame t ty factors kind cur tail cont ret q f) M f.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Split Start Place Tail At Older Fresh Index End Call.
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
  2: { right. right. exists (prefix ++ events),x,site,e,suffix,final.
       split;[exact Length|]. split;[exact (routed_join _ _ _ _ _ Start Prefix)|].
       split;[exact Rest|]. split;[exact StateAt|].
       split;[exact Older|]. split;[exact Fresh|]. split;[exact Ix|]. split;[exact Get|].
       exact (single_return i init (List.length es) Ready Ow Fit Earlier Prior
         (prefix ++ events) x site e suffix z dest tau own final F k M f idx
         ltac:(rewrite Length,!length_app;cbn [List.length];lia)
         (routed_join _ _ _ _ _ Start Prefix) Rest Call StateAt Ix Get). }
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
