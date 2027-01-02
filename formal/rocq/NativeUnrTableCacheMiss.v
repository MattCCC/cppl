From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrLibrary NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored NativeUnrTableMachine
  NativeUnrTableProjection NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableLoan
  NativeUnrTableSites NativeUnrTableSearch NativeUnrTableAgreement NativeUnrTableLogic NativeUnrTableTree
  NativeUnrTableSubtractCalls NativeUnrTableSubtractBridge NativeUnrTableSubtractDispatch NativeUnrTableRangeSteps
  NativeUnrTableCoefficients NativeKernelCertificate NativeArithmeticCertificate Certificate
  NativeUnrTableStorage NativeUnrTableRouting.
From CppL Require NativeUnrTableCallbacks NativeUnrBufferSource NativeUnrTableSubtractLoop NativeCxxLogic.
From CppL Require Import NativeUnrTableReceivers NativeUnrTableOwnership NativeUnrTableOrigin
  NativeUnrTableInput NativeUnrTableBufferFrame NativeUnrTableChangedStep NativeUnrTableRegionUpdate NativeUnrTableAddressPath
  NativeUnrTableAlive NativeUnrTableClientPath NativeUnrTableSubtractReference NativeUnrTableLastCache NativeUnrTableBuilderFrame NativeUnrTableSumRequest
  NativeUnrTableRowAccess NativeUnrTableCombination NativeUnrTableRequests NativeUnrTableCopiedRows NativeUnrTableAllocation NativeUnrTableRecorded NativeUnrTableSecured NativeUnrTableRevisit.
From CppL Require Import NativeUnrTablePathFind NativeUnrTableQueries NativeUnrTableCompared NativeUnrTablePickedPolicy
  NativeUnrTablePathStep NativeUnrTableBuildPrefixKey NativeUnrTableRegistrationConstrain NativeUnrTableBirth NativeUnrTableSumCalls
  NativeUnrTableCache NativeUnrTableBuildPrefix NativeUnrTableValueLookup NativeUnrTableDispatch NativeUnrTableIndexGuard NativeUnrTableArguments NativeUnrTableSubtractText NativeUnrTableBuildEmpty NativeUnrTableIterators.
From CppL Require NativeKernelLinear NativeKernelLinearValues.
From CppL Require NativeUnrTableCacheTag NativeUnrTableLoanGuard NativeUnrBufferEndpoint
  NativeUnrTableInsert NativeUnrTableBuilder NativeUnrTableArguments NativeUnrTableStable NativeUnrOpaque NativeUnrBufferAgreement.
From CppL Require Import NativeUnrTableBuildBoundary
  NativeUnrTableSubtractResult NativeUnrTableBuildPoly NativeUnrTableBuildCacheRead NativeUnrTableBuildReturn
  NativeUnrTableBuildCached NativeUnrTableBuildRead NativeUnrTableBuildPrefixFlow.
From CppL Require Export NativeUnrTableExpressionFrame.
From CppL Require NativeUnrTableFreshTerms.
Import BodySteps ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation host_walk := (walk B.point event non_table_step).
Local Abbreviation cache_field a := (NativeCxxValue.member (at_cell a) F_values_).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation body := (walk segment event segment_step).

Lemma read_only_walk : forall i tau own h c K M n cmd F L d,
  client_at i (at_host i tau own h c K) (tau,Running c K (State M n)) ->
  recording (actual i) [] (Running c K (State M n)) (Running cmd F (State L d)) ->
  exists events final, host_walk (at_host i tau own h c K) events (at_host i tau own final cmd F) /\
    effects events = [] /\ src own final = State L d.
Proof.
  intros * ((_ & Seen) & (_ & _ & _ & Tags) & _) Text.
  destruct (Text (turn (actual i))) as (events & Run & NoneAt).
  replace (NativeCxxOrderBridge.turning (actual i) (turn (actual i))) with (actual i) in Run
    by (generalize (actual i); intros []; reflexivity).
  destruct (replayed _ _ _ _ Run I tau own h Seen Tags)
    as (final & Walk & _ & Visible & _).
  exists events,final. split;[exact Walk|]. split;[exact NoneAt|]. inversion Visible. reflexivity.
Qed.

(* A completed table call returns to the client without a pending
   source load or local return. A reader also preserves the detached tree. *)
Definition read_transfer (r t : NativeUnrTableRouting.store) :=
  outgoing (fst t) = outgoing (fst r) /\ snd t = (None,None).

Lemma read_rows_at : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre u v e es z dest tau own h K id args k M c p T rows,
  let cmd := Invoke id args k in let y := at_host i tau own h cmd K in
  List.length pre < n -> runs (initial i init) pre (u,v) -> calling v = Some y ->
  runs (u,v) (e::es) z -> at_client z dest ->
  src own h = State M c -> mutates cmd = false -> target M id args = Some p ->
  fetch M p = Some (map_value T rows) ->
  client_at i y (tau,Running cmd K (State M c)) /\
  exists s slot tag fs x post returned back tree,
    e::es = fs ++ post /\ runs (u,v) fs x /\ runs x post z /\
    locate (fst u) y = Some s /\ body (AtSite s y) fs (AtClient returned back) /\
    snd x = (A.outside false returned back,0) /\
    fst (fst x) = save (fst u) returned /\ client_ending back /\ addresses (fst u) p = Some slot /\ table_in (memory (space (fst u))) slot tag tree /\
    List.length rows = List.length (cells tree) /\ read_transfer u (fst x) /\
    memory (node_store returned) = memory (space (fst u)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Call Path End Source Read Target ReadAt.
  destruct (prior_link (storage_at_launch NativeUnrTableCacheTag.launched_cache)
    _ _ _ Ready Ow Fit Earlier Prior pre u v tau own h K id args k Lt Run Call)
    as (pi & Past & View & Owned & Link).
  rewrite Source in Link. split.
  { rewrite <- Source. destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (member_size _ _ _ _ _ _ _ Link Read Target) as (U & rs & g & slot & tag & tree & Addr & Map & Stored & Count).
  pose proof (map_fetch _ _ _ _ _ Map) as Get. cbn [memory] in Get.
  rewrite ReadAt in Get. unfold map_value in Get. injection Get as _ _ _ <-.
  destruct (member_until_client _ _ _ _ _ _ Path Call End)
    as (s & fs & x & post & out & last & num & Found & Cut & Head & Tail & Text & Back & Saved & Idle & Done & Time).
  destruct (read_flags i tau own h K id args k Read) as [Off No].
  specialize (Time No). subst num. change (NativeUnrTableRangeSteps.subscript y = false) in Off. rewrite Off in Back.
  assert (Free : delivered false (AtClient out last) = false)
    by (unfold delivered;destruct (snd (snd last));reflexivity).
  rewrite Free in Back. exists s,slot,tag,fs,x,post,out,last,tree.
  refine (conj Cut (conj Head (conj Tail (conj Found (conj Text
    (conj Back (conj Saved (conj Done (conj Addr (conj Stored (conj Count _))))))))))).
  split;[unfold read_transfer;rewrite Saved;exact (conj eq_refl Idle)|].
  rewrite Source in View. pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (space (fst u)) as [D m] eqn:Heap.
  exact (NativeUnrTableOrigin.read_return i (fst u) tau own h K M c D m cmd s fs out last View Heap Small Link Read Found Text).
Qed.

Lemma read_rows : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre u v e es z dest tau own h K id args k M c p T rows,
  let cmd := Invoke id args k in let y := at_host i tau own h cmd K in
  List.length pre < n -> runs (initial i init) pre (u,v) -> calling v = Some y ->
  runs (u,v) (e::es) z -> calling (snd z) = Some dest ->
  src own h = State M c -> mutates cmd = false -> target M id args = Some p ->
  fetch M p = Some (map_value T rows) ->
  client_at i y (tau,Running cmd K (State M c)) /\
  exists s slot tag fs x post returned back tree,
    e::es = fs ++ post /\ runs (u,v) fs x /\ runs x post z /\
    locate (fst u) y = Some s /\ body (AtSite s y) fs (AtClient returned back) /\
    snd x = (A.outside false returned back,0) /\
    fst (fst x) = save (fst u) returned /\ client_ending back /\ addresses (fst u) p = Some slot /\ table_in (memory (space (fst u))) slot tag tree /\
    List.length rows = List.length (cells tree) /\ read_transfer u (fst x) /\
    memory (node_store returned) = memory (space (fst u)).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Call Path End.
  exact (read_rows_at i init n Ready Ow Fit Earlier Prior pre u v e es z dest tau own h K id args k
    M c p T rows Lt Run Call Path (calling_client _ _ End)).
Qed.

Lemma empty_read : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre u v e es z dest tau own h K id args k M c p T,
  let cmd := Invoke id args k in let y := at_host i tau own h cmd K in
  List.length pre < n -> runs (initial i init) pre (u,v) -> calling v = Some y ->
  runs (u,v) (e::es) z -> calling (snd z) = Some dest ->
  src own h = State M c -> mutates cmd = false -> target M id args = Some p ->
  fetch M p = Some (map_value T []) ->
  client_at i y (tau,Running cmd K (State M c)) /\
  exists s slot tag fs x post returned back,
    e::es = fs ++ post /\ runs (u,v) fs x /\ runs x post z /\
    locate (fst u) y = Some s /\ body (AtSite s y) fs (AtClient returned back) /\
    snd x = (A.outside false returned back,0) /\
    fst (fst x) = save (fst u) returned /\ client_ending back /\ addresses (fst u) p = Some slot /\ table_in (memory (space (fst u))) slot tag Leaf.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Lt Run Call Path End Source Read Target Empty.
  destruct (read_rows _ _ _ Ready Ow Fit Earlier Prior pre u v e es z dest tau own h K id args k M c p T []
    Lt Run Call Path End Source Read Target Empty)
    as (At & s & slot & tag & fs & x & post & out & last & tree & Cut & Head & Tail & Found & Text &
      Back & Saved & Done & Addr & Stored & Count & _).
  destruct tree;[|cbn [cells] in Count;rewrite length_app in Count;cbn [List.length] in Count;lia].
  split;[exact At|]. exists s,slot,tag,fs,x,post,out,last.
  exact (conj Cut (conj Head (conj Tail (conj Found (conj Text
    (conj Back (conj Saved (conj Done (conj Addr Stored))))))))).
Qed.

Lemma find_empty_back : forall i R tau own h K p T key k w sign t L g slot tag s fs returned back,
  let cmd := Invoke 135 [RLoc p;RLoc (at_cell key)] k in let y := at_host i tau own h cmd K in
  i_order T = Some C_TypedTermOrder -> i_key T = RClass C_TypedTerm ->
  client_at i y (tau,Running cmd K (State L (S key))) ->
  addresses R p = Some slot -> table_in (memory (space R)) slot tag Leaf ->
  locate R y = Some s -> body (AtSite s y) fs (AtClient returned back) ->
  map_at T [] g (State L (S key)) p ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> fetch L (at_cell key) = Some (enc_typed w sign t) ->
  exists picks out d,
    let c := k (RVal (VIter (stamped g p) 0)) in
    S key <= d /\ back = at_host i picks own out c K /\
    client_at i back (picks,Running c K (State L d)).
Proof.
  intros * Order TypeKey At Addr Stored Found Text Map Valid Key.
  pose proof (located_at R (actual i) tau own h 135 [RLoc p;RLoc (at_cell key)] k K
     p slot s eq_refl Addr Found) as Site. rewrite Site in Text.
  destruct (space R) as [D m] eqn:Space. cbn [memory] in Stored.
  destruct (borrowed_find i T plain_shown [] [] L (S key) D m (calls R) (claims R)
    slot tag Leaf w sign t p key g TReturn [] tau own h k K (turn (actual i)) Order TypeKey Stored
    (proj2 (shown_plain D Leaf []) eq_refl) (ex_intro _ [] (conj eq_refl I)) Valid Key Map At)
    as (ms & full & physical & res & policy & qs & last & es & raw & picks & tick & _ & _ &
        Blocks & _ & Search & Same & _ & Time & _ & _ & _ & _ & Seen & Run & _).
  pose proof (lookup_segment i T [] D m (calls R) (claims R) slot tag Leaf p key g L (S key)
    tau own h k K full physical res raw picks tick Order TypeKey eq_refl Map Stored At Blocks
    Same Run (local_store s)) as Step.
  destruct (one_receipt _ _ _ Text eq_refl _ _ Step eq_refl) as [_ Eq].
  injection Eq as E1 E2. subst back.
  destruct res as [[ix [|]]|ex]; cbn [search_result] in Search.
  - destruct Search as [b0 Path]. inversion Path.
  - eexists picks,_,(next (client full)).
    split;[exact Time|]. split;[reflexivity|exact Seen].
  - inversion Search.
Qed.

Lemma query_back : forall i R tau own h K p T id k L c g slot tag s fs returned back rows tree,
  let cmd := Invoke id [RLoc p] k in let y := at_host i tau own h cmd K in
  id = 132%positive \/ id = 133%positive \/ id = 134%positive ->
  client_at i y (tau,Running cmd K (State L c)) ->
  addresses R p = Some slot -> table_in (memory (space R)) slot tag tree ->
  locate R y = Some s -> body (AtSite s y) fs (AtClient returned back) ->
  List.length rows = List.length (cells tree) -> map_at T rows g (State L c) p ->
  exists out, let next := k (query_result id tree g p) in
    back = at_host i tau own out next K /\ client_at i back (tau,Running next K (State L c)).
Proof.
  intros * Cases At Addr Stored Found Text Count Map.
  assert (To : target (memory (src own h)) id [RLoc p] = Some p) by
    (destruct Cases as [-> | [-> | ->]];reflexivity).
  pose proof (located_at R (actual i) tau own h id [RLoc p] k K
     p slot s To Addr Found) as Site. rewrite Site in Text.
  destruct (space R) as [D m] eqn:Space. cbn [memory] in Stored.
  destruct (query_segment i (turn (actual i)) tau T rows g p L c id tree slot tag
    (local_store s) D m (calls R) (claims R) k K own h Cases Count Map Stored At)
    as (raw & es & Step & _ & _ & _ & _ & Seen).
  destruct (one_receipt _ _ _ Text eq_refl _ _ Step eq_refl) as [_ Eq].
  injection Eq as E1 E2. subst back. eexists. split;[reflexivity|exact Seen].
Qed.

Lemma query_empty_back : forall i R tau own h K p T id k L c g slot tag s fs returned back,
  let cmd := Invoke id [RLoc p] k in let y := at_host i tau own h cmd K in
  id = 132%positive \/ id = 133%positive \/ id = 134%positive ->
  client_at i y (tau,Running cmd K (State L c)) ->
  addresses R p = Some slot -> table_in (memory (space R)) slot tag Leaf ->
  locate R y = Some s -> body (AtSite s y) fs (AtClient returned back) ->
  map_at T [] g (State L c) p -> exists out, let next := k (query_result id Leaf g p) in
    back = at_host i tau own out next K /\ client_at i back (tau,Running next K (State L c)).
Proof.
  intros * Cases At Addr Stored Found Text Map.
  exact (query_back i R tau own h K p T id k L c g slot tag s fs returned back [] Leaf
    Cases At Addr Stored Found Text eq_refl Map).
Qed.

Lemma end_empty_back : forall i R tau own h K a k L c g slot tag s fs returned back,
  let p := cache_field a in let cmd := cache_end a k in let y := at_host i tau own h cmd K in
  client_at i y (tau,Running cmd K (State L c)) ->
  addresses R p = Some slot -> table_in (memory (space R)) slot tag Leaf ->
  locate R y = Some s -> body (AtSite s y) fs (AtClient returned back) ->
  map_at T_values [] g (State L c) p ->
  exists out,
    let next := k (RVal (cached_value a g 0)) in
    back = at_host i tau own out next K /\
    client_at i back (tau,Running next K (State L c)).
Proof.
  intros * At Addr Stored Found Text Map.
  exact (query_empty_back i R tau own h K p T_values 134 k L c g slot tag s fs returned back
    (or_intror (or_intror eq_refl)) At Addr Stored Found Text Map).
Qed.

(* The same cache header survives every client-only continuation of
   end(). This does not constrain the client's allocations or writes to
   the expression being constructed. *)
Lemma client_no_put : forall a p events q, host_walk p events q ->
  forall x site, snd x = (A.outside false site p,0) -> no_cache_return a x events.
Proof.
  intros * Walk. induction Walk as [p|p j mid events q One More IH];intros x site At pre y e w post Eq Run Next.
  - destruct pre;discriminate.
  - destruct pre as [|i pre].
    + assert (Same : y = x) by now inversion Run. destruct x as [r cur]. cbn [snd] in At. subst cur. rewrite Same. exact I.
    + injection Eq as <- Rest.
      inversion Run as [|? l [t v] ? ? Step Tail];subst.
      destruct x as [r cur]. cbn [snd] in At. subst cur.
      refine (IH (t,v) site (unarmed_step _ _ _ _ _ _ _ One Step) pre y e w post eq_refl Tail Next).
Qed.

Definition cache_before_write i init bound a (prefix : list event) entry p :=
  forall events y tau own h cmd K,
    let last := at_host i tau own h cmd K in
    List.length prefix + List.length events <= bound ->
    runs entry events y -> host_walk p events last ->
    fetch (memory (src own h)) (cache_field a) = Some (map_value T_values []) ->
    cache_access i init bound (fst (fst y)) (src own h) a /\
    exists flag site, snd y = (A.outside flag site last,0).

Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).

(* Preserve a restriction on calls through client code and complete member
   executions. The member receipt excludes any intervening invocation. *)
Definition calls_in (allow : positive -> list rv -> (rv -> command) -> Prop) i init (a : nat -> point -> Prop) n :=
  forall pre x tau own h K id args k,
    runs (initial i init) pre x -> List.length pre < n -> a (List.length pre) x ->
    calling (snd x) = Some (at_host i tau own h (Invoke id args k) K) ->
    allow id args k.

Definition since_birth (a : nat) (_ : nat) (x : point) := a < NativeUnrTableRouting.clock x.
Definition calls_before allow i init a := calls_in allow i init (since_birth a).

Lemma advance_selected : forall (allow : positive -> list rv -> (rv -> command) -> Prop) i init a prefix x n,
  runs (initial i init) prefix x -> calls_in allow i init a (List.length prefix) ->
  (forall es y tau own h K id args k,
    runs x es y -> List.length es < n ->
    calling (snd y) = Some (at_host i tau own h (Invoke id args k) K) ->
    allow id args k) ->
  calls_in allow i init a (List.length prefix + n).
Proof.
  intros * Run First Next pre y tau own h K id args k Start Short Time Call.
  destruct (lt_dec (List.length pre) (List.length prefix)) as [Before|After].
  - exact (First _ _ _ _ _ _ _ _ _ Start Before Time Call).
  - destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Run Start)
      as [Same|[(j & mid & more & One & Rest & Eq)|(j & mid & more & One & Rest & Eq)]].
    + subst y. exact (Next [] x _ _ _ _ _ _ _ (Stay _ _ _ _) ltac:(cbn [List.length];lia) Call).
    + exact (Next (j::more) _ _ _ _ _ _ _ _ ltac:(econstructor;eassumption)
        ltac:(rewrite Eq,length_app in Short;lia) Call).
    + rewrite Eq,length_app in After. cbn [List.length] in After. lia.
Qed.

Lemma client_selected : forall (allow : positive -> list rv -> (rv -> command) -> Prop) i init a prefix x p events q,
  runs (initial i init) prefix x -> on_client x p -> host_walk p events q ->
  calls_in allow i init a (List.length prefix) ->
  calls_in allow i init a (List.length prefix + List.length events).
Proof.
  intros * Run Here Walk Seen. apply (advance_selected allow _ _ _ _ _ _ Run Seen).
  intros * Start Short Call.
  destruct (to_next_call _ _ _ Walk _ _ _ _ Start Here Call) as (y1 & rest & Parts & _).
  rewrite Parts,length_app in Short. lia.
Qed.

Lemma member_selected : forall (allow : positive -> list rv -> (rv -> command) -> Prop) i init a prefix x p site fs out back tau own h K id args k,
  runs (initial i init) prefix x -> calling (snd x) = Some p ->
  p = at_host i tau own h (Invoke id args k) K -> allow id args k ->
  locate (fst (fst x)) p = Some site -> body (AtSite site p) fs (AtClient out back) ->
  calls_in allow i init a (List.length prefix) ->
  calls_in allow i init a (List.length prefix + List.length fs).
Proof.
  intros * Run Here -> Reader Found Text Seen. apply (advance_selected allow _ _ _ _ _ _ Run Seen).
  intros [|j rest] y rho held mem J n vs done Start Short Call.
  - assert (Same : y = x) by now inversion Start. rewrite Same,Here in Call.
    injection Call. intros. subst. exact Reader.
  - destruct (member_until _ _ _ _ _ _ Start Here Call)
      as (s & events & last & post & st & final & num & At & Parts & _ & _ & Body & _).
    rewrite Found in At. injection At as <-.
    destruct (one_receipt _ _ _ Text eq_refl _ _ Body eq_refl) as [Eq _].
    rewrite Parts,length_app,Eq in Short. lia.
Qed.

Lemma advance_calls : forall (allow : positive -> list rv -> (rv -> command) -> Prop) i init a prefix x n,
  runs (initial i init) prefix x -> calls_before allow i init a (List.length prefix) ->
  (forall es y tau own h K id args k,
    runs x es y -> List.length es < n ->
    calling (snd y) = Some (at_host i tau own h (Invoke id args k) K) ->
    allow id args k) ->
  calls_before allow i init a (List.length prefix + n).
Proof. intros allow i init a. exact (advance_selected allow i init (since_birth a)). Qed.

Lemma client_calls : forall (allow : positive -> list rv -> (rv -> command) -> Prop) i init a prefix x p events q,
  runs (initial i init) prefix x -> on_client x p -> host_walk p events q ->
  calls_before allow i init a (List.length prefix) ->
  calls_before allow i init a (List.length prefix + List.length events).
Proof. intros allow i init a. exact (client_selected allow i init (since_birth a)). Qed.

Lemma member_calls : forall (allow : positive -> list rv -> (rv -> command) -> Prop) i init a prefix x p site fs out back tau own h K id args k,
  runs (initial i init) prefix x -> calling (snd x) = Some p ->
  p = at_host i tau own h (Invoke id args k) K -> allow id args k ->
  locate (fst (fst x)) p = Some site -> body (AtSite site p) fs (AtClient out back) ->
  calls_before allow i init a (List.length prefix) ->
  calls_before allow i init a (List.length prefix + List.length fs).
Proof. intros allow i init a. exact (member_selected allow i init (since_birth a)). Qed.

Definition reads_from := calls_before (fun id args k => mutates (Invoke id args k) = false).

Lemma advance_reads : forall i init a prefix x n,
  runs (initial i init) prefix x -> reads_from i init a (List.length prefix) ->
  (forall es y tau own h K id args k,
    runs x es y -> List.length es < n ->
    calling (snd y) = Some (at_host i tau own h (Invoke id args k) K) ->
    mutates (Invoke id args k) = false) ->
  reads_from i init a (List.length prefix + n).
Proof. exact (advance_calls (fun id args k => mutates (Invoke id args k) = false)). Qed.

Lemma client_reads : forall i init a prefix x p events q,
  runs (initial i init) prefix x -> on_client x p -> host_walk p events q ->
  reads_from i init a (List.length prefix) ->
  reads_from i init a (List.length prefix + List.length events).
Proof. exact (client_calls (fun id args k => mutates (Invoke id args k) = false)). Qed.

Lemma member_reads : forall i init a prefix x p site fs out back tau own h K id args k,
  runs (initial i init) prefix x -> calling (snd x) = Some p ->
  p = at_host i tau own h (Invoke id args k) K -> mutates (Invoke id args k) = false ->
  locate (fst (fst x)) p = Some site -> body (AtSite site p) fs (AtClient out back) ->
  reads_from i init a (List.length prefix) ->
  reads_from i init a (List.length prefix + List.length fs).
Proof. exact (member_calls (fun id args k => mutates (Invoke id args k) = false)). Qed.

Definition reads_field (p : place) id args k : Prop :=
  forall more, args = RLoc p :: more -> mutates (Invoke id args k) = false.

Lemma reads_each_field : forall i init a n, reads_from i init a n ->
  forall p, calls_before (reads_field p) i init a n.
Proof.
  intros * Reads p. intros pre x tau own h K id args k Start Len Old Call more Eq.
  exact (Reads _ _ _ _ _ _ _ _ _ Start Len Old Call).
Qed.

(* During constraint generation only the expression's terms may be
   updated. Compose the same call restriction across client code, table
   reads, and writes whose receiver is an expression table. *)
Definition through_calls i init (prefix later : list event)
    (exception : positive -> list rv -> Prop) :=
  forall (allow : positive -> list rv -> (rv -> command) -> Prop),
    (forall id args k, mutates (Invoke id args k) = false -> allow id args k) ->
    (forall id args k, exception id args -> allow id args k) ->
    forall a, calls_in allow i init a (List.length prefix) ->
      calls_in allow i init a (List.length later).

Definition only_reads i init pre post := through_calls i init pre post (fun _ _ => False).
Definition terms_receiver (_ : positive) args :=
  exists d rest, args = RLoc (NativeCxxValue.member (at_cell d) F_terms) :: rest.
Definition terms_only i init pre post := through_calls i init pre post terms_receiver.

Lemma through_join : forall i init pre mid post allow,
  through_calls i init pre mid allow -> through_calls i init mid post allow ->
  through_calls i init pre post allow.
Proof.
  intros * First Next A Read Extra a Before.
  exact (Next A Read Extra a (First A Read Extra a Before)).
Qed.

Lemma through_client : forall i init prefix x p events q allow,
  runs (initial i init) prefix x -> on_client x p -> host_walk p events q ->
  through_calls i init prefix (prefix ++ events) allow.
Proof.
  intros * Start Here Walk P _ _ a Before. rewrite length_app.
  exact (client_selected P _ _ _ _ _ _ _ _ Start Here Walk Before).
Qed.

Lemma through_member : forall i init prefix x p site fs out back tau own h K id args k allow,
  runs (initial i init) prefix x -> calling (snd x) = Some p ->
  p = at_host i tau own h (Invoke id args k) K ->
  (mutates (Invoke id args k) = false \/ allow id args) ->
  locate (fst (fst x)) p = Some site -> body (AtSite site p) fs (AtClient out back) ->
  through_calls i init prefix (prefix ++ fs) allow.
Proof.
  intros * Start Here Eq How Found Text P Read Extra a Before. rewrite length_app.
  refine (member_selected P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Start Here Eq _ Found Text Before).
  destruct How as [R|E];[exact (Read _ _ _ R)|exact (Extra _ _ _ E)].
Qed.

Lemma reads_preserved : forall i init pre post,
  only_reads i init pre post -> forall a,
  reads_from i init a (List.length pre) -> reads_from i init a (List.length post).
Proof.
  intros * Flow a.
  exact (Flow (fun id args k => mutates (Invoke id args k) = false)
    (fun _ _ _ R => R) (fun _ _ _ bad => False_rect _ bad) (since_birth a)).
Qed.

Lemma reads_terms_only : forall i init pre post,
  only_reads i init pre post -> terms_only i init pre post.
Proof. intros * Flow P Read _;exact (Flow P Read (fun _ _ _ bad => False_rect _ bad)). Qed.

Lemma other_fields_selected : forall i init pre post,
  terms_only i init pre post -> forall selected a f, f <> F_terms ->
  let p := NativeCxxValue.member (at_cell a) f in
  calls_in (reads_field p) i init selected (List.length pre) ->
  calls_in (reads_field p) i init selected (List.length post).
Proof.
  intros * Flow selected a f Away p. refine (Flow (reads_field p) _ _ selected).
  - intros id args k R more _. exact R.
  - intros id args k (d & rest & ->) more Eq. unfold p,NativeCxxValue.member in Eq.
    injection Eq. intros. congruence.
Qed.

Lemma other_fields : forall i init pre post,
  terms_only i init pre post -> forall a f, f <> F_terms ->
  let p := NativeCxxValue.member (at_cell a) f in
  calls_before (reads_field p) i init a (List.length pre) ->
  calls_before (reads_field p) i init a (List.length post).
Proof. intros * Flow a f Away. exact (other_fields_selected _ _ _ _ Flow (since_birth a) a f Away). Qed.

From CppL Require NativeUnrTableFieldFrame NativeUnrTableWriteFrame.

Lemma writing_arguments : forall M id args k p,
  NativeUnrTableWriteFrame.writes_at M (Invoke id args k) p ->
  exists val tail, args = RLoc p :: val :: tail.
Proof.
  intros * [[_ [(j & q & vs & done & _ & Eq & _)|
    [(key & done & Eq)|(c & addr & idx & done & _ & Eq)]]]|(c & addr & idx & done & _ & Eq)];
    injection Eq as _ -> _;do 2 eexists;reflexivity.
Qed.

(* A table body retains its caller until the client is resumed.  Thus an
   interval starting on the client has no pending writer from its past. *)
Lemma text_write_step : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall a f lo, calls_in (reads_field (NativeCxxValue.member (at_cell a) f))
    i init (fun j _ => lo <= j) n ->
  forall pre r v e t w, lo <= List.length pre -> List.length pre < n ->
  runs (initial i init) pre (r,v) -> stepP (r,v) = Some (e,(t,w)) ->
  ~ NativeUnrTableFieldFrame.text_write i a f v ->
  ~ NativeUnrTableFieldFrame.text_write i a f w.
Proof.
  intros * Ready Ow Fit Earlier a f lo Reads pre r v e t w Lower Lt Run Step Idle
    (b & E & wait & ctx & st & tau & own & h & K & id & args & k & Active & Caller & Mut & Target).
  destruct (picked _ _ _ _ _ Step) as (start & Pick & Next).
  rewrite (text_caller _ _ _ _ _ _ _ _ Next Active) in Caller.
  unfold select in Pick. destruct (calling v) as [p|] eqn:Call.
  - destruct (locate _ _) as [site|];[|discriminate]. injection Pick as <-.
    change (p = at_host i tau own h (Invoke id args k) K) in Caller. subst p.
    destruct (writing_arguments _ _ _ _ _ Target) as (val & rest & Args).
    specialize (Reads pre (r,v) _ _ _ _ _ _ _ Run Lt Lower Call (val::rest) Args).
    congruence.
  - injection Pick as <-.
    pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Orig.
    unfold in_text in Orig. destruct v as [[[b0 [site p|E0 wait0 ctx0 st0|site p]] c rs u] m].
    + contradiction.
    + apply Idle. exists b0,E0,wait0,ctx0,st0,tau,own,h,K,id,args,k.
      exact (conj eq_refl (conj Caller (conj Mut Target))).
    + destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i init)
        (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _)
        (P.first _ _ _ Ow Fit)) as (pi & d & _ & View & _).
      pose proof (no_pending_call _ _ _ _ _ _ _ _ _ View Call) as Off.
      pose proof (loan_transition _ _ _ Next) as Move. rewrite Active in Move.
      destruct (A.outside_move _ _ _ _ _ _ Off Move) as (s & q & Eq & _). discriminate.
Qed.

Lemma text_write_free : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall a f lo, calls_in (reads_field (NativeCxxValue.member (at_cell a) f))
    i init (fun j _ => lo <= j) n ->
  forall x es y, runs x es y ->
  forall pre, runs (initial i init) pre x -> lo <= List.length pre ->
  List.length pre + List.length es <= n ->
  ~ NativeUnrTableFieldFrame.text_write i a f (snd x) ->
  ~ NativeUnrTableFieldFrame.text_write i a f (snd y).
Proof.
  intros * Ready Ow Fit Earlier a f lo Reads x es y Run.
  induction Run as [x|[r v] e [t w] fs z One Tail IH];intros pre Prefix Lower Bound Idle;[exact Idle|].
  cbn [List.length] in Bound.
  refine (IH _ (one_more _ _ _ _ _ Prefix One) _ _ _).
  - rewrite length_app. lia.
  - rewrite length_app. cbn [List.length]. lia.
  - exact (text_write_step _ _ _ Ready Ow Fit Earlier a f lo Reads pre r v e t w
      Lower ltac:(lia) Prefix One Idle).
Qed.

Definition field_since i init a f lo n :=
  calls_in (reads_field (NativeCxxValue.member (at_cell a) f)) i init (fun j _ => lo <= j) n.

Lemma field_passes : forall i init es z s a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  forall f pre x post p, f <> F_terms ->
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z -> on_client x p ->
  a < NativeUnrTableRouting.clock x ->
  field_since i init a f (List.length pre) (List.length es) ->
  forall q, addresses (fst (fst x)) (NativeCxxValue.member (at_cell a) f) = Some q ->
  passes_table (NativeCxxValue.member (at_cell a) f) q x post.
Proof.
  intros * Ready Ow Fit Earlier Prior Life f pre x post p Apart Cut Run Tail [site Start] Old Reads q Addr.
  assert (Len : List.length pre + List.length post <= List.length es) by (rewrite Cut,length_app;lia).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  pose proof (proj1 (proj2 (builder_field _ _ _ _ _ _ Ready Ow Fit Earlier Life))) as Live.
  destruct (NativeUnrTableFieldFrame.field_interval_at NativeUnrTableCacheTag.launched_cache
    _ _ _ Ready Ow Fit Earlier Prior _ _ _ Tail _ _ _ a f q Run Len Past View
    ltac:(rewrite (P.on_time _ _ _ View);exact Old) Apart (fun last End => proj2 (Live last End)) Addr)
    as [[Safe _]|[(trail & y & later & Split & Before & Write) _]];[exact Safe|].
  exfalso. refine (text_write_free _ _ _ Ready Ow Fit Earlier a f _ Reads _ _ _ Before
    _ Run (Nat.le_refl _) _ _ Write).
  - rewrite Split,length_app in Len. lia.
  - intros (b & E & wait & ctx & st & tau & own & h & K & id & args & k & At & _).
    rewrite At in Start. discriminate.
Qed.

Lemma member_tail : forall i init pre x p site fs out back y,
  runs (initial i init) pre x -> calling (snd x) = Some p ->
  locate (fst (fst x)) p = Some site -> body (AtSite site p) fs (AtClient out back) ->
  runs x fs y ->
  forall a f lo, List.length pre < lo ->
  field_since i init a f lo (List.length (pre ++ fs)).
Proof.
  intros * Run Call Found Text Head a f lo Later.
  destruct fs as [|e fs].
  { rewrite app_nil_r. intros pref z tau own h K id args k Beg Short Low. lia. }
  inversion Head as [|x0 ev next rest final Step Tail];subst.
  change (pre ++ e :: fs) with (pre ++ [e] ++ fs). rewrite app_assoc,length_app.
  refine (advance_selected _ _ _ _ _ _ _ (one_more _ _ _ _ _ Run Step) _ _).
  - intros pref z tau own h K id args k Beg Short Low. rewrite length_app in Short.
    cbn [List.length] in Short. lia.
  - intros events last tau own h K id args k Start Short At.
    assert (All : runs x (e :: events) last) by (econstructor;eassumption).
    destruct (member_until _ _ _ _ _ _ All Call At)
      as (s & path & mid & post & st & response & num & Here & Parts & _ & _ & Body & _).
    rewrite Found in Here. injection Here as <-.
    destruct (one_receipt _ _ _ Text eq_refl _ _ Body eq_refl) as [Eq _].
    rewrite <- Eq in Parts. apply (f_equal (@List.length _)) in Parts.
    rewrite length_app in Parts. cbn [List.length] in Parts. lia.
Qed.

Lemma field_since_join : forall i init a f lo mid n,
  field_since i init a f lo mid -> field_since i init a f mid n ->
  field_since i init a f lo n.
Proof.
  intros * Earlier Later prefix x tau own h K id args k Run Lt Lower Call.
  destruct (lt_dec (List.length prefix) mid) as [Short|Late].
  - exact (Earlier _ _ _ _ _ _ _ _ _ Run Short Lower Call).
  - exact (Later _ _ _ _ _ _ _ _ _ Run Lt (proj1 (Nat.nlt_ge _ _) Late) Call).
Qed.

Lemma active_member_clock : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre u v sigma own h cmd K M c,
  let first := at_host i sigma own h cmd K in
  runs (initial i init) pre (u,v) -> List.length pre < n -> calling v = Some first ->
  client_at i first (sigma,Running cmd K (State M c)) ->
  NativeUnrTableRouting.clock (u,v) = c.
Proof.
  intros * Ready Ow Fit Earlier. intros * Run Lt Call At.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi1 & d1 & _ & Actual & _).
  destruct (called _ _ Call) as (b1 & old & r1 & rs & replies & -> & Table).
  unfold NativeUnrTableRouting.clock. rewrite <- (P.on_time _ _ _ Actual).
  change (B.observes i r1 d1 /\ r1 = first /\ rs = []) in Actual.
  destruct Actual as [Base [-> _]].
  rewrite (running_source i sigma own h cmd K d1 Base).
  now rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ At).
Qed.

Definition recorded_field i init es z a f T rows (pre : list event) :=
  forall s, builder_lifetime i init es z s a ->
  field_since i init a f (List.length pre) (List.length es) ->
  let p := NativeCxxValue.member (at_cell a) f in
  fetch (memory s) p = Some (map_value T rows) ->
  typed_history i init (List.length es) (fst (fst z)) s p T rows.

Lemma field_recorded : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre u v sigma own h K id args k site fs returned back x post a f T rows,
  let start := at_host i sigma own h (Invoke id args k) K in
  let p := NativeCxxValue.member (at_cell a) f in
  f <> F_terms -> a < NativeUnrTableRouting.clock (u,v) ->
  List.length pre < List.length es -> es = (pre ++ fs) ++ post ->
  runs (initial i init) pre (u,v) -> calling v = Some start ->
  typed_target (Invoke id args k) = Some (p,T) ->
  locate (fst u) start = Some site -> body (AtSite site start) fs (AtClient returned back) ->
  runs (u,v) fs x -> fst (fst x) = save (fst u) returned ->
  runs x post z -> on_client x back ->
  fetch (response_memory back) p = Some (map_value T rows) ->
  recorded_field i init es z a f T rows (pre ++ fs).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Other Low Lt Cut Run Call Target Found Text Head Saved Tail Next At.
  intros state Life Keep field Get. split;[exact Get|]. right.
  exists pre,u,v,sigma,own,h,K,id,args,k,site,fs,returned,back,(pre ++ fs),x,post,z.
  assert (Size : List.length (pre ++ fs) + List.length post <= List.length es)
    by (now rewrite <- length_app,<- Cut).
  pose proof (routed_join _ _ _ _ _ Run Head) as Before.
  split;[exact Lt|]. split;[exact Run|]. split;[exact Call|]. split;[exact Target|].
  split;[exact Found|]. split;[exact Text|]. split;[exact Size|]. split;[exact Before|].
  split;[exact Saved|]. split;[exact Tail|]. split;[reflexivity|]. left. split;[|exact At].
  intros q Address. refine (field_passes _ _ _ _ _ _ Ready Ow Fit Earlier Prior Life f
    (pre ++ fs) x post _ Other Cut Before Tail Next _ Keep q _).
  - exact (Nat.lt_le_trans _ _ _ Low (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier
      _ _ _ Head _ Run ltac:(rewrite length_app in Size;lia))).
  - rewrite Saved. exact Address.
Qed.

Lemma reads_before_birth : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall prefix x a, runs (initial i init) prefix x -> List.length prefix <= n ->
  NativeUnrTableRouting.clock x <= a -> reads_from i init a (List.length prefix).
Proof.
  intros * Ready Ow Fit Earlier. intros * Run Len Old pre y tau own h K id args k Start Short Time Call.
  unfold since_birth in Time.
  destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Start Run)
    as [Same|[(j & mid & more & One & Rest & Eq)|(j & mid & more & One & Rest & Eq)]].
  - rewrite Same in Time. lia.
  - assert (Walk : runs y (j::more) x) by (econstructor;eassumption).
    pose proof (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Walk _ Start
      ltac:(now rewrite <- length_app,<- Eq)). lia.
  - rewrite Eq,length_app in Short. lia.
Qed.

(* Keep the caller's stack, local cells and typed key on the same prefix. *)
Local Abbreviation lookup_invariant :=
  (list event -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> (nat * bool * Syntax.term)%type -> Prop).
Definition miss_under (carry : lookup_invariant) i init (es : list event) z a own ret J M size ty r St accept :=
  exists prefix entry suffix picks held F L key term n f w sign t ds limits G d,
    let cmd := cache_missing (prepared_env a term ty n f key) (prepared_exit n) in
    let final := at_host i picks own held cmd F in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    (exists site, snd entry = (A.outside false site final,0)) /\
    client_at i final (picks,Running cmd F (State L (S (S d)))) /\
    NativeKernelLinear.builder_at L a ds limits G r St /\ a < S key /\ S key <= d /\
    fetch L (cache_field a) = Some (map_value T_values []) /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t) /\
    fetch L (at_cell f) = Some (norm_value t) /\ fetch L ty = Some (type_value w sign) /\
    (return_lookup (actual i) n F L ret J M accept /\ value_frame a n F L) /\ size <= List.length prefix /\
    cache_before_write i init (List.length es) a prefix entry final /\
    carry prefix F L (w,sign,t).

Definition miss_at_for i init es z a own ret J M size ty r St since accept :=
  miss_under (fun pre _ _ _ => reads_from i init a since -> reads_from i init a (List.length pre))
    i init es z a own ret J M size ty r St accept.

Definition miss_at i init es z a own ret J M size ty r St since :=
  miss_at_for i init es z a own (fun v => Leave (ret (CReturn v))) J M size ty r St since rejected_system.

Definition resumed_miss i init es z a :=
  exists own ret J M size ty r St since, miss_at i init es z a own ret J M size ty r St since.
Lemma after_end_with : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix u v e rest dest picks own live L d g resume F key term ty n f w sign t ds limits G r St ret J M size accept,
  let cmd := cache_end a resume in let call := at_host i picks own live cmd (Automatic d::F) in
  let c := resume (RVal (cached_value a g 0)) in
  let start := cache_clock L d a g 0 in
  let last := cache_missing (prepared_env a term ty n f key) (prepared_exit n) in
  es = prefix ++ e::rest -> runs (initial i init) prefix (u,v) ->
  runs (u,v) (e::rest) z -> calling v = Some call -> calling (snd z) = Some dest ->
  src own live = start -> map_at T_values [] g start (cache_field a) ->
  passage (actual i) [] (Running c (Automatic d::F) start) (Running last F (State L (S (S d)))) ->
  NativeKernelLinear.builder_at L a ds limits G r St -> a < S key -> S key <= d ->
  fetch L (cache_field a) = Some (map_value T_values []) ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> fetch L (at_cell key) = Some (enc_typed w sign t) ->
  fetch L (at_cell f) = Some (norm_value t) -> fetch L ty = Some (type_value w sign) ->
  (return_lookup (actual i) n F L ret J M accept /\ value_frame a n F L) -> size <= List.length prefix ->
  forall carry : lookup_invariant, (forall later, only_reads i init prefix later -> carry later F L (w,sign,t)) ->
  miss_under carry i init es z a own ret J M size ty r St accept.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End Source Map Exit Model Low Time Empty Valid Key Norm Ty Back Bound carry Keep.
  destruct (empty_read _ _ _ Ready Ow Fit Earlier Prior prefix u v e rest z dest picks own live
    (Automatic d::F) 134 [RLoc (cache_field a)] resume (cache_memory L d a g 0) (S (S d))
    (cache_field a) T_values ltac:(rewrite Cut,length_app;cbn [List.length];lia)
    Beg Here Tail End Source eq_refl eq_refl (map_fetch _ _ _ _ _ Map))
    as (At & site & slot & tag & fs & x & post & out & back & Split & Head & Rest & Found & Text &
      Returned & Saved & _ & Addr & Stored).
  destruct (end_empty_back i (fst u) picks own live (Automatic d::F) a resume
    (cache_memory L d a g 0) (S (S d)) g slot tag site fs out back At Addr Stored Found Text Map)
    as (saved & Same & Seen). subst back.
  set (origin := (picks,Running c (Automatic d::F) start)).
  destruct (client_progress i origin [] (turn (actual i)) picks own saved c (Automatic d::F)
    (cache_memory L d a g 0) (S (S d)) (fun _ => last) F (State L (S (S d))) (Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Seen Exit)
    as (qs & events & held & _ & _ & Walk & _ & Done).
  destruct (to_next_call _ _ _ Walk _ _ _ _ Rest (ex_intro _ out
    (f_equal (fun v => snd (A.active (fst v))) Returned)) End) as (y & suffix & Parts & Skip & Rem & _).
  pose proof (unarmed_gap _ _ _ Walk x out y Returned Skip) as There.
  exists (prefix ++ fs ++ events),y,suffix,picks,held,F,L,key,term,n,f,w,sign,t,ds,limits,G,d.
  split;[now rewrite Cut,Split,Parts,!app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Beg (routed_join _ _ _ _ _ Head Skip))|].
  assert (Len : size <= List.length (prefix ++ fs ++ events)) by (rewrite length_app;lia).
  split;[exact Rem|]. split;[now exists out|]. split;[exact Done|]. split;[exact Model|].
  split;[exact Low|]. split;[exact Time|]. split;[exact Empty|]. split;[exact Valid|].
  split;[exact Key|]. split;[exact Norm|]. split;[exact Ty|]. split;[exact Back|]. split;[exact Len|].
  split.
  2: { apply Keep. rewrite app_assoc.
       refine (through_join _ _ _ (prefix ++ fs) _ _ _ _).
       - exact (through_member i init prefix (u,v) call site fs out _ picks own live (Automatic d::F)
           134 [RLoc (cache_field a)] resume _ Beg Here eq_refl (or_introl eq_refl) Found Text).
       - exact (through_client _ _ _ x _ _ _ _ (routed_join _ _ _ _ _ Beg Head)
           (ex_intro _ out (f_equal (fun v => snd (A.active (fst v))) Returned)) Walk). }
  intros trail at_call rho owner mem action K final Budget After Pass Fresh.
  pose proof (walks_together _ _ _ Walk _ _ Pass) as Full.
  pose proof (unarmed_gap _ _ _ Full x out at_call Returned (routed_join _ _ _ _ _ Skip After)) as AtCall.
  split;[|now exists false,out]. do 4 left. split;[|exact Fresh].
  exists (prefix ++ fs),x,(events ++ trail),at_call.
  split;[rewrite !length_app in *;lia|]. split;[exact (routed_join _ _ _ _ _ Beg Head)|].
  split;[exact (routed_join _ _ _ _ _ Skip After)|]. split;[reflexivity|]. split.
  - left. exists a,false,out,(turn (actual i)),rho,action,K,owner,mem.
    split;[reflexivity|]. split.
    + unfold clock. rewrite Returned. unfold P.clock. rewrite Nat.add_0_r. change (a < next (src own saved)).
      destruct Seen as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. change (a < next (client saved)). lia.
    + split;[exact (client_no_put a _ _ _ Full x out Returned)|]. exact (conj AtCall eq_refl).
  - left. exists prefix,u,v,picks,own,live,(Automatic d::F),134%positive,[RLoc (cache_field a)],resume,
      site,fs,out,(at_host i picks own saved c (Automatic d::F)),(cache_field a).
    split;[rewrite Cut,length_app;cbn [List.length];lia|].
    split;[exact Beg|]. split;[exact Here|]. split;[reflexivity|].
    split;[apply NativeKernelCells.same_place_refl|]. split;[reflexivity|].
    split;[exact Found|]. split;[exact Text|]. split.
    + rewrite Saved. intros. now split.
    + rewrite Fresh,Source. symmetry. exact (map_fetch _ _ _ _ _ Map).
Qed.

Lemma after_end_for : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix u v e rest dest picks own live L d g resume F key term ty n f w sign t ds limits G r St ret J M size accept,
  let cmd := cache_end a resume in let call := at_host i picks own live cmd (Automatic d::F) in
  let c := resume (RVal (cached_value a g 0)) in
  let start := cache_clock L d a g 0 in
  let last := cache_missing (prepared_env a term ty n f key) (prepared_exit n) in
  es = prefix ++ e::rest -> runs (initial i init) prefix (u,v) ->
  runs (u,v) (e::rest) z -> calling v = Some call -> calling (snd z) = Some dest ->
  src own live = start -> map_at T_values [] g start (cache_field a) ->
  passage (actual i) [] (Running c (Automatic d::F) start) (Running last F (State L (S (S d)))) ->
  NativeKernelLinear.builder_at L a ds limits G r St -> a < S key -> S key <= d ->
  fetch L (cache_field a) = Some (map_value T_values []) ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> fetch L (at_cell key) = Some (enc_typed w sign t) ->
  fetch L (at_cell f) = Some (norm_value t) -> fetch L ty = Some (type_value w sign) ->
  (return_lookup (actual i) n F L ret J M accept /\ value_frame a n F L) -> size <= List.length prefix ->
  miss_at_for i init es z a own ret J M size ty r St (List.length prefix) accept.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End Source Map Exit Model Low Time Empty Valid Key Norm Ty Back Bound.
  refine (after_end_with i init es z a Ready Ow Fit Earlier Prior prefix u v e rest dest picks own live
    L d g resume F key term ty n f w sign t ds limits G r St ret J M size accept
    Cut Beg Tail Here End Source Map Exit Model Low Time Empty Valid Key Norm Ty Back Bound _ _).
  intros later Flow. exact (reads_preserved _ _ _ _ Flow a).
Qed.

Lemma after_end : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix u v e rest dest picks own live L d g resume F key term ty n f w sign t ds limits G r St ret J M size,
  let cmd := cache_end a resume in let call := at_host i picks own live cmd (Automatic d::F) in
  let c := resume (RVal (cached_value a g 0)) in
  let start := cache_clock L d a g 0 in
  let last := cache_missing (prepared_env a term ty n f key) (prepared_exit n) in
  es = prefix ++ e::rest -> runs (initial i init) prefix (u,v) ->
  runs (u,v) (e::rest) z -> calling v = Some call -> calling (snd z) = Some dest ->
  src own live = start -> map_at T_values [] g start (cache_field a) ->
  passage (actual i) [] (Running c (Automatic d::F) start) (Running last F (State L (S (S d)))) ->
  NativeKernelLinear.builder_at L a ds limits G r St -> a < S key -> S key <= d ->
  fetch L (cache_field a) = Some (map_value T_values []) ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> fetch L (at_cell key) = Some (enc_typed w sign t) ->
  fetch L (at_cell f) = Some (norm_value t) -> fetch L ty = Some (type_value w sign) ->
  (failed_lookup (actual i) n F L ret J M /\ value_frame a n F L) -> size <= List.length prefix ->
  miss_at i init es z a own ret J M size ty r St (List.length prefix).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End Source Map Exit Model Low Time Empty Valid Key Norm Ty Back Bound.
  exact (after_end_for i init es z a Ready Ow Fit Earlier Prior prefix u v e rest dest picks own live L d g resume
    F key term ty n f w sign t ds limits G r St (fun v => Leave (ret (CReturn v))) J M size rejected_system
    Cut Beg Tail Here End Source Map Exit Model Low Time Empty Valid Key Norm Ty Back Bound).
Qed.

Lemma current_end : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall prefix u v tau own h K a key k s fs returned picks saved c x events z live resume d L g val,
  let cmd := cache_find a key k in let prev := at_host i tau own h cmd K in
  let back := at_host i picks own saved c K in
  let top := Automatic d::K in let call := cache_end a resume in let last := at_host i picks own live call top in
  List.length prefix < n -> runs (initial i init) prefix (u,v) -> calling v = Some prev ->
  locate (fst u) prev = Some s -> body (AtSite s prev) fs (AtClient returned back) ->
  client_ending back -> snd x = (A.outside false returned back,0) ->
  fst (fst x) = save (fst u) returned -> runs (u,v) fs x -> runs x events z ->
  List.length (prefix ++ fs) + List.length events <= n ->
  client_at i back (picks,Running c K (State L d)) -> a < d ->
  host_walk back events last -> effects events = [] ->
  src own live = cache_clock L d a g 0 -> fetch L (at_cell a) = Some val ->
  row_origin i init n (fst (fst z)) call (src own live).
Proof.
  intros * Ready Ow Fit Earlier. intros * Lt Run Here Found Body Done At Saved Head Tail Len
    Seen Early Walk Passive Store Read.
  destruct (client_gap _ _ _ Walk _ _ _ _ At Tail) as (Quiet & flag & site & End).
  assert (Old : a < NativeUnrTableRouting.clock x).
  { change (a < NativeUnrTablePosted.clock (snd x)). rewrite At. change (a < next (src own saved) + 0).
    destruct Seen as ([_ Shown] & _). cbn [snd] in Shown.
    assert (Eq : src own saved = State L d) by (inversion Shown;reflexivity).
    now rewrite Eq,Nat.add_0_r. }
  assert (Current : fetch (memory (src own live)) (at_cell a) = Some val).
  { rewrite Store. unfold cache_clock,cache_memory. cbn [memory].
    rewrite NativeCxxLogic.fetch_there by exact (Nat.lt_neq _ _ Early). exact Read. }
  pose proof (live_terms _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ a _ _ _ picks own live call top _ 0
    (routed_join _ _ _ _ _ Run Head) Tail Len At Walk End Old Current) as Frame.
  pose proof (unchanged_gap _ _ _ Walk Passive _ _ _ _ At Tail Frame) as Clear.
  refine (same_reader i init prefix u v tau own h K 135 [RLoc (cache_field a); RLoc (at_cell key)] k
    s fs returned back x events z flag site _ picks own live call top n
    Lt Run Here Found Body Done _ Saved Head Tail Quiet Len End eq_refl _).
  - unfold delivered. exact At.
  - change (same_place (cache_field a) (cache_field a) &&
      negb (existsb (NativeUnrTableBuilder.affects (cache_field a)) events) = true).
    rewrite NativeKernelCells.same_place_refl. apply negb_true_iff.
    clear -Clear. induction events as [|ev events IH];[reflexivity|].
    cbn [existsb] in *. apply orb_false_iff in Clear as [One Many].
    rewrite (IH Many),orb_false_r. destruct ev;try reflexivity;try exact One.
    unfold NativeUnrTableBuilder.affects in *. cbn [root at_cell NativeCxxValue.member] in *.
    rewrite andb_false_iff in One. destruct One as [Off|Bad];[now rewrite Off|].
    destruct (NativeCxxValue.path p);discriminate Bad.
Qed.

Definition read_origin i init n R cmd s :=
  row_origin i init n R cmd s /\ mutates cmd = false.

Theorem empty_lookup_with : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry e rest tau own h K k key w sign t L rho held mem cmd J ret P M size r St accept term ty,
  let c := cache_find a key k in let y := at_host i tau own h c K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ e::rest -> runs (initial i init) prefix entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some y -> calling (snd z) = Some dest ->
  client_at i y (tau,Running c K (State L (S key))) ->
  fetch L (cache_field a) = Some (map_value T_values []) ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> fetch L (at_cell key) = Some (enc_typed w sign t) ->
  size <= List.length prefix -> prepared_lookup_for a key L k w sign t (actual i) K ret P M r St accept term ty ->
  forall carry : lookup_invariant, (forall later, only_reads i init prefix later -> carry later K L (w,sign,t)) ->
  read_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
    miss_under carry i init es z a own ret P M size ty r St accept.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End At Empty Valid Key Bound Prepared carry Keep.
  assert (Source : src own h = State L (S key)).
  { destruct At as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
  destruct entry as [u v].
  assert (Lt : List.length prefix < List.length es)
    by (rewrite Cut,length_app;cbn [List.length];lia).
  destruct (empty_read _ _ _ Ready Ow Fit Earlier Prior prefix u v e rest z dest tau own h
    K 135 [RLoc (cache_field a); RLoc (at_cell key)] k L (S key) (cache_field a) T_values
    Lt Beg Here Tail End Source eq_refl eq_refl Empty)
    as (_ & site & slot & tag & fs & x & post & out & back & Split & Head & Rest & Found & Text &
      Returned & Saved & Done & Addr & Stored).
  destruct (fetched_rows (State L (S key)) (cache_field a) _ _ _ [] Empty) as (g & Map).
  destruct (find_empty_back i (fst u) tau own h K (cache_field a) T_values key k w sign t L g slot tag site fs out back
    eq_refl eq_refl At Addr Stored Found Text Map Valid Key) as (picks & saved & d & Time & Same & Seen).
  subst back. destruct Prepared as (n & f & ds & limits & G & Eq & Model & Norm & Ty & Apart & Restore).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj (running_below _ _ _ _ _ _ _ _ At)) as Low.
  change (a < S key) in Low. assert (Early : a < d) by lia.
  assert (AtD : map_at T_values [] g (State L d) (cache_field a)).
  { exact (map_clock _ _ _ _ _ d Map). }
  pose proof (fresh_map _ _ _ _ _ (values_field a) d (Cell 0 (cached_value a g 0)) (S (S d))
    (Nat.lt_neq _ _ Early) AtD) as Fresh.
  destruct (cache_branch_observed (actual i) a ty term (at_cell (S n)) (at_cell f) key (RClass 9%positive)
    (normalized_type (frame_env a term ty n)) (prepared_exit n) L d K [] g 0 AtD Early)
    as (resume & Start & Exit).
  set (next := k (RVal (cached_value a g 0))).
  set (query := cache_end a resume).
  set (top := Automatic d::K).
  destruct (read_only_walk i picks own saved next K L d query top (cache_memory L d a g 0)
    (S (S d)) Seen ltac:(unfold next;rewrite Eq;exact Start))
    as (events & live & Walk & Passive & Store).
  destruct x as [data state]. cbn [snd] in Returned. subst state.
  destruct (client_prefix _ _ _ Walk data out post z dest Rest End)
    as (after & suffix & Parts & Skip & Rem).
  set (last := at_host i picks own live query top).
  set (pt := (after,(A.outside false out last,0))) in *.
  assert (Call : calling (snd pt) = Some last) by reflexivity.
  assert (Whole : es = (prefix ++ fs ++ events) ++ suffix) by now rewrite Cut,Split,Parts,!app_assoc.
  destruct suffix as [|j tail].
  - assert (Same : pt = z) by now inversion Rem.
    assert (EqCall : Some dest = Some last) by (rewrite <- End,<- Same;exact Call).
    subst z. unfold dest,last in EqCall.
    injection EqCall as E1 E2 E3 E4 E5. subst rho cmd J held mem.
    left. split;[|reflexivity]. exact (current_end _ _ _ Ready Ow Fit Earlier prefix u v tau own h K a key k site fs out picks
      saved next (data,(A.outside false out (at_host i picks own saved next K),0)) events pt live resume d L g _ Lt Beg Here Found Text Done eq_refl Saved Head Skip
      ltac:(rewrite Whole,!length_app;lia) Seen Early Walk Passive Store Obj).
  - right. refine (after_end_with i init es z a Ready Ow Fit Earlier Prior (prefix ++ fs ++ events) after (A.outside false out last,0)
      j tail dest picks own live L d g resume K key term ty n f w sign t ds limits G r St ret P M size accept
      Whole (routed_join _ _ _ _ _ Beg (routed_join _ _ _ _ _ Head Skip))
      Rem Call End Store Fresh Exit Model Low Time Empty Valid Key Norm Ty Restore ltac:(rewrite length_app;lia) _ _).
    intros later Flow. apply Keep. refine (through_join _ _ _ _ _ _ _ Flow).
    rewrite app_assoc. refine (through_join _ _ _ (prefix ++ fs) _ _ _ _).
    + exact (through_member i init prefix (u,v) y site fs out _ tau own h K 135
        [RLoc (cache_field a);RLoc (at_cell key)] k _ Beg Here eq_refl (or_introl eq_refl) Found Text).
    + exact (through_client _ _ _ _ _ _ _ _ (routed_join _ _ _ _ _ Beg Head)
        (ex_intro _ out eq_refl) Walk).
Qed.

Theorem empty_lookup_for : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry e rest tau own h K k key w sign t L rho held mem cmd J ret P M size r St accept term ty,
  let c := cache_find a key k in let y := at_host i tau own h c K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ e::rest -> runs (initial i init) prefix entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some y -> calling (snd z) = Some dest ->
  client_at i y (tau,Running c K (State L (S key))) ->
  fetch L (cache_field a) = Some (map_value T_values []) ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> fetch L (at_cell key) = Some (enc_typed w sign t) ->
  size <= List.length prefix -> prepared_lookup_for a key L k w sign t (actual i) K ret P M r St accept term ty ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
    miss_at_for i init es z a own ret P M size ty r St (List.length prefix) accept.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End At Empty Valid Key Bound Prepared.
  destruct (empty_lookup_with i init es z a Ready Ow Fit Earlier Prior prefix entry e rest tau own h K k key
    w sign t L rho held mem cmd J ret P M size r St accept term ty Cut Beg Tail Here End At Empty Valid Key
    Bound Prepared (fun pre _ _ _ => reads_from i init a (List.length prefix) -> reads_from i init a (List.length pre))
    (fun later Flow => reads_preserved _ _ _ _ Flow a)) as [[Done _]|Miss];[now left|now right].
Qed.

Theorem empty_lookup_in_run : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix entry e rest tau own h K k key w sign t L rho held mem cmd J ret P M size r St,
  let c := cache_find a key k in let y := at_host i tau own h c K in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ e::rest -> runs (initial i init) prefix entry -> runs entry (e::rest) z ->
  calling (snd entry) = Some y -> calling (snd z) = Some dest ->
  client_at i y (tau,Running c K (State L (S key))) ->
  fetch L (cache_field a) = Some (map_value T_values []) ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> fetch L (at_cell key) = Some (enc_typed w sign t) ->
  size <= List.length prefix -> prepared_lookup a key L k w sign t (actual i) K ret P M r St ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
    exists ty, root ty <> a /\ miss_at i init es z a own ret P M size ty r St (List.length prefix).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End At Empty Valid Key Bound Prepared.
  destruct Prepared as (term & ty & Prepared).
  destruct (empty_lookup_for i init es z a Ready Ow Fit Earlier Prior prefix entry e rest tau own h K k key
    w sign t L rho held mem cmd J (fun v => Leave (ret (CReturn v))) P M size r St rejected_system term ty
    Cut Beg Tail Here End At Empty Valid Key Bound Prepared) as [Done|Miss];[now left|].
  destruct Prepared as (n & f & ds & limits & G & _ & _ & _ & _ & Apart & _).
  right. exists ty. exact (conj Apart Miss).
Qed.
(* Carry the normalized operand and its actual type lvalue across both
   calls. The polynomial helper either delivers its exception or rejection
   to this frame, or initializes the local Expression used for the rows. *)
Definition after_polynomial i init es z a :=
  exists prefix entry suffix tau own held F M key term ty n f w sign t ds limits G r St d,
    let poly := Normalize.read w sign t in
    let env := prepared_env a term ty n f key in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    a < S key /\ S key < d /\ NativeKernelLinear.builder_at M a ds limits G r St /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch M (at_cell key) = Some (enc_typed w sign t) /\
    fetch M (at_cell f) = Some (norm_value t) /\ fetch M ty = Some (type_value w sign) /\
    fetch M (cache_field a) = Some (map_value T_values []) /\
    ((exists answer,
        let result := miss_status answer in
        let last := step_client i tau own held (prepared_exit n) F result in
        early_value answer /\ on_client entry last /\
        client_at i last (tau,step_finish (prepared_exit n) F (State M d) result)) \/
     (let cmd := expression_body env (prepared_exit n) d in let J := expression_stack d F in
      let L := expression_cells M d w sign poly 0 [] 0 in let last := at_host i tau own held cmd J in
      Syntax.int_ty_ok w sign = true /\ NativeKernelLinear.polynomial_fits w sign poly /\
      NativeCxxLogic.below d M /\ on_client entry last /\
      client_at i last (tau,Running cmd J (State L (S (S d)))) /\
      NativeKernelLinear.builder_at L a ds limits G r St /\ fetch L ty = Some (type_value w sign))).

Lemma polynomial_in_run : forall i init es z a dest,
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  resumed_miss i init es z a -> after_polynomial i init es z a.
Proof.
  intros * Ow Fit Call
    (own & ret & J & N & size & ty & r & St & since & prefix & entry & suffix & picks & held & F & M & key & term & n & f & w & sign & t &
     ds & limits & G & c & Cut & Beg & Rest & (out & Point) & At & Model & Low & Time & Empty &
     Valid & Key & Norm & Ty & _).
  destruct (read_miss_on_client i picks own held M (S (S c)) a term ty n f key F t w sign ds limits G r St
    Ow Fit Model Norm (proj2 Valid) Ty (proj1 Valid) At)
    as [(tau & d & answer & events & last & Later & Early & Walk & Back & _)|
        (Width & Poly & d & tau & steps & events & last & Later & Below & Walk & _ & _ & _ & Back)].
  all: destruct (to_next_call _ _ _ Walk _ _ _ _ Rest
    (ex_intro _ out (f_equal (fun v => snd (A.active (fst v))) Point)) Call)
    as (y & post & Parts & Skip & Rem & There).
  all: exists (prefix ++ events),y,post,tau,own,last,F,M,key,term,ty,n,f,w,sign,t,ds,limits,G,r,St,d.
  all: split;[now rewrite Cut,Parts,app_assoc|].
  all: split;[exact (routed_join _ _ _ _ _ Beg Skip)|]. all: split;[exact Rem|].
  all: split;[exact Low|]. all: split;[lia|]. all: split;[exact Model|].
  all: split;[exact Valid|]. all: split;[exact Key|]. all: split;[exact Norm|].
  all: split;[exact Ty|]. all: split;[exact Empty|].
  - left. exists answer. exact (conj Early (conj There Back)).
  - right. exact (conj Width (conj Poly (conj Below (conj There (conj Back
      (expression_builder _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Below Model Ty)))))).
Qed.

(* Keep the original continuation and the prefix of this invocation.
   A failed read restores the fuel frame, unwinds both kinds of proposition
   caller and reaches the return of this very system. *)
Definition returned_read i init es z a own leave K N size (accept : ending rv -> Prop) :=
  exists prefix entry suffix picks held d answer,
    let final := response_point (actual i) picks own held leave K answer 0 in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    size <= List.length prefix /\ a < d /\ (exists site, snd entry = (A.outside false site final,0)) /\
    client_at i final (picks,ends leave K (State N d) answer) /\ accept answer.

Definition rejected_read i init es z a own ret K N size :=
  exists prefix entry suffix picks held d answer,
    let leave := fun v => Leave (ret (CReturn v)) in
    let final := response_point (actual i) picks own held leave K answer 0 in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    size <= List.length prefix /\ a < d /\ on_client entry final /\
    client_at i final (picks,ends leave K (State N d) answer) /\ rejected_system answer.

Lemma system_read : forall i init es z a own ret K N size,
  returned_read i init es z a own (fun v => Leave (ret (CReturn v))) K N size rejected_system ->
  rejected_read i init es z a own ret K N size.
Proof.
  intros * (pre & x & tail & picks & held & d & answer & Cut & Beg & Rest & Length & Early & [site At] & Back).
  exists pre,x,tail,picks,held,d,answer. do 5 (split;[assumption|]).
  split;[exists site;now rewrite At|exact Back].
Qed.

From CppL Require Import NativeUnrTableSave NativeUnrTablePathBorrow NativeUnrTablePathState NativeUnrTableBuildMonomials
  NativeUnrTableBuildRead NativeUnrTableBuildReturn NativeUnrTablePathValue NativeUnrTablePathConvertText.
From CppL Require Semantics NativeKernelLinearSteps.

Lemma no_saved_values : forall M a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  Linear.svalues St = [] -> fetch M (cache_field a) = Some (map_value T_values []).
Proof.
  intros * Model Empty.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Model)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & (_ & _ & (_ & Present & _) & _) & _).
  destruct xt as [|[[[w s] t] [rows k]] rest].
  - unfold fetch. change (root (cache_field a)) with a. rewrite Look. reflexivity.
  - destruct (Present w s t rows k (or_introl eq_refl)) as (e & Found & _).
    rewrite Empty in Found. discriminate.
Qed.

Lemma empty_cache_model : forall M a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (cache_field a) = Some (map_value T_values []) ->
  Linear.svalues St = [].
Proof.
  intros * Builder Empty.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Builder)
    as (gen & pc & pl & lv & hints & vt & xt & dt & rt & At & Parts & _).
  unfold fetch in Empty. change (root (cache_field a)) with a in Empty. rewrite At in Empty.
  change (Some (map_value T_values (map value_row xt)) = Some (map_value T_values [])) in Empty.
  destruct xt;[|discriminate].
  destruct Parts as (_ & _ & (_ & _ & Complete) & _).
  destruct (Linear.svalues St) as [|[[[w s] t] e] rest];[reflexivity|].
  destruct (Complete w s t e) as (rs & z & Lost).
  - cbn [Linear.find_value]. change (Linear.key_eqb w s t w s t) with (NativeKernelLinearValues.same_key (w,s,t) (w,s,t)). rewrite NativeKernelLinearValues.same_key_refl. reflexivity.
  - contradiction.
Qed.

Lemma empty_cache_room : forall M a ds limits G r St,
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M (cache_field a) = Some (map_value T_values []) ->
  NativeUnrTablePathCoverage.cache_room 0 St.
Proof.
  intros * Builder Empty. unfold NativeUnrTablePathCoverage.cache_room.
  rewrite (empty_cache_model _ _ _ _ _ _ _ Builder Empty). apply Nat.le_0_l.
Qed.

Definition cache_space St :=
  exists extra, NativeUnrTablePathCoverage.cache_room extra St /\ (Z.of_nat extra <= 3 * 2 ^ 63)%Z.

Lemma uncharged_space : forall St, NativeUnrTablePathCoverage.cache_room 0 St -> cache_space St.
Proof. intros St Room. exists 0. split;[exact Room|vm_compute;discriminate]. Qed.

Lemma literal_saving_with : forall i init bound R a M key term ty n f w sign t ds limits G r St d tick z,
  let L := operand_cells M d w sign ([],z) in
  let s := State L tick in
  NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w sign) ->
  cache_space St ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> key < d ->
  fetch M (at_cell key) = Some (enc_typed w sign t) ->
  cache_access i init bound R s a ->
  empty_source i init bound R s (NativeCxxValue.member (at_cell (S d)) F_terms) ->
  saving_value i init bound R s (next_operand a term ty n f key d w ([],z)).
Proof.
  intros * Below Model Ty (extra & Room & Cost) Valid Time Key Access Header.
  exists a,key,(S d),(save_resume (expression_names (prepared_env a term ty n f key) d)
    (fun u => Leave (prepared_exit n u))),w,sign,t,[],(Semantics.twrap w sign z),ds,limits,G,r,St,extra.
  split;[reflexivity|]. split;[exact Access|]. split.
  - split;[apply NativeCxxLogic.fetch_here|]. split;[exact I|].
    apply IndexedHere. left. exact (conj eq_refl Header).
  - split.
    + exact (proj1 (expression_builder M a d ds limits G r St ty w sign ([],z) 0 []
        (Semantics.twrap w sign z) Below Model Ty)).
    + split;[exact Room|].
      split;[exact Cost|]. split;[exact Valid|].
      unfold s,L,operand_cells,expression_cells. cbn [memory].
      rewrite !NativeCxxLogic.fetch_there by (change (root (at_cell key)) with key;lia).
      exact Key.
Qed.

Lemma literal_saving : forall i init bound R a M key term ty n f w sign t ds limits G r St d tick z,
  let L := operand_cells M d w sign ([],z) in
  let s := State L tick in
  NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w sign) ->
  fetch M (cache_field a) = Some (map_value T_values []) ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> key < d ->
  fetch M (at_cell key) = Some (enc_typed w sign t) ->
  cache_access i init bound R s a ->
  empty_source i init bound R s (NativeCxxValue.member (at_cell (S d)) F_terms) ->
  saving_value i init bound R s (next_operand a term ty n f key d w ([],z)).
Proof.
  intros * Below Model Ty Empty Valid Time Key Access Header.
  exact (literal_saving_with i init bound R a M key term ty n f w sign t ds limits G r St d tick z
    Below Model Ty (uncharged_space _ (empty_cache_room _ _ _ _ _ _ _ Model Empty)) Valid Time Key Access Header).
Qed.

Lemma literal_origin : forall i init bound R a M key term ty n f w sign t ds limits G r St d tick z,
  let L := operand_cells M d w sign ([],z) in
  let s := State L tick in
  NativeCxxLogic.below d M ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  fetch M ty = Some (type_value w sign) ->
  fetch M (cache_field a) = Some (map_value T_values []) ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> key < d ->
  fetch M (at_cell key) = Some (enc_typed w sign t) ->
  cache_access i init bound R s a ->
  empty_source i init bound R s (NativeCxxValue.member (at_cell (S d)) F_terms) ->
  row_origin i init bound R (next_operand a term ty n f key d w ([],z)) s.
Proof.
  intros * Below Model Ty Empty Valid Time Key Access Header.
  right. right. left.
  exact (literal_saving i init bound R a M key term ty n f w sign t ds limits G r St d tick z
    Below Model Ty Empty Valid Time Key Access Header).
Qed.

Definition expression_from (before : lookup_invariant) i init es z a ty r St
    (carry : _ -> nat -> list NativeUnrMachine.frame -> list (nat * cell) -> Prop) :=
  exists prefix entry suffix tau own held F M key term n f w sign t ds limits G d,
    let poly := Normalize.read w sign t in
    let env := prepared_env a term ty n f key in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    a < S key /\ S key < d /\ NativeKernelLinear.builder_at M a ds limits G r St /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch M (at_cell key) = Some (enc_typed w sign t) /\
    fetch M (at_cell f) = Some (norm_value t) /\ fetch M ty = Some (type_value w sign) /\
    fetch M (cache_field a) = Some (map_value T_values []) /\ (carry own n F M /\ before prefix F M (w,sign,t)) /\
     (let cmd := expression_body env (prepared_exit n) d in let J := expression_stack d F in
      let L := expression_cells M d w sign poly 0 [] 0 in let last := at_host i tau own held cmd J in
      Syntax.int_ty_ok w sign = true /\ NativeKernelLinear.polynomial_fits w sign poly /\
      NativeCxxLogic.below d M /\ (exists site, snd entry = (A.outside false site last,0)) /\
      client_at i last (tau,Running cmd J (State L (S (S d)))) /\
      NativeKernelLinear.builder_at L a ds limits G r St /\ fetch L ty = Some (type_value w sign) /\
      NativeUnrTableFreshTerms.factor_declaration i init es J /\
      exists history at_call post picks tick out,
        let action := next_operand a term ty n f key d w poly in
        let point := at_host i picks own out action J in
        suffix = history ++ post /\ runs entry history at_call /\ runs at_call post z /\
        host_walk last history point /\ on_client at_call point /\ S (S d) <= tick /\
        client_at i point (picks,Running action J (State (operand_cells M d w sign poly) tick)) /\
        cache_access i init (List.length es) (fst (fst at_call)) (src own out) a /\
        (fst poly = [] -> literal_birth i init (prefix ++ history) at_call picks own out action J d) /\
        (fst poly = [] ->
          empty_source i init (List.length es) (fst (fst at_call)) (src own out)
            (NativeCxxValue.member (at_cell (S d)) F_terms) ->
          row_origin i init (List.length es) (fst (fst at_call)) action (src own out))).

Definition expression_under := expression_from (fun _ _ _ _ => True).

Definition expression_started i init es z a ty r St :=
  expression_under i init es z a ty r St (fun _ _ _ _ => True).

From CppL Require Import NativeUnrTableBuildLinks NativeUnrTableSorted
  NativeUnrTableVariableRender NativeUnrTablePathProduct NativeUnrTablePathRecurse NativeUnrTablePathState
  NativeUnrTablePathCoverage NativeUnrTableRegistrationFlow NativeUnrTableRegistrationInput NativeUnrTableRegistrationNext.
From CppL Require NativeCxxHeapLogic NativeKernelLinearValueModel NativeKernelTrees.

(* The translation entry supplies both table models. Their contents depend
   only on the linear state. The routed addresses are resolved separately
   from actual requests. *)
Definition initial_links a :=
  exists M ds limits G cs,
    NativeKernelLinear.builder_at M a ds limits G fuel_bound (NativeUnrTableFreshTerms.constraints_only cs) /\
    builder_links a M 1 0 0 0 2 0 3 0.

Lemma links_at_entry : forall i init es z a, first_builder_call i init es z a -> initial_links a.
Proof.
  intros * (Q & pre & mid & post & tau & own & h & K & k & pc & pl & ps & goal & facts & ret &
    q & f & count & N & ds0 & limits0 & G0 & Fs & P & places & refute & p & _ & _ & _ & _ &
    _ & _ & Model & Links & _).
  eexists _,ds0,limits0,G0,[]. exact (conj Model Links).
Qed.

Lemma first_factor_tables : forall prefix_rows a, initial_links a ->
  forall M ds limits G r, NativeKernelLinear.builder_at M a ds limits G r (NativeUnrTableFreshTerms.constraints_only prefix_rows) ->
  exists D m vt B tree,
    variable_link a M D m 1 0 vt /\ table_in (memory B) 0 0 tree /\
    NativeCxxLogic.below (next B) (memory B) /\
    fetch M (NativeCxxValue.member (at_cell a) F_divisions_) = Some (map_value T_divisions (rows tree)).
Proof.
  intros prefix_rows a (N & ds0 & limits0 & G0 & prior & Model & Links) M ds limits G r Active.
  destruct Links as (D & m & vt & B & tree & X & mx & xt & C & mc & ct & (Stored & Small & Get)
    & Found & Low & Read & _).
  destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Model Active eq_refl eq_refl eq_refl)
    as (Vars & _ & Divs).
  exists D,m,vt,B,tree. split;[exact (conj Stored (conj Small (eq_trans Vars Get)))|].
  exact (conj Found (conj Low (eq_trans Divs Read))).
Qed.
Lemma first_variable : forall prefix_rows i a,
  owed i -> fit (environment i) -> initial_links a ->
  forall tau own h K k M n ty d w sign t poly fs cf ds limits G,
  let q := factor_slot (NativeUnrTablePathValue.item_at d 0 0) in
  let c := borrow_call a ty q k in let first := at_host i tau own h c K in
  let origin := (tau,Running c K (State M n)) in
  client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G (Nat.pred fuel_bound) (NativeUnrTableFreshTerms.constraints_only prefix_rows) ->
  fetch M ty = Some (type_value w sign) -> root ty <> a -> a < d ->
  Syntax.int_ty_ok w sign = true -> NativeKernelLinear.polynomial_fits w sign poly ->
  poly = Normalize.read w sign t -> nth_error (fst poly) 0 = Some (fs,cf) ->
  lookup d M = Some (Cell 0 (NativeUnrTablePathValue.read_object w sign poly)) ->
  (exists events picks held tick e,
     let last := response_point (actual i) picks own held k K (Thrown e) 0 in
     n <= tick /\ NativeCxxLogic.only_allocation e /\ host_walk first events last /\
     client_at i last (picks,ends k K (State M tick) (Thrown e))) \/
  (exists D m vt B tree dt g,
     variable_prepared i origin first own k K M n a D m 1 0 vt 0 0 tree dt g (State M n) B 0 0
       ty q w sign fs ds limits G (Nat.pred fuel_bound) (NativeUnrTableFreshTerms.constraints_only prefix_rows)).
Proof.
  intros prefix_rows. intros * Ow Fit Call. intros * At Model Ty Apart Earlier Width Fits Read Pos Look.
  destruct (first_factor_tables prefix_rows a Call _ _ _ _ _ Model)
    as (D & m & vt & B & tree & Vars & Table & Small & Div).
  assert (Course : through_call i origin (table_reply i (turn (actual i))) [] origin)
    by (apply keep_course;[constructor|intros [Lost|Lost];discriminate]).
  destruct (active_tables i origin (turn (actual i)) [] tau own h c K M n a D m 1 0 vt 0 0 tree
     (State M n) B 0 0 ds limits G (Nat.pred fuel_bound) (NativeUnrTableFreshTerms.constraints_only prefix_rows)
     Course At Model accounted_empty Vars Table Small Div) as (_ & _ & dt & g & Input).
  assert (Nonempty : fs <> []).
  { apply (NativeKernelLinearValueModel.read_monomial w sign t fs cf).
    rewrite <- Read. eapply nth_error_In. exact Pos. }
  destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Fits))) Pos) as (Size & Good & _).
  assert (Item : fetch M (NativeUnrTablePathValue.item_at d 0 0) =
      Some (NativeKernelLinear.enc_monomial (fs,cf)))
    by (exact (NativeUnrTablePathValue.read_item _ _ _ _ _ _ _ _ Look Pos)).
  assert (Arg : fetch M q = Some (factor_vector fs))
    by (eapply NativeCxxLogic.fetch_member;[exact Item|reflexivity]).
  destruct (variable_key_lookup i tau own h k K M n a D m 1 0 vt 0 0 tree dt g (State M n) B 0 0
    ty q w sign fs ds limits G (Nat.pred fuel_bound) (NativeUnrTableFreshTerms.constraints_only prefix_rows) Ow Fit Input Model Ty Apart Arg
    ltac:(change (d <> a);lia) ltac:(discriminate) Width Nonempty Size Good)
    as [[_ [Lost|Fail]]|Found].
  - discriminate.
  - now left.
  - right. exists D,m,vt,B,tree,dt,g. exact Found.
Qed.

Lemma initial_variables : forall prefix_rows M a ds limits G r,
  NativeKernelLinear.builder_at M a ds limits G r (NativeUnrTableFreshTerms.constraints_only prefix_rows) ->
  fetch M (vars a) = Some (map_value T_variables []).
Proof.
  intros prefix_rows. intros * Active.
  destruct (NativeKernelLinearValues.builder_at_parts _ _ _ _ _ _ _ Active)
    as (g & pc & pl & lv & hints & vt & xt & dt & rt & Look & (_ & (_ & Listed) & _) & _).
  destruct vt as [|[[[w s] t] j] vt].
  - unfold fetch. change (root (vars a)) with a. rewrite Look. reflexivity.
  - pose proof (proj1 (Listed w s t j) (or_introl eq_refl)) as Bad. discriminate.
Qed.

Definition literal_frame_with
    (keep : list NativeUnrMachine.frame -> NativeCxxLogic.heap -> Prop -> Prop) prefix_rows i a tau own h K key d k :=
  exists term ty n f F L c x,
    let env := prepared_env a term ty n f key in
    let cmd := save_call a key (S d) k in
    let M := save_heap (S d) 0 [] x L in
    K = expression_stack d F /\
    k = save_resume (expression_names env d) (fun u => Leave (prepared_exit n u)) /\
    client_at i (at_host i tau own h cmd K) (tau,Running cmd K (State M c)) /\
    fetch M (cache_field a) = Some (map_value T_values []) /\
    exists V U ds limits G, L = (d,V)::U /\ a < d /\ keep F U (value_frame a n F U) /\
      NativeKernelLinear.builder_at U a ds limits G (Nat.pred fuel_bound) (NativeUnrTableFreshTerms.constraints_only prefix_rows) /\
      exists w sign t v, key < d /\ fetch U (at_cell key) = Some (enc_typed w sign t) /\
        NativeKernelLinearValues.key_fits (w,sign,t) /\ Normalize.read w sign t = ([],v) /\
        Syntax.int_ty_ok w sign = true /\ NativeKernelObjects.fits_wide v /\ x = Semantics.twrap w sign v.
Definition literal_frame := literal_frame_with (fun _ _ P => P).

Definition literal_request_with
    (keep : list event -> (nat -> bool) -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> Prop -> Prop)
    prefix_rows i init es z a :=
  exists prefix entry suffix tau own h K key d k,
    let cmd := save_call a key (S d) k in let first := at_host i tau own h cmd K in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    calling (snd entry) = Some first /\
    literal_birth i init prefix entry tau own h cmd K d /\
    literal_frame_with (keep prefix own) prefix_rows i a tau own h K key d k /\
    (empty_source i init (List.length es) (fst (fst entry)) (src own h)
        (NativeCxxValue.member (at_cell (S d)) F_terms) ->
     saving_value i init (List.length es) (fst (fst entry)) (src own h) cmd).
Definition factor_caller a base k K ty w s parts :=
  exists term n f key d M cf ms v F,
    let poly := ((parts,cf)::ms,v) in let env := prepared_env a term ty n f key in
    base = expression_cells M d w s poly 0 [] 0 /\
    K = expression_stack d F /\ k = factor_callback env (prepared_exit n) d w 0 (first_route poly d) /\
    a < d /\ root ty <> a /\ fetch M ty = Some (type_value w s) /\
    Syntax.int_ty_ok w s = true /\ NativeKernelLinear.polynomial_fits w s poly /\ NativeCxxLogic.below d M.
Definition factor_frame a M n f w sign parts r ty k K :=
  parts <> [] /\ fits_size (List.length parts) /\ every NativeKernelTrees.term_fits parts /\
  exists base L,
    M = (f,Cell 0 (enc_typed w sign (Normalize.rfactors w sign parts))) ::
      memory (frame_at a L n true) /\
    a < n /\ S (S n) <= f /\ took_level a base (S r) L /\
    NativeKernelLinear.level_at L a r /\ Nat.pred fuel_bound = S r /\
    factor_caller a base k K ty w sign parts.
Definition factor_at_using prefix_rows (carry : (nat -> bool) -> NativeCxxLogic.heap -> nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop) i init es z a suffix :=
  exists prefix entry tau own h K f tail ty q n w s u k M c ds limits G r,
    let after := found_after a (borrowed ty q) n tail w s u f in
    let cmd := find_call a f after in let frames := Automatic f :: division_stack n k K in
    let first := at_host i tau own h cmd frames in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\ runs entry suffix z /\
    calling (snd entry) = Some first /\ client_at i first (tau,Running cmd frames (State M c)) /\
    NativeKernelLinear.builder_at M a ds limits G r (NativeUnrTableFreshTerms.constraints_only prefix_rows) /\
    NativeKernelLinearValues.key_fits (w,s,u) /\ fetch M (at_cell f) = Some (enc_typed w s u) /\
    fetch M (vars a) = Some (map_value T_variables []) /\ c = S f /\ a < f /\
    kernel_function 443 = Some (variable_method (SSeq find_stmt tail)) /\
    fetch M ty = Some (type_value w s) /\ root ty <> a /\ root ty <> f /\
    Syntax.int_ty_ok w s = true /\
    (exists parts, u = Normalize.rfactors w s parts /\ fetch M q = Some (factor_vector parts) /\
      root q <> a /\ root q <> f /\ NativeCxxValue.path q <> [] /\
      factor_frame a M n f w s parts r ty k K /\ carry own M n k K ty w s parts) /\
    reads_from i init a (List.length prefix).
Definition factor_at_with prefix_rows (carry : nat -> (rv -> command) -> list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop) :=
  factor_at_using prefix_rows (fun _ _ => carry).
Definition factor_at prefix_rows := factor_at_with prefix_rows (fun _ _ _ _ _ _ _ => True).
From CppL Require NativeUnrTableBuildCacheRestore NativeKernelLinearMembers NativeUnrTableVariableLayout.

Definition literal_request := literal_request_with (fun _ _ _ _ P => P).

(* Keep the frame of the lookup through the client walk to insert.
   The insert itself is not part of this read-only interval. *)
Definition literal_from cs (before : lookup_invariant) (who : nat -> bool) i init es z a :=
  literal_request_with (fun prefix own F M Frame => Frame /\ own = who /\
    reads_from i init a (List.length prefix) /\ exists start u, before start F M u) cs i init es z a.

Lemma literal_from_request : forall cs before who i init es z a,
  literal_from cs before who i init es z a -> literal_request cs i init es z a.
Proof.
  intros * (pre & x & tail & tau & own & h & K & key & d & k & Cut & Start & Rem & At & Birth &
    (term & ty & n & f & F & L & c & v & Stack & Next & Seen & Empty & cell & M & ds & limits & G &
      Locals & Low & [Frame _] & Rest) & Saving).
  exists pre,x,tail,tau,own,h,K,key,d,k.
  split;[exact Cut|]. split;[exact Start|]. split;[exact Rem|]. split;[exact At|].
  split;[exact Birth|]. split;[|exact Saving].
  exists term,ty,n,f,F,L,c,v. split;[exact Stack|]. split;[exact Next|]. split;[exact Seen|].
  split;[exact Empty|]. exists cell,M,ds,limits,G.
  exact (conj Locals (conj Low (conj Frame Rest))).
Qed.

Lemma value_frame_moved : forall a n F M U,
  value_frame a n F M -> NativeKernelLinearMembers.moved a M U -> value_frame a n F U.
Proof.
  intros * (f & w & s & t & k & J & L & Low & Later & -> & ->) Move.
  destruct (NativeUnrTableBuildCacheRestore.caller_cell _ _ _ _ _ _ _ _ Low Later Move)
    as (P & -> & _).
  exists f,w,s,t,k,J,P. exact (conj Low (conj Later (conj eq_refl eq_refl))).
Qed.

Definition framed_slot a n F f U :=
  NativeUnrTableFreshTerms.normalized_slot f U /\ value_frame a n F U.

Definition read_slot a w s key poly n F f U :=
  framed_slot a n F f U /\ exists t, Normalize.read w s t = poly /\
    NativeKernelLinearValues.key_fits (w,s,t) /\ fetch U (at_cell key) = Some (enc_typed w s t).

Definition slot_history := nat -> list NativeUnrMachine.frame -> NativeCxxLogic.heap -> Prop.

Definition framed_site_for (keep : slot_history) prefix_rows i init es a tick k K ty w s parts :=
  NativeUnrTableFreshTerms.factor_site_by prefix_rows
    (fun key poly n F f U => read_slot a w s key poly n F f U /\ keep n F U)
    i init es a tick k K ty w s parts.

Definition framed_site := framed_site_for (fun _ _ _ => True).

Lemma site_frame : forall keep prefix_rows i init es a tick k K ty w s parts,
  framed_site_for keep prefix_rows i init es a tick k K ty w s parts ->
  framed_site prefix_rows i init es a tick k K ty w s parts.
Proof.
  intros * [Birth (pre & x & flag & site & tau & own & h & M & d & term & n & f & key & F & cf & ms & v &
    ds & limits & G & t & Small & Run & Here & At & Model & Ty & Away & Valid & Nonempty & Poly & Stack &
    Call & Low & KeyLow & Below & Good & Key & Typed & Carried)].
  split;[exact Birth|].
  exists pre,x,flag,site,tau,own,h,M,d,term,n,f,key,F,cf,ms,v,ds,limits,G,t.
  do 18 (split;[assumption|]). intro cl. exact (conj (proj1 (Carried cl)) I).
Qed.

Definition factor_request prefix_rows i init es z a := exists suffix,
  factor_at_with prefix_rows (framed_site prefix_rows i init es a) i init es z a suffix.
(* The variable call spends one level and pushes its frame and key.
   Keep the underlying operand and the exact callback, even when the
   body changes the Builder before it refuses the index. *)
Definition factor_source (before : lookup_invariant) a (own held : nat -> bool) (H : NativeCxxLogic.heap) k J ty w sign parts :=
  held = own /\
  exists prefix F M term n f key d cf ms v t,
    let poly := ((parts,cf)::ms,v) in let env := prepared_env a term ty n f key in
    J = expression_stack d F /\
    k = factor_callback env (prepared_exit n) d w 0 (first_route poly d) /\
    a < d /\ value_frame a n F M /\
    NativeKernelLinearMembers.moved a (expression_cells M d w sign poly 0 [] 0) (tl (tl H)) /\
    before prefix F M (w,sign,t).

Definition slot_from (before : lookup_invariant) a n F U :=
  exists prefix M u, value_frame a n F M /\ NativeKernelLinearMembers.moved a M U /\
    before prefix F M u.

Definition factor_from prefix_rows before own i init es z a := exists suffix,
  factor_at_using prefix_rows (fun held H tick k J ty w sign parts =>
    framed_site_for (slot_from before a) prefix_rows i init es a tick k J ty w sign parts /\
    factor_source before a own held H k J ty w sign parts) i init es z a suffix.

Lemma factor_weaken : forall prefix_rows i init es z a suffix
  (A B : (nat -> bool) -> NativeCxxLogic.heap -> nat -> (rv -> command) ->
     list NativeUnrMachine.frame -> place -> nat -> bool -> list Syntax.term -> Prop),
  (forall held H tick k J ty w sign parts,
    A held H tick k J ty w sign parts -> B held H tick k J ty w sign parts) ->
  factor_at_using prefix_rows A i init es z a suffix -> factor_at_using prefix_rows B i init es z a suffix.
Proof.
  intros * Change (pre & x & tau & own & h & K & f & tail & ty & q & n & w & s & u & k & M & c &
    ds & limits & G & r & Cut & Begin & Run & At & Seen & Model & Valid & Key & Empty & Time & Low &
    Site & Typed & Apart & TKey & Width & (parts & Eq & Factors & Other & FKey & Proper & Frame & Keep) & Reads).
  exists pre,x,tau,own,h,K,f,tail,ty,q,n,w,s,u,k,M,c,ds,limits,G,r.
  do 16 (split;[assumption|]). split;[|exact Reads]. exists parts.
  exact (conj Eq (conj Factors (conj Other (conj FKey (conj Proper (conj Frame
    (Change _ _ _ _ _ _ _ _ _ Keep))))))).
Qed.

Lemma factor_from_request : forall prefix_rows before own i init es z a,
  factor_from prefix_rows before own i init es z a -> factor_request prefix_rows i init es z a.
Proof.
  intros * (suffix & Call). exists suffix.
  exact (factor_weaken _ _ _ _ _ _ _ _ _ (fun _ _ _ _ _ _ _ _ _ kept =>
    site_frame _ _ _ _ _ _ _ _ _ _ _ _ _ (proj1 kept)) Call).
Qed.

(* The next source step after a miss is independent of the previous
   contents of values_. Both outcomes use the same return frame and run. *)
Lemma polynomial_walk : forall i init es z a dest own ret K N size accept
    prefix entry suffix picks held F M key term ty n f w sign t ds limits G r St c st,
  let env := prepared_env a term ty n f key in
  let cmd := cache_missing env (prepared_exit n) in
  let first := at_host i picks own held cmd F in
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  es = prefix ++ suffix -> runs (initial i init) prefix entry -> runs entry suffix z ->
  snd entry = (A.outside false st first,0) ->
  client_at i first (picks,Running cmd F (State M (S (S c)))) ->
  NativeKernelLinear.builder_at M a ds limits G r St -> a < S key -> S key <= c ->
  NativeKernelLinearValues.key_fits (w,sign,t) ->
  fetch M (at_cell f) = Some (norm_value t) -> fetch M ty = Some (type_value w sign) ->
  return_lookup (actual i) n F M ret K N accept -> size <= List.length prefix ->
  returned_read i init es z a own ret K N size accept \/
  (Syntax.int_ty_ok w sign = true /\
   NativeKernelLinear.polynomial_fits w sign (Normalize.read w sign t) /\
   exists d tau events last y post rho tick trail out call tail,
     let poly := Normalize.read w sign t in
     let body := expression_body env (prepared_exit n) d in let J := expression_stack d F in
     let L := expression_cells M d w sign poly 0 [] 0 in let middle := at_host i tau own last body J in
     let next := next_operand a term ty n f key d w poly in let here := at_host i rho own out next J in
     S (S (S c)) <= d /\ NativeCxxLogic.below d M /\ host_walk first events middle /\
     client_at i middle (tau,Running body J (State L (S (S d)))) /\
     NativeKernelLinear.builder_at L a ds limits G r St /\ fetch L ty = Some (type_value w sign) /\
     suffix = events ++ post /\ runs entry events y /\ runs y post z /\
     post = trail ++ tail /\ runs y trail call /\ runs call tail z /\ on_client call here /\
     S (S d) <= tick /\ host_walk middle trail here /\
     client_at i here (rho,Running next J (State (operand_cells M d w sign poly) tick)) /\
     NativeUnrTableFreshTerms.factor_declaration i init es J /\
     (fst poly = [] -> literal_birth i init (prefix ++ events ++ trail) call rho own out next J d) /\
     (forall u clock answer trace live,
       S (S c) <= clock -> early_value answer ->
       host_walk first trace (step_client i u own live (prepared_exit n) F (miss_status answer)) ->
       client_at i (step_client i u own live (prepared_exit n) F (miss_status answer))
         (u,step_finish (prepared_exit n) F (State M clock) (miss_status answer)) ->
       returned_read i init es z a own ret K N size accept)).
Proof.
  intros * Ow Fit Call Cut Beg Rest Point At Model Low Time Valid Norm Ty Restore Length.
  assert (Here : on_client entry (at_host i picks own held (cache_missing (prepared_env a term ty n f key) (prepared_exit n)) F))
    by (exists st;now rewrite Point).
  assert (Exit : forall tau d answer events last,
      S (S c) <= d -> early_value answer ->
      host_walk (at_host i picks own held (cache_missing (prepared_env a term ty n f key) (prepared_exit n)) F)
        events (step_client i tau own last (prepared_exit n) F (miss_status answer)) ->
      client_at i (step_client i tau own last (prepared_exit n) F (miss_status answer))
        (tau,step_finish (prepared_exit n) F (State M d) (miss_status answer)) ->
      returned_read i init es z a own ret K N size accept).
  { intros tau d answer events last Later Early Walk Back.
    destruct (Restore d answer Early) as (price & clock & result & Large & Error & Route).
    set (cb := fun v => prepared_exit n (CReturn v)).
    set (leave := ret).
    set (origin := (tau,ends cb F (State M d) answer)).
    assert (Seen : client_at i (response_point (actual i) tau own last cb F answer 0) origin)
      by (destruct answer;exact Back).
    destruct (response_progress i origin [] (turn (actual i)) tau own last cb F M d answer leave K
      (State N clock) result price
      ltac:(apply keep_course;[constructor|destruct answer;intros [Lost|Lost];discriminate]) Seen Route)
      as (steps & out & live & _ & _ & Pass & _ & Done).
    assert (Go : host_walk (at_host i picks own held
       (cache_missing (prepared_env a term ty n f key) (prepared_exit n)) F)
       (events ++ out) (response_point (actual i) tau own live leave K result 0)).
    { refine (walks_together _ _ _ Walk _ _ _). destruct answer;exact Pass. }
    destruct (to_next_call _ _ _ Go _ _ _ _ Rest Here Call)
      as (y & post & Parts & Skip & Rem & There).
    exists (prefix ++ events ++ out),y,post,tau,live,clock,result.
    split;[now rewrite Cut,Parts,app_assoc|].
    split;[exact (routed_join _ _ _ _ _ Beg Skip)|]. split;[exact Rem|].
    split;[rewrite length_app;lia|]. split;[lia|]. split;[|exact (conj Done Error)].
    exists st. exact (unarmed_gap _ _ _ Go entry st y Point Skip). }
  destruct (read_miss_on_client i picks own held M (S (S c)) a term ty n f key F t w sign ds limits G r St
    Ow Fit Model Norm (proj2 Valid) Ty (proj1 Valid) At)
    as [(tau & d & answer & events & last & Later & Early & Walk & Back & _)|
        (Width & Poly & d & tau & steps & events & last & Later & Below & Walk & Launch & _ & _ & Back)].
  - left. exact (Exit tau d answer events last ltac:(lia) Early Walk Back).
  - destruct (expression_builder M a d ds limits G r St ty w sign (Normalize.read w sign t) 0 [] 0 Below Model Ty)
      as [Active Read].
    destruct (expression_operand i tau own last F M a term ty n f key d w sign (Normalize.read w sign t)
      ds limits G r St Ow Fit Active Read Width Poly Back)
      as [(rho & tick & e & trail & out & Late & Error & Drop & Done)|
          (rho & tick & trail & out & Late & More & Course & Done)].
    + left. exact (Exit rho tick (Thrown e) (events ++ trail) out ltac:(lia) Error
        (walks_together _ _ _ Walk _ _ Drop) Done).
    + right. destruct (to_next_call _ _ _ Walk _ _ _ _ Rest Here Call)
        as (y & post & Parts & Skip & Rem & There).
      destruct (to_next_call _ _ _ More _ _ _ _ Rem There Call)
        as (call & tail & Suffix & Steps & End & AtCall).
      assert (Declared : NativeUnrTableFreshTerms.factor_declaration i init es (expression_stack d F)).
      { destruct entry as [data node]. cbn [snd] in Point. subst node.
        exact (NativeUnrTableFreshTerms.declared_factor i init es z prefix data st _ events y post dest d F
          tau own last _ _ ltac:(now rewrite Cut,Parts) Beg Skip Rem Call Launch Back). }
      assert (Birth : fst (Normalize.read w sign t) = [] ->
        literal_birth i init (prefix ++ events ++ trail) call rho own out
          (next_operand a term ty n f key d w (Normalize.read w sign t)) (expression_stack d F) d).
      { destruct (Normalize.read w sign t) as [ps v]. cbn [fst]. intros ->.
        destruct entry as [data node]. cbn [snd] in Point. subst node.
        eexists prefix,data,st,_,events,y,tau,last,_,_,trail,_,tick,(Semantics.twrap w sign v).
        split;[reflexivity|]. split;[exact Beg|]. split;[exact Skip|]. split;[exact Launch|].
        split;[exact Steps|]. split;[exact More|]. split;[exact Back|]. split;[exact Done|].
        split;[exact Course|]. split;apply NativeCxxHeapLogic.lookup_cons_eq. }
      split;[exact Width|]. split;[exact Poly|].
      exists d,tau,events,last,y,post,rho,tick,trail,out,call,tail.
      split;[exact Later|]. split;[exact Below|]. split;[exact Walk|]. split;[exact Back|].
      split;[exact Active|]. split;[exact Read|]. split;[exact Parts|]. split;[exact Skip|]. split;[exact Rem|].
      split;[exact Suffix|]. split;[exact Steps|]. split;[exact End|]. split;[exact AtCall|].
      split;[exact Late|]. split;[exact More|]. split;[exact Done|]. split;[exact Declared|].
      exact (conj Birth Exit).
Qed.
Theorem polynomial_result_from : forall (before after_read : lookup_invariant) i init es z a dest own ret K N size ty r St accept,
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  miss_under before i init es z a own ret K N size ty r St accept ->
  (forall pre later F M u, before pre F M u -> only_reads i init pre later -> after_read later F M u) ->
  returned_read i init es z a own ret K N size accept \/
  (expression_from after_read i init es z a ty r St
     (fun who n F M => who = own /\ return_lookup (actual i) n F M ret K N accept /\ value_frame a n F M) /\
   (forall prefix_rows, r = Nat.pred fuel_bound -> St = (NativeUnrTableFreshTerms.constraints_only prefix_rows) -> root ty <> a -> (forall pre F M u, before pre F M u -> reads_from i init a (List.length pre)) ->
    initial_links a ->
    (literal_from prefix_rows before own i init es z a \/ factor_from prefix_rows before own i init es z a) \/
    returned_read i init es z a own ret K N size accept)).
Proof.
  intros * Ow Fit Call
    (prefix & entry & suffix & picks & held & F & M & key & term & n & f & w & sign & t &
     ds & limits & G & c & Cut & Beg & Rest & (st & Point) & At & Model & Low & Time & Empty &
     Valid & Key & Norm & Ty & [Restore Frame] & Length & Supply & Continue) Track.
  assert (Here : on_client entry (at_host i picks own held (cache_missing (prepared_env a term ty n f key) (prepared_exit n)) F))
    by (exists st;now rewrite Point).
  destruct (polynomial_walk i init es z a dest own ret K N size accept prefix entry suffix picks held F M
      key term ty n f w sign t ds limits G r St c st Ow Fit Call Cut Beg Rest Point At Model Low Time
      Valid Norm Ty Restore Length) as [Returned|
      (Width & Poly & d & tau & events & last & y & post & rho & tick & trail & out & call & tail &
       Later & Below & Walk & Back & Active & Read & Parts & Skip & Rem & Suffix & Steps & End & AtCall &
       Late & More & Done & Declared & Birth & Exit)];[left;exact Returned|right].
  assert (Memory : src own out = State (operand_cells M d w sign (Normalize.read w sign t)) tick).
  { destruct Done as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
  assert (Cache : cache_access i init (List.length es) (fst (fst call)) (src own out) a /\
    exists flag site, snd call = (A.outside flag site
      (at_host i rho own out (next_operand a term ty n f key d w (Normalize.read w sign t)) (expression_stack d F)),0)).
  { refine (Supply (events ++ trail) call rho own out (next_operand a term ty n f key d w (Normalize.read w sign t))
      (expression_stack d F) _ (routed_join _ _ _ _ _ Skip Steps) (walks_together _ _ _ Walk _ _ More) _).
    - rewrite Cut,Parts,Suffix,!length_app. lia.
    - rewrite Memory. unfold operand_cells,expression_cells. cbn [memory].
      rewrite !NativeCxxLogic.fetch_there by (change (root (cache_field a)) with a; lia).
      exact Empty. }
  destruct Cache as [Cache (armed & site & Entry)].
  split.
  { exists (prefix ++ events),y,post,tau,own,last,F,M,key,term,n,f,w,sign,t,ds,limits,G,d.
    split;[now rewrite Cut,Parts,app_assoc|].
    split;[exact (routed_join _ _ _ _ _ Beg Skip)|]. split;[exact Rem|].
    split;[exact Low|]. split;[lia|]. split;[exact Model|].
    split;[exact Valid|]. split;[exact Key|]. split;[exact Norm|].
    split;[exact Ty|]. split;[exact Empty|]. split;[exact (conj (conj eq_refl (conj Restore Frame))
      (Track _ _ F M _ Continue (through_client _ _ _ _ _ _ _ _ Beg Here Walk)))|].
    split;[exact Width|]. split;[exact Poly|].
    split;[exact Below|]. split;[exists st;exact (unarmed_gap _ _ _ Walk entry st y Point Skip)|]. split;[exact Back|].
    split;[exact Active|]. split;[exact Read|].
    split;[exact Declared|]. exists trail,call,tail,rho,tick,out.
    split;[exact Suffix|]. split;[exact Steps|]. split;[exact End|]. split;[exact More|].
    split;[exact AtCall|]. split;[exact Late|]. split;[exact Done|].
    split;[exact Cache|]. split;[rewrite <- app_assoc;exact Birth|]. rewrite Memory in Cache |- *.
    destruct (Normalize.read w sign t) as [ps z0]. cbn [fst]. intros ->.
    exact (literal_origin _ _ _ _ a M key term ty n f w sign t ds limits G r St d tick z0
      Below Model Ty Empty Valid ltac:(lia) Key Cache). }
  intros prefix_rows Level Start Apart Reads First. subst r St.
  set (J := expression_stack d F) in *.
  set (env := prepared_env a term ty n f key) in *.
  assert (Reach : runs (initial i init) (prefix ++ events ++ trail) call)
    by exact (routed_join _ _ _ _ _ Beg (routed_join _ _ _ _ _ Skip Steps)).
  destruct (Normalize.read w sign t) as [[|[fs cf] ms] v] eqn:PolyRead.
  * left. left.
    exists (prefix ++ events ++ trail),call,tail,rho,own,out,J,key,d,
      (save_resume (expression_names env d) (fun u => Leave (prepared_exit n u))).
    split;[now rewrite Cut,Parts,Suffix,!app_assoc|]. split;[exact Reach|].
    split;[exact End|]. split;[rewrite Entry;reflexivity|]. split.
    { exact (Birth eq_refl). }
    split.
    { exists term,ty,n,f,F,((d,Cell 0 (NativeUnrTablePathValue.read_object w sign ([],v)))::M),
        tick,(Semantics.twrap w sign v).
      split;[reflexivity|]. split;[reflexivity|]. split;[exact Done|].
      split.
      - unfold save_heap. rewrite !NativeCxxLogic.fetch_there by (change (root (cache_field a)) with a;lia).
        exact Empty.
      - eexists _,M,ds,limits,G. split;[reflexivity|]. split;[lia|].
        split.
        { split;[exact Frame|]. split;[reflexivity|]. split.
          - rewrite length_app. exact (client_reads _ _ _ _ _ _ _ _ Beg Here
              (walks_together _ _ _ Walk _ _ More) (Reads _ F M _ Continue)).
          - exists prefix,(w,sign,t). exact Continue. }
        split;[exact Model|]. exists w,sign,t,v.
        split;[lia|]. split;[exact Key|]. split;[exact Valid|]. split;[exact PolyRead|].
        split;[exact Width|]. split;[|reflexivity].
        exact (NativeKernelLinearSteps.residue_wide _ _ _ Width (proj1 (proj2 Poly))). }
    rewrite Memory in Cache |- *.
    exact (literal_saving _ _ _ _ a M key term ty n f w sign t ds limits G _ _ d tick v
      Below Model Ty Empty Valid ltac:(lia) Key Cache).
  * set (poly := ((fs,cf)::ms,v)) in *.
    set (p := NativeUnrTablePathValue.item_at d 0 0).
    set (q := factor_slot p).
    set (k := factor_callback env (prepared_exit n) d w 0 (first_route poly d)).
    set (L := expression_cells M d w sign poly 0 [] 0) in *.
    assert (Look : lookup d L = Some (Cell 0 (NativeUnrTablePathValue.read_object w sign poly))).
    { unfold L,expression_cells. rewrite NativeCxxHeapLogic.lookup_cons_ne by lia.
      apply NativeCxxHeapLogic.lookup_cons_eq. }
    destruct (first_variable prefix_rows i a Ow Fit First rho own out J k L tick ty d w sign t poly fs cf
      ds limits G Done Active Read Apart ltac:(lia) Width Poly (eq_sym PolyRead) eq_refl Look)
      as [(route & sigma & held1 & b & e & Time1 & Only & Way & Seen)|
          (D & m & vt & B & tree & dt & g & route & sigma & held1 & L1 & r1 & j & rest & Site &
           Level1 & Before1 & Later1 & Put & Bound & Scoped & Good & Typed & TKey & Factors & FKey & _ & Way & _ & Seen & _)].
    -- right.
       set (popped := (sigma,ends k J (State L b) (Thrown e))).
       destruct (response_progress i popped [] (turn (actual i)) sigma own held1 k J L b
         (Thrown e) (fun v => prepared_exit n (CReturn v)) F (State M b) (Thrown e) []
         ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Seen
         ltac:(apply pass_drop;apply pass_drop;apply resting))
         as (_ & cleanup & final & _ & _ & Drop & _ & Restored).
       exact (Exit sigma b (Thrown e) (events ++ trail ++ route ++ cleanup) final ltac:(lia) Only
         (walks_together _ _ _ Walk _ _ (walks_together _ _ _ More _ _ (walks_together _ _ _ Way _ _ Drop)))
         Restored).
    -- left. right.
       destruct (to_next_call _ _ _ Way _ _ _ _ End AtCall Call)
         as (x & tail1 & Route & Lead & After & Reached).
       eexists tail1,((prefix ++ events ++ trail) ++ route),x,sigma,own,held1,J,j,rest,ty,q,tick,w,sign,
         (Normalize.rfactors w sign fs),k,_,(S j),ds,limits,G,r1.
       split;[now rewrite Cut,Parts,Suffix,Route,!app_assoc|].
       split;[exact (routed_join _ _ _ _ _ Reach Lead)|]. split;[exact After|].
       destruct (client_gap _ _ _ Way call armed site x Entry Lead) as (_ & arm1 & st1 & Actual).
       split;[rewrite Actual;reflexivity|]. split;[exact Seen|]. split;[exact Scoped|].
       split;[exact Good|]. split;[apply NativeCxxLogic.fetch_here|].
       split;[exact (initial_variables prefix_rows _ _ _ _ _ _ Scoped)|].
       split;[reflexivity|]. split;[lia|]. split;[exact Site|].
       split;[exact Typed|]. split;[exact Apart|]. split;[exact TKey|]. split;[exact Width|].
       split.
       { exists fs. split;[reflexivity|]. split;[exact Factors|].
         split;[change (d <> a);lia|]. split;[exact FKey|]. split;[discriminate|].
         assert (Nonempty : fs <> []).
         { apply (NativeKernelLinearValueModel.read_monomial w sign t fs cf).
           rewrite PolyRead. now left. }
         destruct (every_nth _ _ _ _ _ (proj1 (proj2 (proj2 Poly)))
           (eq_refl : nth_error (fst poly) 0 = Some (fs,cf))) as (Size & Terms & _).
         split. { split;[exact Nonempty|]. split;[exact Size|]. split;[exact Terms|].
         exists L,L1. split;[reflexivity|].
         split;[exact Before1|]. split;[exact Later1|]. split;[exact Put|]. split;[exact Bound|].
         split;[exact Level1|]. exists term,n,f,key,d,M,cf,ms,v,F.
         split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
         split;[lia|]. exact (conj Apart (conj Ty (conj Width (conj Poly Below)))). }
         split.
         2: { split;[reflexivity|]. exists prefix,F,M,term,n,f,key,d,cf,ms,v,t.
              split;[reflexivity|]. split;[reflexivity|]. split;[lia|]. split;[exact Frame|]. split;[|exact Continue].
              exact (NativeUnrTableVariableLayout.assignment_root _ _ _ _ _ Put). }
         split.
         - exact Declared.
         - exists (prefix ++ events ++ trail),call,armed,site,rho,own,out,M,d,term,n,f,key,F,cf,ms,v,ds,limits,G,t.
           split;[rewrite Cut,Parts,Suffix,!length_app;lia|]. split;[exact Reach|]. split;[exact Entry|].
           split;[exact Done|]. split;[exact Active|]. split;[exact Read|]. split;[exact Apart|].
           split;[exact Width|]. split;[exact Nonempty|]. split;[exact Poly|]. split;[reflexivity|].
           split;[reflexivity|]. split;[lia|]. split;[lia|]. split;[exact Below|]. split;[exact Valid|].
           split;[exact Key|]. split;[exact Ty|].
           intro cl. split.
           2: { exists prefix,M,(w,sign,t). split;[exact Frame|]. split;[now exists cl|exact Continue]. }
           split.
           2: { exists t. split;[exact PolyRead|]. split;[exact Valid|].
                assert (Diff : key <> a).
                { intro Same. subst key.
                  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as [fields Get].
                  rewrite Key in Get. discriminate. }
                unfold fetch. rewrite NativeCxxHeapLogic.lookup_update_other by exact Diff. exact Key. }
           split.
           + exact (NativeUnrTableFreshTerms.normalized_slot_kept _ _ _ _ _ _ _ _ _ Model Norm (proj2 Valid) cl).
           + exact (value_frame_moved _ _ _ _ _ Frame (ex_intro _ cl eq_refl)). }
       rewrite length_app.
       refine (client_reads _ _ _ _ _ _ _ _ Reach AtCall Way _).
       rewrite length_app. exact (client_reads _ _ _ _ _ _ _ _ Beg Here
         (walks_together _ _ _ Walk _ _ More) (Reads _ F M _ Continue)).
Qed.
Theorem polynomial_result_with : forall (before after_read : lookup_invariant) i init es z a dest own ret K N size ty r St accept,
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  miss_under before i init es z a own ret K N size ty r St accept ->
  (forall pre later F M u, before pre F M u -> only_reads i init pre later -> after_read later F M u) ->
  returned_read i init es z a own ret K N size accept \/
  (expression_from after_read i init es z a ty r St
     (fun who n F M => who = own /\ return_lookup (actual i) n F M ret K N accept /\ value_frame a n F M) /\
   (forall prefix_rows, r = Nat.pred fuel_bound -> St = (NativeUnrTableFreshTerms.constraints_only prefix_rows) -> root ty <> a -> (forall pre F M u, before pre F M u -> reads_from i init a (List.length pre)) ->
    initial_links a ->
    (literal_request prefix_rows i init es z a \/ factor_request prefix_rows i init es z a) \/
    returned_read i init es z a own ret K N size accept)).
Proof.
  intros * Ow Fit Call Miss Track.
  destruct (polynomial_result_from _ _ i init es z a dest own ret K N size ty r St accept Ow Fit Call Miss Track)
    as [Done|[Reading Next]];[now left|right;split;[exact Reading|]].
  intros cs Level Start Apart Reads Links. destruct (Next cs Level Start Apart Reads Links) as [[Literal|Factor]|Exit].
  - left;left. exact (literal_from_request _ _ _ _ _ _ _ _ Literal).
  - left;right. exact (factor_from_request _ _ _ _ _ _ _ _ Factor).
  - now right.
Qed.

Theorem polynomial_result_for : forall i init es z a dest own ret K N size ty r St since accept,
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  miss_at_for i init es z a own ret K N size ty r St since accept ->
  returned_read i init es z a own ret K N size accept \/
  (expression_under i init es z a ty r St
     (fun who n F M => who = own /\ return_lookup (actual i) n F M ret K N accept /\ value_frame a n F M) /\
   (forall prefix_rows, r = Nat.pred fuel_bound -> St = (NativeUnrTableFreshTerms.constraints_only prefix_rows) -> root ty <> a -> reads_from i init a since ->
    initial_links a ->
    (literal_request prefix_rows i init es z a \/ factor_request prefix_rows i init es z a) \/
    returned_read i init es z a own ret K N size accept)).
Proof.
  intros * Ow Fit Call Miss.
  destruct (polynomial_result_with _ (fun _ _ _ _ => True) i init es z a dest own ret K N size ty r St accept Ow Fit Call Miss (fun _ _ _ _ _ _ _ => I))
    as [Done|[Read Next]];[now left|right]. split.
  - exact Read.
  - intros cs Level Start Apart Reads. apply (Next cs Level Start Apart).
    intros pre F M u Preserve. exact (Preserve Reads).
Qed.

Theorem polynomial_result : forall i init es z a dest own ret K N size ty r St since,
  owed i -> fit (environment i) -> calling (snd z) = Some dest ->
  miss_at i init es z a own ret K N size ty r St since ->
  rejected_read i init es z a own ret K N size \/
  (expression_started i init es z a ty r St /\
   (r = Nat.pred fuel_bound -> St = Linear.empty -> root ty <> a -> reads_from i init a since ->
    first_builder_call i init es z a ->
    (literal_request [] i init es z a \/ factor_request [] i init es z a) \/
    rejected_read i init es z a own ret K N size)).
Proof.
  intros * Ow Fit Call Miss.
  destruct (polynomial_result_for i init es z a dest own (fun v => Leave (ret (CReturn v))) K N size ty r St
    since rejected_system Ow Fit Call Miss) as [Exit|[Read Next]].
  - left. now apply system_read.
  - right. split.
    + destruct Read as (prefix & x & tail & tau & who & held & F & M & key & term & n & f & w & sign & t &
        ds & limits & G & d & Cut & Beg & Rest & Low & Time & Model & Valid & Key & Norm & Ty & Empty & _ & Run).
      exists prefix,x,tail,tau,who,held,F,M,key,term,n,f,w,sign,t,ds,limits,G,d.
      do 11 (split;[assumption|]). exact (conj (conj I I) Run).
    + intros Level Start Apart Reads First.
      destruct (Next [] Level Start Apart Reads (links_at_entry _ _ _ _ _ First)) as [Ready|Exit];[now left|right;now apply system_read].
Qed.
