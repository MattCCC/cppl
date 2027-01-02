From Stdlib Require Import List Bool Arith Lia ZArith Relations.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxLogic
  NativeCxxOperands NativeCxxHeapLogic NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping
  NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeKernelSelectorReplacement NativeKernelPathReplacement NativeKernelProjectionApart
  NativeUnrTarget NativeUnrMachine NativeUnrEntry NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferReview NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferDefinitions
  NativeUnrBufferBindings NativeUnrBufferStatements
  NativeUnrBufferOrigins NativeUnrBufferEmplace NativeUnrBufferUnwind NativeUnrBufferCountOrigin
  NativeUnrBufferGeneration NativeUnrBufferRecovery NativeUnrBufferRepairShape
  NativeUnrBufferStoreSites NativeUnrBufferPlacement NativeUnrBufferClosures.
From CppL Require NativeUnrBufferAgreement NativeUnrBufferUpdateEntry NativeUnrBufferUpdateScan
  NativeUnrBufferSelectorPointer.
From CppL Require Import NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrAdaptive NativeUnrKernelMembers NativeUnrBufferMachine NativeUnrBufferDamage NativeUnrBufferDirect
  NativeUnrBufferExchangeView NativeUnrBufferMoveView NativeUnrBufferWorld NativeUnrBufferActive
  NativeUnrTableMachine NativeUnrTableStored NativeUnrTableTree NativeUnrTableAgreement NativeUnrTableRouting NativeUnrTableOrigin.
From CppL Require NativeUnrContexts NativeUnrBufferSource NativeUnrTableTermRegions.
From CppL Require NativeUnrTableChecking NativeUnrTableRegionUpdate NativeUnrTableDonors NativeUnrTableSecured.
From CppL Require Import NativeUnrTableCacheOrigin.
From CppL Require Import NativeUnrTableCacheTag NativeUnrTableAlive.
From CppL Require NativeUnrTableBuilder NativeUnrTableStable.
From CppL Require Import NativeUnrTableChangedStep NativeUnrTableCopyReceipt
  NativeUnrTableReceivers NativeUnrTablePickedHost NativeUnrTableProjection NativeUnrTableStorage
  NativeUnrTablePicks NativeUnrTableInput NativeUnrTableOwnership NativeUnrTableReclamation.
From CppL Require NativeUnrOpaque NativeUnrTableBirth.
From CppL Require Import NativeUnrTableRevisit NativeUnrTableLastCache NativeUnrTableBufferFrame.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation path := NativeCxxValue.path.
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).

Lemma advance_allocation : forall i u z a v k, allocation i u a v k ->
  NativeUnrBufferOrigins.follows i u z -> allocation i z a v k.
Proof.
  intros * (G & sigma & K & s & Run & Addr & Walk) Tail.
  exists G,sigma,K,s. exact (conj Run (conj Addr (rt_trans _ _ _ _ _ Walk Tail))).
Qed.

Lemma builder_frames : forall i z a fs k,
  checking i -> owed i -> allocation i z a (VObj C_Builder fs) k ->
  builder_image (VObj C_Builder fs) ->
  @in_frames (watched a) (checking_cache a) (snd (snd z)).
Proof.
  intros i z a fs k Check Ow (G & sigma & K & s & BeginAt & <- & Walk) Image.
  set (v := VObj C_Builder fs) in *.
  set (u := (ghosted G (Running (Begin v k) K s),
    (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)))) in *.
  assert (Start : prefix_at i u).
  { exact (LedNext i _ _ (reply_at (environment i) 0) (BeginCell v)
      (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)) BeginAt eq_refl). }
  assert (Birth : allocation i u (next s) v k).
  { exists G,sigma,K,s. exact (conj BeginAt (conj eq_refl (rt_refl _ _ _))). }
  assert (Before : forall y, NativeUnrBufferOrigins.follows i u y ->
      before_loss i (field (next s) F_values_) cache_tag u y).
  { intros y Path. assert (Build : forall x w, NativeUnrBufferOrigins.follows i x w ->
        allocation i x (next s) v k -> before_loss i (field (next s) F_values_) cache_tag x w).
    { intros x w Tail. induction Tail as [x w One|x|x y' w First IH _ Rest];intro Born.
      - apply rt_step. split;[exact One|].
        destruct (holds_at (field (next s) F_values_) cache_tag x) eqn:Ok;[reflexivity|].
        exfalso. exact (proj2 (cache_loss i x _ fs k Check Ow Born Ok) Image).
      - apply rt_refl.
      - exact (rt_trans _ _ _ _ _ (IH Born) (Rest (advance_allocation _ _ _ _ _ _ Born First))). }
    exact (Build _ _ Path Birth). }
  refine (preceding_frames _ _ _ _ Check Ow (Before _ Walk) Start (Nat.lt_succ_diag_r (next s)) _).
  assert (Edge : advances i (G,(sigma,Running (Begin v k) K s)) u).
  { split;[reflexivity|]. exists (reply_at (environment i) 0),(BeginCell v). reflexivity. }
  refine (cache_frame_step _ _ _ _ Edge
    (future_frames _ _ _ _ Check Ow BeginAt (Nat.le_refl (next s))) (or_introl (Nat.le_refl _)) _).
  intros w h J t Eq [_ Apart]. injection Eq as <- <- <- <-.
  exact (False_rect _ (Apart fs eq_refl)).
Qed.

Definition object_test (test : sym -> bool) v :=
  match v with VObj c _ => test c | _ => true end.

Lemma whole_object : forall a K s p w k,
  @in_frames (watched a) (checking_cache a) (Running (Write true p w k) K s) ->
  root p = a -> path p = [] -> forall c fs, w <> VObj c fs.
Proof.
  intros * (_ & _ & fresh & Code & _ & _ & Read & _) Root Whole c fs ->.
  assert (Away : subscript_place p -> False).
  { intros (pre & st & Eq & _). rewrite Whole in Eq. symmetry in Eq.
    apply app_eq_nil in Eq as [_ Bad]. discriminate. }
  destruct Code as [[Site _]|(q & x & r & Seen & Flag & Index & Ret & _)].
  - remember true as b eqn:Flag in Site.
    remember (VObj c fs) as v eqn:Value in Site.
    destruct Site as [p w TypeOf Tag|p f w Born Key Init|b p old w Seen Op [_ Assigned]|q x Seen Index].
    + subst w. exact (@store_rest (watched a) _ _ _ TypeOf).
    + discriminate.
    + subst w. exact (proj1 (Assigned Flag I) Whole Root).
    + exact (Away (proj1 (Index eq_refl))).
  - exact (Away (proj1 (Index eq_refl))).
Qed.

Lemma inner_object : forall test st tail v w u,
  path_set (st :: tail) w v = Some u -> object_test test v = object_test test u.
Proof.
  intros * Put. apply path_write_parts in Put as (old & y & Read & Sub & Write).
  destruct st,v;try discriminate Read;try discriminate Write.
  1: { cbn [step_set] in Write. destruct (field_set _ _ _);[injection Write as <-;reflexivity|discriminate]. }
  1: { cbn [step_set] in Write. destruct (Nat.eqb _ _);[injection Write as <-;reflexivity|discriminate]. }
  1: { cbn [step_set] in Write. destruct (list_set _ _ _);[injection Write as <-;reflexivity|discriminate]. }
  1-4: first [destruct o | destruct good];try discriminate Read;injection Write as <-;reflexivity.
  apply row_replacement in Write as (? & ? & ? & ? & ? & ? & _ & -> & _). reflexivity.
Qed.

Lemma object_store : forall i G sigma K s b p w k M test,
  owed i -> led i G (sigma,Running (Write b p w k) K s) ->
  @in_frames (watched (root p)) (checking_cache (root p)) (Running (Write b p w k) K s) ->
  assign b (memory s) p w = Some M ->
  qualifies (object_test test) (fetch (memory s) (at_cell (root p))) = true ->
  qualifies (object_test test) (fetch M (at_cell (root p))) = true.
Proof.
  intros * Ow Run Seen Put Before. unfold assign in Put.
  destruct (lookup (root p) (memory s)) as [old|] eqn:Read;[|discriminate].
  destruct (current _ _) eqn:Cur;[|discriminate].
  destruct (path_set _ _ _) as [u|] eqn:SetAt;[|discriminate]. injection Put as <-.
  unfold fetch in Before |- *. cbn [root at_cell] in Before |- *.
  rewrite Read in Before. rewrite (lookup_update_same _ _ _ _ Read).
  change (object_test test u = true).
  change (object_test test (contents old) = true) in Before.
  destruct (path p) as [|st tail] eqn:Route.
  2: { now rewrite <- (inner_object test _ _ _ _ _ SetAt). }
  injection SetAt as <-.
  destruct b.
  - pose proof (whole_object _ _ _ _ _ _ Seen eq_refl Route) as Bad.
    destruct w;try reflexivity. exfalso. exact (Bad _ _ eq_refl).
  - destruct (whole_store _ _ _ _ _ _ _ _ _ Ow Run Route)
      as [[Bad _]|(v & Get & Op)];[discriminate|].
    unfold fetch in Get. rewrite Read,Cur,Route in Get. injection Get as <-.
    destruct (nonstructural _ _ Op) as [[Leaf _]|[_ ->]].
    + destruct w;try reflexivity;discriminate Leaf.
    + destruct (contents old);try reflexivity. cbn [moved_from].
      destruct (Pos.eqb _ _);[exact Before|reflexivity].
Qed.

Theorem object_suffix : forall i a start z fs k test, checking i -> owed i ->
  prefix_at i start -> a < O.bound (world_at start) -> NativeUnrBufferOrigins.follows i start z ->
  allocation i start a (VObj C_Builder fs) k -> builder_image (VObj C_Builder fs) ->
  holds_at (at_cell a) (object_test test) start = true ->
  holds_at (at_cell a) (object_test test) z = true.
Proof.
  intros * Check Ow Run Bound Walk Born Image Good.
  destruct (holds_at (at_cell a) (object_test test) z) eqn:Final;[reflexivity|].
  destruct (first_loss _ (advances i) (holds_at (at_cell a) (object_test test)) _ _ Walk Good Final)
    as (u & v & Prefix & Before & Edge & After & Rest).
  pose proof (followed_before _ _ _ _ _ Prefix) as To.
  destruct (suffix_later _ _ _ Check Ow To Run) as [Now Later].
  pose proof (Nat.lt_le_trans _ _ _ Bound (O.later_bound _ _ Later)) as Below.
  pose proof (builder_frames _ _ _ _ _ Check Ow
      (advance_allocation _ _ _ _ _ _ Born To) Image) as Seen.
  destruct (projection_changed i (at_cell a) (object_test test) _ _ Check Ow Now Below Edge Before After)
    as (G & sigma & b & p & w & h & J & s & M & -> & -> & Root & Put).
  change (root p = a) in Root. subst a. rewrite <- After.
  exact (object_store _ _ _ _ _ _ _ _ _ _ test Ow Now Seen Put Before).
Qed.

Lemma builder_object : forall i z a fs k, checking i -> owed i ->
  allocation i z a (VObj C_Builder fs) k -> builder_image (VObj C_Builder fs) ->
  holds_at (at_cell a) (object_test (Pos.eqb C_Builder)) z = true.
Proof.
  intros * Check Ow (G & sigma & K & s & BeginAt & <- & Walk) Image.
  set (v := VObj C_Builder fs) in *.
  set (u := (ghosted G (Running (Begin v k) K s),
    (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)))) in *.
  assert (Start : prefix_at i u).
  { exact (LedNext i _ _ (reply_at (environment i) 0) (BeginCell v)
      (sigma,Running (k (at_cell (next s))) (Automatic (next s)::K) (born v s)) BeginAt eq_refl). }
  refine (object_suffix i (next s) u z fs k _ Check Ow Start (Nat.lt_succ_diag_r _)
    Walk _ Image _).
  - exists G,sigma,K,s. exact (conj BeginAt (conj eq_refl (rt_refl _ _ _))).
  - change (qualifies (object_test (Pos.eqb C_Builder))
      (fetch (memory (born v s)) (at_cell (next s))) = true).
    unfold fetch. cbn [born memory at_cell root lookup]. now rewrite Nat.eqb_refl.
Qed.

Lemma field_visible : forall M a f v, fetch M (field a f) = Some v ->
  exists c fs, fetch M (at_cell a) = Some (VObj c fs).
Proof.
  intros * Get. unfold fetch in *. change (root (field a f)) with a in Get.
  change (root (at_cell a)) with a.
  destruct (lookup a M) as [[g base]|];[|discriminate].
  change (path_get [PField f] base = Some v) in Get.
  destruct base;try discriminate Get. eexists _,_. reflexivity.
Qed.

Lemma whole_lost : forall i G sigma K s b p w h N fs k a,
  let d := (sigma,Running (Write b p w h) K s) in
  checking i -> owed i -> led i G d ->
  allocation i (G,d) a (VObj C_Builder fs) k -> builder_image (VObj C_Builder fs) ->
  assign b (memory s) p w = Some N -> root p = a -> path p = [] ->
  qualifies (object_test (fun _ => false)) (fetch N (at_cell a)) = true.
Proof.
  intros * Check Ow Run Born Image Put Root Whole.
  pose proof (builder_frames _ _ _ _ _ Check Ow Born Image) as Seen.
  pose proof (builder_object _ _ _ _ _ Check Ow Born Image) as Old.
  change (qualifies (object_test (Pos.eqb C_Builder)) (fetch (memory s) (at_cell a)) = true) in Old.
  unfold assign in Put. rewrite Root,Whole in Put.
  unfold fetch in Old |- *. cbn [root at_cell] in Old |- *.
  destruct (lookup a (memory s)) as [[g x]|] eqn:Read;[|discriminate].
  destruct (current _ _) eqn:Cur;[|discriminate]. injection Put as <-.
  rewrite (lookup_update_same _ _ _ _ Read). change (object_test (fun _ => false) w = true).
  change (object_test (Pos.eqb C_Builder) x = true) in Old.
  destruct b.
  - pose proof (whole_object a K s p w h Seen Root Whole) as No.
    destruct w;try reflexivity. exfalso. exact (No _ _ eq_refl).
  - destruct (whole_store i G sigma K s false p w h Ow Run Whole)
      as [[Bad _]|(v & Get & Op)];[discriminate|].
    unfold fetch in Get. rewrite Root,Read,Cur,Whole in Get. injection Get as <-.
    destruct (nonstructural _ _ Op) as [[Leaf _]|[_ ->]].
    + destruct w;try reflexivity;discriminate Leaf.
    + cbn [contents]. destruct x;try reflexivity. cbn [object_test] in Old.
      apply Pos.eqb_eq in Old. subst. reflexivity.
Qed.

Lemma after_whole : forall i G sigma K s b p w h N fs k a z H f t v,
  let d := (sigma,Running (Write b p w h) K s) in
  checking i -> owed i -> led i G d ->
  allocation i (G,d) a (VObj C_Builder fs) k -> builder_image (VObj C_Builder fs) ->
  assign b (memory s) p w = Some N -> root p = a -> path p = [] ->
  NativeUnrBufferOrigins.follows i (G,(sigma,Running h K (State N (next s)))) (H,z) ->
  O.store_of (snd z) = Some t -> fetch (memory t) (field a f) = Some v -> False.
Proof.
  intros * Check Ow Run Born Image Put Root Whole Walk End Read.
  set (after := (sigma,Running h K (State N (next s)))) in *.
  pose proof (whole_lost _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Run Born Image Put Root Whole) as Gone.
  pose proof (written_address _ _ _ _ _ _ _ _ _ Check Ow Run) as [Below _].
  assert (Step : advances i (G,d) (G,after)).
  { split;[reflexivity|]. exists (reply_at (environment i) 0),(ChangeCell b p w).
    unfold stepping,pace,d,after. cbn [snd fst NativeUnrMachine.step NativeUnrMachine.perform rest_of].
    now rewrite Put. }
  destruct (suffix_later _ _ _ Check Ow (rt_step _ _ _ _ Step) Run) as [Now _].
  rewrite Root in Below.
  pose proof (object_suffix i a _ _ fs k (fun _ => false) Check Ow Now Below Walk
    (advance_allocation _ _ _ _ _ _ Born (rt_step _ _ _ _ Step)) Image Gone) as Final.
  destruct (field_visible _ _ _ _ Read) as (c & fields & Get).
  unfold holds_at in Final. cbn [snd] in Final. rewrite End,Get in Final. discriminate.
Qed.

Lemma single_view : forall i v d d',
  snd v = 0 -> H.outside join (snd (snd (A.client_point (fst v)))) = true ->
  P.observes i v d -> B.observes i (A.client_point (fst v)) d' -> d = d'.
Proof.
  intros i [u [|num]] d d' Zero Out View Another;[|discriminate].
  change (if P.duration u then P.returning i u d else A.observes i u d) in View.
  assert (Seen : B.observes i (A.client_point u) d) by (destruct (P.duration u);exact (proj1 View)).
  cbn [fst] in Another,Out. destruct (A.client_point u) as [E [tau p]],d as [x c],d' as [y t].
  destruct Seen as (_ & _ & _ & [Time First] & _),Another as (_ & _ & _ & [Same Last] & _).
  cbn [fst snd] in Time,Same,First,Last,Out. subst x y.
  destruct p;try discriminate Out;inversion First;subst;inversion Last;subst;reflexivity.
Qed.

Lemma allocated_at_write : forall i sigma es z s a,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i sigma (List.length es) ->
  builder_lifetime i sigma es z s a ->
  forall prefix y tau K t b q w h,
  let d := (tau,Running (Write b q w h) K t) in
  runs (initial i sigma) prefix y -> List.length prefix <= List.length es ->
  snd (snd y) = 0 -> H.outside join (snd (snd (A.client_point (fst (snd y))))) = true ->
  B.observes i (A.client_point (fst (snd y))) d -> a < clock y ->
  exists H fs k, led i H d /\ allocation i (H,d) a (VObj C_Builder fs) k /\
    builder_image (VObj C_Builder fs).
Proof.
  intros * Ready Check Ow Fit Earlier Life prefix y tau1 K1 t1 b1 q1 w1 h1 d Run Size Zero Out View Less.
  destruct Life as (pre & R & old & b & site & c & notes & policy & m & E & tau &
    pc & pl & q & first & amount & k & K & own & h & e & t & w & post &
    r & b' & site' & u' & tau' & cmd & K' & own' & h' & Split & Prefix & Step & Tail & _ & _ & -> & _).
  set (v := NativeUnrTableBuilder.empty_builder pc pl q first amount) in *.
  set (u := (A.Point (b,AtClient site (E,(tau,H.PRunning (Begin v k) K own h))) c notes policy,m)) in *.
  set (x := ((R,old),u)) in *.
  assert (Len : List.length pre < List.length es)
    by (rewrite Split,length_app;cbn [List.length];lia).
  pose proof (proj1 (begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step)) as Started.
  assert (Is : NativeUnrTableCacheOrigin.declared_at (field (next (client h)) F_values_) u e).
  { exists b,site,E,tau,K,own,h. unfold v,NativeUnrTableBuilder.empty_builder,enc_builder in Started.
    eexists _,k. exact (conj eq_refl (conj eq_refl Started)). }
  pose proof (proj1 (declaration_clock _ _ _ Ready Ow Fit Earlier _ _ _ _ _ _ _ Prefix Len Step Is)) as Start.
  change (clock x = next (client h)) in Start.
  destruct (routed_order _ _ _ _ _ Prefix Run) as [Eq|[(j & mid & rest & Head & Path & Eq)|
    (j & mid & rest & Head & Path & Eq)]].
  - rewrite Eq in Start. lia.
  - assert (All : runs x (j::rest) y) by (econstructor;eassumption).
    destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i sigma)
      (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
      (P.first _ _ _ Ow Fit)) as (pi & before & Past & Seen & _).
    destruct (NativeUnrTableCacheOrigin.source_interval _ _ _ Ready Earlier _ _ _ All _ _ _ Prefix
      ltac:(rewrite Eq,length_app in Size;exact Size) Past Seen)
      as (theta & events & last & Prior & Interval & End).
    pose proof (single_view _ _ _ _ Zero Out End View) as Same. subst last.
    assert (Base : B.observes i (E,(tau,H.PRunning (Begin v k) K own h)) before).
    { unfold x,u in Seen. destruct m as [|m].
      - destruct Seen as [Obs [Same _]]. rewrite <- Same. exact Obs.
      - destruct (P.pending_tick _ _ _ _ (proj2 Seen)) as (l & Tick & _). discriminate Tick. }
    pose proof (proj1 Base) as Env. cbn [fst] in Env. subst E.
    pose proof (running_source i tau own h (Begin v k) K before Base) as Source. subst before.
    destruct Base as (_ & _ & _ & _ & G & BeginAt & _).
    destruct (interval_allocated i theta tau K (src own h) v k events d G BeginAt Interval
      ltac:(discriminate)) as (H & Born).
    destruct Born as (F & rho & J & st & Birth & Root & Walk).
    assert (First : prefix_at i (ghosted F (Running (Begin v k) J st),
      (rho,Running (k (at_cell (next st))) (Automatic (next st)::J) (born v st)))).
    { exact (LedNext i _ _ (reply_at (environment i) 0) (BeginCell v)
        (rho,Running (k (at_cell (next st))) (Automatic (next st)::J) (born v st)) Birth eq_refl). }
    rewrite Root in First.
    exists H. eexists. exists k. split;[exact (proj1 (suffix_later _ _ _ Check Ow Walk First))|]. split.
    + exists F,rho,J,st. exact (conj Birth (conj Root Walk)).
    + right. do 10 eexists. reflexivity.
  - assert (All : runs y (j::rest) x) by (econstructor;eassumption).
    pose proof (routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ All _ Run
      ltac:(rewrite Eq,length_app in Len;lia)). lia.
Qed.

Definition field_write i sigma n z a f :=
  exists prefix y e out post b site T rows,
    let p := A.client_point (fst (snd y)) in
    List.length prefix + S (List.length post) <= n /\
    runs (initial i sigma) prefix y /\ stepP y = Some (e,out) /\ runs out post z /\
    A.active (fst (snd y)) = (b,AtClient site p) /\
    changed_step i sigma T rows (field a f) y e out /\ snd (snd y) = 0 /\
    H.outside join (snd (snd p)) = true /\ direct_change i sigma p (field a f) T rows e.

Definition targeted i sigma n z a f :=
  exists prefix y e out post b site T rows,
    let p := A.client_point (fst (snd y)) in
    List.length prefix + S (List.length post) <= n /\
    runs (initial i sigma) prefix y /\ stepP y = Some (e,out) /\ runs out post z /\
    A.active (fst (snd y)) = (b,AtClient site p) /\ H.outside join (snd (snd p)) = true /\
    direct_change i sigma p (field a f) T rows e /\
    exists replace dest w tail, e = ChangeCell replace dest w /\
      path dest = PField f :: tail.

Lemma changed_path : forall i sigma es z s a f,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i sigma (List.length es) ->
  builder_lifetime i sigma es z s a ->
  forall prefix y e out post b site T rows,
    let p := A.client_point (fst (snd y)) in
    List.length prefix + S (List.length post) <= List.length es ->
    runs (initial i sigma) prefix y -> stepP y = Some (e,out) -> runs out post z ->
    A.active (fst (snd y)) = (b,AtClient site p) ->
    changed_step i sigma T rows (field a f) y e out -> snd (snd y) = 0 ->
    H.outside join (snd (snd p)) = true -> direct_change i sigma p (field a f) T rows e ->
    forall g v, fetch (memory s) (field a g) = Some v ->
    exists replace dest w tail, e = ChangeCell replace dest w /\ path dest = PField f :: tail.
Proof.
  intros * Ready Check Ow Fit Earlier Life prefix y e out post b site T rows.
  cbv zeta. intros Size Run Step End Here Change Zero Outside Direct g v Read.
  destruct Change as (pi & d & events & last & t & gen & t' & Past & View & _ & NE & Follow & Final & _ & _ & Low & _).
  destruct Direct as (rho & F & tau & K & u & flag & q & w & k & N & j &
    Event & _ & _ & Base & Map & Put & Lost & Root & Hit).
  pose proof (single_view _ _ _ _ Zero Outside View Base) as Same. subst d.
  change (a < count (tau,Running (Write flag q w k) K u)) in Low.
  rewrite (P.on_time _ _ _ View) in Low.
  change (NativeKernelProjectionApart.divergent (path q) [PField f] = false) in Hit.
  destruct (path q) as [|st tail] eqn:Path.
  2: { cbn [NativeKernelProjectionApart.divergent] in Hit.
       destruct (step_same _ _) eqn:First;[|discriminate].
       apply step_same_iff in First. subst st.
       exists flag,q,w,tail. exact (conj Event Path). }
  exfalso.
  destruct (allocated_at_write _ _ _ _ _ _ Ready Check Ow Fit Earlier Life
    _ _ _ _ _ _ _ _ _ Run ltac:(lia) Zero Outside Base Low) as (G & fs & start & Lead & Born & Image).
  destruct (continued _ _ _ _ _ _ _ Ready Past Follow) as [_ [choice Now]].
  destruct (NativeUnrTableCacheOrigin.source_interval _ _ _ Ready Earlier _ _ _ End _ _ _
    (one_more _ _ _ _ _ Run Step) ltac:(rewrite length_app;cbn [List.length];lia) Now Final)
    as (theta & rest & finish & _ & Suffix & Finish).
  destruct (proj1 (proj2 (builder_field _ _ _ _ _ _ Ready Ow Fit Earlier Life)) _ Finish) as [Store _].
  inversion Follow as [|x ev after xs zz One Tail];subst;[contradiction|].
  unfold on,stepping,pace in One.
  cbn [snd fst NativeUnrMachine.step NativeUnrMachine.perform rest_of] in One.
  rewrite Put in One. injection One as <- <-.
  destruct (course_follows _ _ _ _ _ Tail G) as (H & Before).
  destruct (course_follows _ _ _ _ _ Suffix H) as (J & After).
  exact (after_whole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Check Ow Lead Born Image Put (eq_sym Root)
    Path (rt_trans _ _ _ _ _ Before After) Store Read).
Qed.

Lemma changed_field : forall i sigma es z s a f,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i sigma (List.length es) ->
  builder_lifetime i sigma es z s a -> field_write i sigma (List.length es) z a f ->
  forall g v, fetch (memory s) (field a g) = Some v ->
  targeted i sigma (List.length es) z a f.
Proof.
  intros * Ready Check Ow Fit Earlier Life
    (prefix & y & e & out & post & b & site & T & rows & Size & Run & Step & End & Here & Change &
     Zero & Outside & Direct) g v Read.
  exists prefix,y,e,out,post,b,site,T,rows.
  split;[exact Size|]. split;[exact Run|]. split;[exact Step|]. split;[exact End|].
  split;[exact Here|]. split;[exact Outside|]. split;[exact Direct|].
  exact (changed_path i sigma es z s a f Ready Check Ow Fit Earlier Life
    prefix y e out post b site T rows Size Run Step End Here Change Zero Outside Direct g v Read).
Qed.

Local Abbreviation on_client y p :=
  (exists site, snd (A.active (fst (snd y))) = AtClient site p).

Lemma client_match : forall x es z, runs x es z -> forall p,
  on_client x p -> at_table p = false ->
  forall dest, calling (snd z) = Some dest ->
  exists e y q tail, es = e :: tail /\ stepP x = Some (e,y) /\
    runs y tail z /\ on_client y q /\ B.stepP p = Some (e,q).
Proof.
  intros * Run p [site At] Outside dest End.
  inversion Run as [|u e y tail t Step Rest];subst.
  - destruct z as [r [[ [b st] c notes policy] n]]. cbn [snd fst A.active] in At. subst st.
    destruct n;[cbn [snd calling] in End;rewrite Outside in End|];discriminate.
  - destruct x as [r [[[b st] c notes policy] n]],y as [t' w]. cbn [snd fst A.active] in At. subst st.
    destruct (picked _ _ _ _ _ Step) as (a & Pick & Next).
    assert (Off : calling (A.Point (b,AtClient site p) c notes policy,n) = None).
    { destruct n;[cbn [calling];now rewrite Outside|reflexivity]. }
    unfold select in Pick. rewrite Off in Pick. injection Pick as <-.
    destruct (A.active (fst w)) as [b0 st0] eqn:Out.
    pose proof (loan_transition _ _ _ Next) as Took. rewrite Out in Took.
    destruct (A.outside_move _ _ _ _ _ _ Outside Took)
      as (s & q & Eq & Move).
    exists e,(t',w),q,tail. split;[reflexivity|]. split;[exact Step|]. split;[exact Rest|].
    split;[exists s;change (snd (A.active (fst w)) = AtClient s q);rewrite Out;exact Eq|exact Move].
Qed.

Lemma to_next_call : forall p fs q,
  walk B.point event non_table_step p fs q ->
  forall x es z dest, runs x es z -> on_client x p -> calling (snd z) = Some dest ->
  exists mid rest, es = fs ++ rest /\ runs x fs mid /\ runs mid rest z /\ on_client mid q.
Proof.
  intros p fs q Walk. induction Walk as [p|p e y fs q One _ IH];intros x es z dest Run Start Finish.
  - exists x,es. split;[reflexivity|]. split;[constructor|now split].
  - destruct (non_table_step_exact _ _ _ One) as [Off Step].
    destruct (client_match _ _ _ Run _ Start Off _ Finish)
      as (ev & u & t & tail & -> & Move & Next & At & Actual).
    rewrite Step in Actual. injection Actual as <- <-.
    destruct (IH _ _ _ _ Next At Finish) as (mid & rest & -> & Prefix & Suffix & Here).
    exists mid,rest. split;[reflexivity|]. split;[econstructor;eassumption|now split].
Qed.

Definition declaration_path i sigma es z s a :=
  exists prefix r b site choice tau own h k ret K pc pl ps goal facts kind current
      q first amount fc fl post r' b' site' u' tau' cmd K' own' h',
    let run := NativeUnrTableBuilder.declaring_builder pc pl ps goal facts kind current k ret in
    let x := at_host i tau own h run K in
    let y := (r,(A.Point (b,AtClient site x) x [] choice,0)) in
    let M := memory (src own h) in
    let dest := at_host i tau' own' h' cmd K' in
    es = prefix ++ post /\ runs (initial i sigma) prefix y /\ runs y post z /\
    fetch M pc = Some (VObj C_Context fc) /\ fetch M ps = Some (VSpan q first amount) /\
    fetch M pl = Some (VObj C_CoreLimits fl) /\ a = S (S (S (S (next (src own h))))) /\
    z = (r',(A.Point (b',AtClient site' dest) dest [] u',0)) /\ at_table dest = true /\
    s = src own' h'.

Definition declared_before i sigma es z s a :=
  declaration_path i sigma es z s a /\ In a (map fst (memory s)).

Lemma lifetime_at_call : forall i sigma es z s a,
  ready i -> owed i -> fit (environment i) -> earlier i sigma (List.length es) ->
  declared_before i sigma es z s a -> builder_lifetime i sigma es z s a.
Proof.
  intros * Ready Ow Fit Earlier
    [(prefix & r & b & site & choice & tau & own & h & k & ret & K & pc & pl & ps & goal & facts &
    kind & current & q & first & amount & fc & fl & post & r' & b' & site' & u' & tau' & cmd & K' &
    own' & h' & Split & Prefix & Run & Context & Span & Limits & Addr & End & Table & State) Live].
  set (run := NativeUnrTableBuilder.declaring_builder pc pl ps goal facts kind current k ret) in *.
  set (x := at_host i tau own h run K) in *.
  set (y := (r,(A.Point (b,AtClient site x) x [] choice,0))) in *.
  set (dest := at_host i tau' own' h' cmd K') in *.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) ltac:(rewrite Split,length_app;cbn [List.length];lia) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  assert (Seen : B.observes i x d) by exact (proj1 View).
  pose proof (running_source i tau own h run K d Seen) as Same. subst d.
  assert (Shown : B.client_at i x (tau,Running run K (src own h))).
  { destruct Seen as (_ & _ & _ & Base & Tracked). exact (conj Base (conj Tracked I)). }
  set (v := NativeUnrTableBuilder.empty_builder pc pl q first amount).
  set (before := NativeUnrTableBuilder.builder_live pc pl ps goal facts k ret).
  destruct (NativeUnrTableBirth.builder_birth i tau own h k ret K (memory (src own h)) (next (src own h))
    pc pl ps goal facts kind current q first amount fc fl Shown Context Span Limits)
    as (events & saved & _ & Walk & Prior & One & _).
  set (last := at_host i tau own saved (Begin v before) K) in *.
  destruct (to_next_call _ _ _ Walk _ _ _ _ Run (ex_intro _ site eq_refl) Call)
    as (mid & rest & Parts & Start & Path & Here).
  destruct (client_match _ _ _ Path _ Here (proj1 (non_table_step_exact _ _ _ One)) _ Call)
    as (e & [t w] & back & tail & More & Move & Suffix & _).
  assert (Root : a = next (client saved)).
  { rewrite Addr. destruct Prior as ([_ Base] & _). cbn [snd] in Base. inversion Base. symmetry. assumption. }
  destruct Here as [atSite At]. destruct mid as [[R pending] [[[arm st] c notes policy] m]].
  cbn [snd fst A.active] in At. subst st.
  exists (prefix ++ events),R,pending,arm,atSite,c,notes,policy,m,(actual i),tau,pc,pl,q,first,amount,
    before,K,own,saved,e,t,w,tail,r',b',site',u',tau',cmd,K',own',h'.
  split;[now rewrite Split,Parts,More,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Prefix Start)|].
  exact (conj Move (conj Suffix (conj End (conj State (conj Root Live))))).
Qed.

Definition builder_origin i sigma es z s a :=
  builder_lifetime i sigma es z s a \/ declared_before i sigma es z s a.

Lemma builder_alive : forall i sigma es z s a,
  ready i -> owed i -> fit (environment i) -> earlier i sigma (List.length es) ->
  builder_origin i sigma es z s a -> builder_lifetime i sigma es z s a.
Proof.
  intros * Ready Ow Fit Earlier [Life|Start];[exact Life|].
  exact (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier Start).
Qed.

(* A later field read excludes loss of the whole object. Only writes
   through this particular field, outside both members, remain. *)
Definition protected_at i sigma (es : list event) z s a f :=
  ~ field_write i sigma (List.length es) z a f \/
  (checking i /\ (exists g v, fetch (memory s) (field a g) = Some v) /\
   ~ targeted i sigma (List.length es) z a f).

Lemma preserved_field : forall i sigma es z s a f,
  ready i -> owed i -> fit (environment i) -> earlier i sigma (List.length es) ->
  builder_lifetime i sigma es z s a -> protected_at i sigma es z s a f ->
  ~ field_write i sigma (List.length es) z a f.
Proof.
  intros * Ready Ow Fit Earlier Life [Safe|[Check [(g & v & Read) Safe]]];[exact Safe|].
  intro Change. exact (Safe (changed_field _ _ _ _ _ _ _ Ready Check Ow Fit Earlier Life Change _ _ Read)).
Qed.

Definition builder_cache i sigma n R s a :=
  cache_contents i sigma n R s a \/
  exists es z, List.length es = n /\ fst (fst z) = R /\
    builder_origin i sigma es z s a /\ protected_at i sigma es z s a F_values_.

Lemma cache_from_builder : NativeUnrTableSecured.empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s a, builder_cache i sigma n R s a -> cache_history i sigma n R s a.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s a [History|(es & z & <- & <- & Builder & Safe)].
  - exact (cache_from_contents Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ History).
  - apply (builder_alive _ _ _ _ _ _ Ready Ow Fit Earlier) in Builder.
    assert (Path : runs (initial i sigma) es z).
    { destruct Builder as (pre & R & old & b & site & c & notes & policy & m & E & tau &
        pc & pl & q & first & amount & k & K & own & h & e & t & w & post &
        r & b' & site' & u' & tau' & cmd & K' & own' & h' & -> & Prefix & Step & Tail & _).
      eapply routed_join;[exact Prefix|]. econstructor;eassumption. }
    destruct (cache_at_builder Empty _ _ Ready Ow Fit _ _ _ _ Path Earlier Inputs Builder)
      as [History|(pre & r & v & e & t & w & post & q & rows & Split & Prefix & Step &
        Tail & _ & _ & _ & _ & Lost & _ )];[exact History|].
    exfalso. apply (preserved_field _ _ _ _ _ _ _ Ready Ow Fit Earlier Builder Safe).
    destruct Lost as (before & y & j & out & rest & Parts & Walk & Change & Client & RunOut &
      b & start & pi & d & back & Here & _).
    pose proof (routed_join _ _ _ _ _ (one_more _ _ _ _ _ Prefix Step) Walk) as Head.
    exists ((pre ++ [e]) ++ before),y,j,out,rest,b,start,T_values,rows.
    assert (Size : List.length ((pre ++ [e]) ++ before) + S (List.length rest) <= List.length es).
    { rewrite Split,Parts. repeat rewrite length_app. cbn [List.length]. rewrite length_app. cbn [List.length]. lia. }
    split;[exact Size|]. split;[exact Head|]. split.
    + destruct Change as (? & ? & ? & ? & ? & ? & ? & _ & _ & One & _). exact One.
    + split;[exact RunOut|]. split;[exact Here|]. split;[exact Change|]. split.
      * destruct Client as (? & ? & ? & _ & _ & _ & _ & Zero & _). exact Zero.
      * exact (client_assignment i sigma (List.length es) Ready Ow Fit Earlier
          ((pre ++ [e]) ++ before) y j out a F_values_ T_values rows
          ltac:(exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Size)) Head Change Client b start Here).
Qed.

(* A valid write to a field must be later than a prefix whose clock
   has not yet reached the object. Only the suffix needs inspection. *)
Definition untouched_since i sigma n z a f :=
  exists first x rest, List.length first + List.length rest = n /\
    runs (initial i sigma) first x /\ runs x rest z /\ clock x <= a /\
    existsb (NativeUnrTableBuilder.affects (field a f)) rest = false.

Lemma earlier_event : forall x es y, runs x es y ->
  forall fs z e w, runs x fs z -> List.length es < List.length fs ->
  stepP y = Some (e,w) -> In e fs.
Proof.
  intros * Run. induction Run as [x|x j v es y First Tail IH];
    intros fs z e w Other Short Step;inversion Other;subst;try (cbn [List.length] in Short;lia).
  - match goal with H : stepP _ = _ |- _ => rewrite Step in H; injection H as <- _ end. now left.
  - match goal with H : stepP _ = _ |- _ => rewrite First in H; injection H as <- <- end.
    right. eapply IH;[eassumption|cbn [List.length] in Short;lia|exact Step].
Qed.

Theorem untouched_field : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> forall z a f, untouched_since i sigma n z a f ->
  ~ field_write i sigma n z a f.
Proof.
  intros * Ready Ow Fit Earlier z a f (first & x & rest & Len & Start & Path & Time & No)
    (pre & y & e & out & post & b & site & T & rows & Size & Prefix & Step & End & Here &
     (pi & d & events & last & t & gen & t' & Past & View & _ & _ & _ & _ & _ & _ & Low & _) &
     Zero & Outside & rho & G & tau & K & u & flag & q & w & k & N & j &
     Eq & _ & _ & _ & _ & _ & _ & Root & Same).
  change (a < count d) in Low. rewrite (P.on_time _ _ _ View) in Low. change (a < clock y) in Low.
  destruct (routed_order _ _ _ _ _ Start Prefix) as [->|[(i0 & v & fs & One & Run & Split)|
      (i0 & v & fs & One & Run & Split)]].
  - lia.
  - assert (Segment : runs x (i0::fs) y) by (econstructor;eassumption).
    assert (InRest : In e rest).
    { refine (earlier_event _ _ _ Segment _ _ _ _ Path _ Step).
      rewrite Split,length_app in Size. lia. }
    assert (Hit : existsb (NativeUnrTableBuilder.affects (field a f)) rest = true).
    { apply existsb_exists. exists e. split;[exact InRest|].
      rewrite Eq. cbn [NativeUnrTableBuilder.affects]. now rewrite Root,Nat.eqb_refl,Same. }
    congruence.
  - assert (Segment : runs y (i0::fs) x) by (econstructor;eassumption).
    pose proof (routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Segment _ Prefix
      ltac:(rewrite Split,length_app in Len;lia)). lia.
Qed.

(* The cache address can come from the declaration preceding the actual
   request. Its read (or the Builder invariant at insertion) supplies
   liveness. No saved cache contents are required in that case. *)
Definition cache_access i sigma n R s a :=
  builder_cache i sigma n R s a \/
  exists es z, List.length es = n /\ fst (fst z) = R /\
    declaration_path i sigma es z s a /\ untouched_since i sigma n z a F_values_.

Lemma cache_from_access : NativeUnrTableSecured.empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s a, cache_access i sigma n R s a -> In a (map fst (memory s)) ->
  cache_history i sigma n R s a.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s a Access Visible.
  apply (cache_from_builder Empty _ _ _ Ready Ow Fit Earlier Inputs).
  destruct Access as [Before|(es & z & <- & Same & Start & Guard)];[exact Before|].
  right. exists es,z. split;[reflexivity|]. split;[exact Same|]. split.
  - right. exact (conj Start Visible).
  - left. exact (untouched_field _ _ _ Ready Ow Fit Earlier _ _ _ Guard).
Qed.
