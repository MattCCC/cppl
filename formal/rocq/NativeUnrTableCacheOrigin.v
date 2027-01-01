From Stdlib Require Import List ZArith Arith Bool Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferJoin NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableCompared NativeUnrTableStorage
  NativeUnrTableRouting NativeUnrTableChecking NativeUnrTableAllocation NativeUnrTableDonors NativeUnrTableReceivers
  NativeUnrTableCopyReceipt NativeUnrTableHeaderFrame NativeUnrTableAddressPath NativeUnrTableAlive
  NativeUnrTableOwnership NativeUnrTableOrigin NativeUnrTableRegionUpdate NativeUnrTableSecured.
From CppL Require NativeUnrTableCacheRegions NativeUnrTableTermRegions
  NativeUnrBufferClosed NativeUnrBufferSource NativeUnrBufferDefinitions.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation field a := (NativeCxxValue.member (at_cell a) F_values_).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation path := NativeCxxValue.path.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation via i pi := (course drawing reply event count (stepping i) pi).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).

Lemma cache_born : forall R p q a v,
  same_place p (field (root p)) = true ->
  addresses (begin_cell R a v) p = Some q -> addresses R p = Some q \/
  (root p = a /\ q = S (S (next (space R))) /\ exists fs, v = VObj C_Builder fs).
Proof.
  intros * Cache Got. pose proof (place_paths _ _ Cache) as Path.
  change (path p = [PField F_values_]) in Path.
  unfold begin_cell,addresses in Got.
  destruct (expression (at_cell a) v) as [[l clear]|] eqn:Load.
  - left. destruct (expression_place _ _ _ _ Load) as (base & ->).
    assert (Apart : same_place (NativeCxxValue.member base F_terms) p = false).
    { destruct (same_place _ p) eqn:Eq;[|reflexivity].
      pose proof (eq_trans (place_paths _ _ Eq) Path) as Bad.
      change (path base ++ [PField F_terms] = [] ++ [PField F_values_]) in Bad.
      apply app_inj_tail in Bad. destruct Bad as [_ Bad]. discriminate. }
    unfold take_tree in Got. destruct (outgoing R);[|destruct clear];try exact Got;
      cbn [install place_tree headers find fst] in Got;now rewrite Apart in Got.
  - destruct v;try now left.
    + destruct (Pos.eqb _ _) eqn:Class;[|now left]. apply Pos.eqb_eq in Class. subst.
      cbn [builder headers find fst] in Got. unfold same_place in Got.
      cbn [root NativeCxxValue.member at_cell] in Got. rewrite Path in Got.
      destruct (a =? root p) eqn:A;[|left;unfold addresses,same_place;rewrite Path;exact Got]. apply Nat.eqb_eq in A.
      injection Got as <-. right. split;[now symmetry|]. split;[reflexivity|eexists;reflexivity].
    + destruct rows;[|now left]. cbn [install place_tree headers find fst] in Got.
      assert (Apart : same_place (at_cell a) p = false).
      { destruct (same_place _ p) eqn:Eq;[|reflexivity].
        pose proof (eq_trans (place_paths _ _ Eq) Path) as Bad. discriminate. }
      rewrite Apart in Got. now left.
Qed.

Lemma cache_event : forall R p q y e,
  same_place p (field (root p)) = true ->
  addresses (client_event R y e) p = Some q -> addresses R p = Some q \/
  (root p = B.clock y /\ q = S (S (next (space R))) /\ exists fs, e = BeginCell (VObj C_Builder fs)).
Proof.
  intros R p q [E [tau raw]] e Cache Got.
  assert (Safe : forall l, misses_terms p l).
  { intros l Eq middle Bad. rewrite (place_paths _ _ Cache) in Bad.
    change ([] ++ [PField F_values_] = path l ++ middle ++ [PField F_terms]) in Bad.
    rewrite app_assoc in Bad. apply app_inj_tail in Bad. destruct Bad as [_ Bad]. discriminate. }
  unfold client_event in Got. cbn [snd] in Got.
  destruct raw;try (now left);destruct e;try now left.
  all: try match type of Got with context [begin_cell _ _ _] =>
    destruct (cache_born _ _ _ _ _ Cache Got) as [Old|(Root & Slot & fs & ->)];
    [now left|right;split;[exact Root|];split;[exact Slot|now exists fs]] end.
  all: try match type of Got with context [end_cell _ ?a] =>
    destruct (Nat.eq_dec (root p) a) as [Same|Other];
      [rewrite (ends_at _ _ _ Same) in Got;discriminate|rewrite (end_spares _ _ _ Other) in Got;now left] end.
  all: destruct b;
    try (now left);rewrite moved_spares in Got by apply Safe;now left.
Qed.

Lemma begin_step : forall y t val,
  B.stepP y = Some (BeginCell val,t) ->
  match snd (snd y) with
  | H.PRunning c _ _ _ => exists k, c = Begin val k
  | H.PUnwound _ _ _ _ => False
  | _ => True end.
Proof.
  intros [E [tau raw]] t fs Move. cbn [snd].
  unfold B.stepP,B.advance,H.ppace in Move. cbn [fst snd] in Move.
  destruct (H.pstep _ _ _ _ _ _ _) as [[ev a]|] eqn:One;[|discriminate].
  injection Move as -> _. rename One into Step.
  destruct raw as [c K own h|e K own h| |];try exact I.
  - destruct c;cbn [H.pstep H.pperform] in Step;try discriminate;
      try (injection Step as -> _;eexists;reflexivity).
    all: repeat match type of Step with Some (match ?r with _ => _ end) = _ =>
      destruct r;try discriminate end.
  - destruct K as [|fr K];[discriminate|].
    destruct fr;cbn [H.pstep H.punwind] in Step;try discriminate;
      repeat match type of Step with Some (match ?r with _ => _ end) = _ =>
        destruct r;try discriminate end.
    all: destruct (storage_failure e);discriminate.
Qed.

Lemma builder_step : forall y t fs,
  B.stepP y = Some (BeginCell (VObj C_Builder fs),t) ->
  match snd (snd y) with
  | H.PRunning c _ _ _ => exists k, c = Begin (VObj C_Builder fs) k
  | H.PUnwound _ _ _ _ => False
  | _ => True end.
Proof. intros y t fs Step. exact (begin_step _ _ _ Step). Qed.

Local Abbreviation starting E tau K own h fs k :=
  ((E,(tau,H.PRunning (Begin (VObj C_Builder fs) k) K own h)) : B.point).

Definition declared_at p (v : P.point) e :=
  exists b s E tau K own h fs k,
    A.active (fst v) = (b,AtClient s (starting E tau K own h fs k)) /\
    root p = next (client h) /\ e = BeginCell (VObj C_Builder fs).

Lemma cache_commit : forall R p q v e w,
  same_place p (field (root p)) = true ->
  P.stepP v = Some (e,w) ->
  addresses (commit R v e w) p = Some q -> addresses R p = Some q \/
  (q = S (S (next (space R))) /\ declared_at p v e).
Proof.
  intros R p q [[[b [t y|E waiting ctx st|s a]] c rs u] n] e
    [[[b' [t' y'|E' waiting' ctx' st'|s' z]] c' rs' u'] m] Cache Step Got;
    try (left;exact Got).
  destruct (off_table _ _ _ _ _ _ _ (loan_transition _ _ _ Step)) as [Off Move].
  assert (Use : addresses R p = Some q \/ addresses (client_event R a e) p = Some q).
  { destruct b;[|right;exact Got]. destruct e;try (right;exact Got).
    destruct b;[right|left];exact Got. }
  destruct Use as [Old|Seen];[now left|].
  destruct (cache_event _ _ _ _ _ Cache Seen) as [Old|(Root & Slot & fs & Eq)];[now left|].
  rewrite Eq in Move. pose proof (builder_step _ _ _ Move) as Began.
  destruct a as [E [tau [c0 K own h| | |]]];try (left;exact Seen);[|contradiction].
  destruct Began as [k ->]. right. split;[exact Slot|].
  exists b,s,E,tau,K,own,h,fs,k. exact (conj eq_refl (conj Root Eq)).
Qed.

Lemma cache_step : forall u v e t w p q,
  same_place p (field (root p)) = true ->
  stepP (u,v) = Some (e,(t,w)) -> addresses (fst t) p = Some q ->
  addresses (fst u) p = Some q \/
  (declared_at p v e /\ q = S (S (next (space (fst u))))).
Proof.
  intros * Cache Step Got. unfold stepP in Step.
  destruct (select _ _) as [x|] eqn:Pick;[|discriminate].
  destruct (P.stepP _) as [[j y]|] eqn:One;[|discriminate].
  destruct (prepare _ _) as [R|] eqn:Do;[|discriminate].
  injection Step as <- <- <-. cbn [fst] in Got.
  rewrite (finish_addresses _ _ _ _ _ _ One) in Got.
  destruct (cache_commit _ _ _ _ _ _ Cache One Got) as [Old|[Slot Decl]].
  - left. unfold addresses in Old. rewrite (prepared_headers _ _ _ Do) in Old. exact Old.
  - assert (Eq : x = v).
    { unfold select in Pick. destruct (calling v) as [a|] eqn:Call;[|now injection Pick].
      destruct (locate _ _) as [s|];[|discriminate]. injection Pick as <-.
      destruct (called _ _ Call) as (b & s' & c & rs & u' & _ & Here).
      destruct Decl as (old & sn & E & tau & K & own & h & fs & k & Active & _).
      injection Active as _ _ Is. rewrite Is in Here. discriminate. }
    subst x. right. split;[exact Decl|].
    destruct Decl as (old & sn & E & tau & K & own & h & fs & k & Active & _).
    unfold prepare,copying in Do. rewrite Active in Do.
    destruct (fst (snd u)) as [[l x]|];injection Do as <-;exact Slot.
Qed.

Lemma cache_prefix : forall x es z p q,
  runs x es z -> same_place p (field (root p)) = true ->
  addresses (fst (fst z)) p = Some q -> addresses (fst (fst x)) p = Some q \/
  exists pre u v e w post, es = pre ++ e :: post /\ runs x pre (u,v) /\
    stepP (u,v) = Some (e,w) /\ runs w post z /\
    declared_at p v e /\ q = S (S (next (space (fst u)))).
Proof.
  intros * Run Cache. induction Run as [x|[u v] e [t w] fs z Step Tail IH];intro Found.
  - now left.
  - destruct (IH Found) as [Got|(pre & a & b & j & y & post & -> & Prefix & One & Rest & Decl)].
    + destruct (cache_step _ _ _ _ _ _ _ Cache Step Got) as [Old|New];[now left|].
      right. exists [],u,v,e,(t,w),fs.
      exact (conj eq_refl (conj (Stay _ _ _ _) (conj Step (conj Tail New)))).
    + right. exists (e::pre),a,b,j,y,post. split;[reflexivity|]. split;[econstructor;eassumption|].
      exact (conj One (conj Rest Decl)).
Qed.

(* Later replies cannot affect an earlier source interval. The local
   correspondence for each real step is free to pick its own reply. *)
Lemma join_replies : forall i sigma pi d rho es z psi fs last,
  ready i -> past_to i sigma pi d -> via i rho d es z -> via i psi z fs last ->
  exists theta, past_to i sigma theta d /\ via i theta d (es ++ fs) last.
Proof.
  intros * Ready Past First Second.
  assert (Safe : forall theta x, past_to i sigma theta x -> ~ amiss strays x).
  { intros theta x Seen [Lost|Bad].
    - exact (proj2 (call_paces i sigma Ready theta) x Seen Lost).
    - exact (NativeUnrBufferClosed.buffer_stays i sigma theta x Ready Seen Bad). }
  pose proof (proj1 (continued _ _ _ _ _ _ _ Ready Past First)) as Up.
  set (theta := fun n => if n <? count d then pi n else if n <? count z then rho n else psi n).
  assert (Before : past_to i sigma theta d).
  { apply (reaches_alike _ _ _ _ _ _ (NativeUnrAnswering.local strays i) _ Safe pi);
      [exact Past|]. intros n Lt. unfold theta. now rewrite (proj2 (Nat.ltb_lt _ _) Lt). }
  assert (Prefix : via i theta d es z).
  { apply (course_within _ _ _ _ _ _ (NativeUnrAnswering.local strays i) _ Safe
      _ _ _ _ _ First Before).
    intros n [Older Newer]. unfold theta.
    now rewrite (proj2 (Nat.ltb_ge _ _) Older),(proj2 (Nat.ltb_lt _ _) Newer). }
  exists theta. split;[exact Before|].
  pose proof (course_reaches _ _ _ _ _ _ _ _ _ _ Prefix Before) as Mid.
  refine (course_app _ _ _ _ _ _ _ _ _ _ _ Prefix _).
  refine (proj1 (course_above _ _ _ _ _ _ (NativeUnrAnswering.local strays i) _ Safe
    _ _ _ _ _ Second Mid _)).
  intros n Le. unfold theta.
  now rewrite (proj2 (Nat.ltb_ge _ _) (Nat.le_trans _ _ _ Up Le)),(proj2 (Nat.ltb_ge _ _) Le).
Qed.

Theorem source_interval : forall i sigma n, ready i -> earlier i sigma n ->
  forall x es y, runs x es y ->
  forall pre pi d, runs (initial i sigma) pre x ->
  List.length pre + List.length es <= n -> past_to i sigma pi d -> P.observes i (snd x) d ->
  exists theta fs z, past_to i sigma theta d /\ via i theta d fs z /\ P.observes i (snd y) z.
Proof.
  intros i sigma n Ready Earlier x es y Path.
  induction Path as [x|[u v] e [r w] tail y Step Rest IH];intros pre pi d Run Bound Past Seen.
  - exists pi,[],d. split;[exact Past|]. split;[constructor|exact Seen].
  - cbn [List.length] in Bound.
    destruct (taken _ _ _ _ _ _ _ _ _ Ready Past Seen Step
      (Earlier pi pre u v d ltac:(lia) Run Past Seen)) as (es & mid & One & Next & _).
    destruct (continued _ _ _ _ _ _ _ Ready Past One) as [_ [rho More]].
    destruct (IH _ _ _ (one_more _ _ _ _ _ Run Step)
      ltac:(rewrite length_app;cbn [List.length];lia) More Next) as (psi & fs & z & _ & Suffix & Final).
    destruct (join_replies _ _ _ _ _ _ _ _ _ _ Ready Past One Suffix) as (theta & Prev & Whole).
    exists theta,(es ++ fs),z. exact (conj Prev (conj Whole Final)).
Qed.

Lemma declaration_view : forall i p v e d,
  P.observes i v d -> declared_at p v e ->
  exists tau K own h fs k,
    let cmd := Begin (VObj C_Builder fs) k in
    root p = next (client h) /\ d = (tau,Running cmd K (src own h)) /\
    B.observes i (at_host i tau own h cmd K) d.
Proof.
  intros i p [[ac c rs u] n] e d Seen (b & s & E & tau & K & own & h & fs & k & Act & Root & Eq).
  cbn [fst A.active] in Act. subst ac.
  destruct n as [|n].
  - assert (First : B.observes i (E,(tau,H.PRunning (Begin (VObj C_Builder fs) k) K own h)) d).
    { destruct Seen as [Obs [Same _]]. rewrite <- Same. exact Obs. }
    pose proof (proj1 First) as Same. cbn [fst] in Same. subst E.
    exists tau,K,own,h,fs,k. split;[exact Root|].
    exact (conj (running_source _ _ _ _ _ _ _ First) First).
  - destruct (P.pending_tick _ _ _ _ (proj2 Seen)) as (z & Tick & _).
    discriminate Tick.
Qed.

Theorem cache_history : forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall es u v tau own h K cmd p q,
  let y := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (src own h)) in
  runs (initial i sigma) es (u,v) -> calling v = Some y ->
  earlier i sigma (List.length es) -> same_place p (field (root p)) = true ->
  addresses (fst u) p = Some q ->
  exists theta events tau0 K0 own0 h0 fs k,
    let start := Begin (VObj C_Builder fs) k in
    let before := (tau0,Running start K0 (src own0 h0)) in
    root p = next (client h0) /\ B.observes i (at_host i tau0 own0 h0 start K0) before /\
    past_to i sigma theta before /\ via i theta before events d.
Proof.
  intros * Ready Ow Fit. intros * Run Call Earlier Cache Addr.
  destruct (cache_prefix _ _ _ _ _ Run Cache Addr) as [Bad|
    (pre & r & a & j & w & post & Eq & Prefix & Step & Tail & Decl & _)];[discriminate|].
  destruct (source_interval _ _ _ Ready Earlier _ _ _ Prefix [] (reply_at (actual i))
    (begun i sigma) (Stay _ _ _ _) ltac:(rewrite Eq,length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & past & start & Init & Before & Seen).
  pose proof (course_reaches _ _ _ _ _ _ _ _ _ _ Before Init) as ReachedAt.
  assert (Path : runs (r,a) (j::post) (u,v)) by (econstructor;eassumption).
  destruct (source_interval _ _ _ Ready Earlier _ _ _ Path pre pi start Prefix
    ltac:(rewrite Eq,length_app;apply Nat.le_refl) ReachedAt Seen)
    as (theta & events & last & Prior & Interval & End).
  destruct (declaration_view _ _ _ _ _ Seen Decl) as (tau0 & K0 & own0 & h0 & fs & k & Root & -> & View).
  destruct (called _ _ Call) as (b & s & c & rs & replies & -> & _).
  change (B.observes i c last /\ c = y /\ rs = []) in End.
  destruct End as [Finish [-> _]].
  pose proof (running_source i tau own h cmd K last Finish) as Same. subst last.
  exists theta,events,tau0,K0,own0,h0,fs,k. exact (conj Root (conj View (conj Prior Interval))).
Qed.

Lemma put_address : forall R M c D cmd,
  linked R M c D cmd -> NativeUnrTableTermRegions.putting cmd = true ->
  exists p id args k slot, cmd = Invoke id (RLoc p :: args) k /\
    addresses R p = Some slot /\ version p = None.
Proof.
  intros * Link Put.
  destruct Link;try discriminate Put.
  all: try match goal with H : _ = 132%positive \/ _ |- _ =>
    destruct H as [-> | [-> | ->]];discriminate end.
  all: try match goal with H : _ = 123%positive \/ _ |- _ =>
    destruct H as [-> | [-> | ->]];discriminate end.
  all: do 5 eexists;split;[reflexivity|];split;[eassumption|].
  all: first [match goal with H : own_object _ |- _ => exact (proj1 H) end|reflexivity].
Qed.

Definition declared_cache := forall i sigma, ready i -> NativeUnrBufferDefinitions.checking i ->
  forall pi events tau K own h fs start stop id args k stack state T,
    let a := next (client h) in
    let cmd := Begin (VObj C_Builder fs) start in
    let d := (tau,Running cmd K (src own h)) in
    let call := Invoke id (RLoc (field a) :: args) k in
    B.observes i (at_host i tau own h cmd K) d ->
    past_to i sigma pi d -> via i pi d events (stop,Running call stack state) ->
    NativeUnrTableTermRegions.putting call = true ->
    fetch (memory state) (field a) = Some (map_value T []) -> T = T_values.

Theorem typed_launch : declared_cache -> empty_at_launch.
Proof.
  intros Typed i sigma Ready pi es u v tau own h K cmd R y state d
    Run Call Past View Earlier Owned Link Put.
  destruct (put_address _ _ _ _ _ Link Put) as (p & id & args & k & q & -> & Addr & Version).
  intros T Got. unfold ordinary.
  destruct (same_place p (field (root p))) eqn:Here;[right|now left].
  destruct (called _ _ Call) as (b & s & c & rs & replies & _ & Mark).
  pose proof (calls_on_checks _ _ _ View Mark) as Check.
  pose proof (proj1 (proj2 View)) as Ow. pose proof (proj1 (proj2 (proj2 View))) as Fit.
  destruct (cache_history _ _ Ready Ow Fit _ _ _ tau own h K _ p q Run Call Earlier Here Addr)
    as (theta & events & tau0 & K0 & own0 & h0 & fs & start & Root & Seen & Before & Interval).
  assert (Eq : p = field (next (client h0))).
  { pose proof (place_paths _ _ Here) as Path. destruct p as [a g loc].
    cbn [root NativeCxxValue.path version NativeCxxValue.member at_cell] in Root,Version,Path.
    now subst. }
  subst p. pose proof (Typed _ _ Ready Check theta events tau0 K0 own0 h0 fs start
    tau id args k K state T Seen Before Interval Put Got) as ->.
  now exists [].
Qed.

Theorem from_declarations : owned_receivers -> declared_cache -> m7 host.
Proof.
  intros Inputs Typed. exact (from_launches Inputs (typed_launch Typed)).
Qed.
