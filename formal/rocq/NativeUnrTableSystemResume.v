From Stdlib Require Import List ZArith Arith.
From CppL Require Import NativeKernelObjects NativeKernelEncoding NativeUnrTableMachine
  NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree NativeUnrSpecialSource NativeUnrSpecialGoals
  NativeUnrSpecialCode NativeUnrSpecialAcceptanceStorage NativeUnrSpecialAcceptance
  NativeUnrSpecialReturn NativeUnrSpecialRecovery.
From CppL Require NativeUnrBufferLength.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxPlatform NativeCxxMachine
  NativeKernelSourceDispatch NativeSourceOctets KernelEntry NativeObligations
  NativeUnrTarget NativeUnrScope NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrAnswering
  NativeUnrRealize NativeUnrSortedHost NativeUnrSortedAnswering NativeUnrBufferMachine
  NativeUnrBufferSource NativeUnrBufferHost NativeUnrKernelMembers NativeUnrTableProjection
  NativeUnrBufferJoin NativeUnrBufferContracts NativeUnrBufferPush
  NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableAllocation NativeUnrTableRowAccess.
From CppL Require NativeUnrBufferSorted.
From CppL Require Import NativeCxxSemantics NativeUnrTarget NativeUnrMachine NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrTableAlive
  NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableChecking NativeUnrTableRevisit NativeUnrTablePickedHost
  NativeUnrTableProjection NativeUnrTablePicks NativeUnrTableLoan NativeUnrTableRouting.
From CppL Require NativeUnrBufferCountOrigin NativeUnrBufferDefinitions.
Import ListNotations.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (NativeUnrTarget.environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
From Stdlib Require Import Lia.
From CppL Require Import NativeUnrTableBufferFrame NativeUnrTableBuilderFrame NativeUnrTableOrigin
  NativeUnrTableRevisit NativeUnrTableAgreement NativeKernelProgram NativeKernelInterface NativeKernelLinearState
  NativeUnrTableBuildAdmission NativeUnrTableBuildFacts NativeUnrTableBuildSystemCall NativeUnrTableBuildSystem.
From CppL Require NativeUnrTableLastCache NativeUnrTableSearch NativeUnrTableBuilder NativeKernelLinearSystem NativeKernelLinearSystemMain NativeKernelTrees.

Local Opaque NativeUnrTableBuilder.declaring_builder.
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).

From CppL Require NativeUnrTableBuildProposition NativeUnrTableBuildLinks NativeUnrTableBirth
  NativeUnrTableArguments NativeCxxLogic NativeKernelLinear Linear.
From CppL Require Import NativeUnrTableBuildBoundary NativeUnrTableBuildSystemExit.
From CppL Require NativeUnrTableStored.
From CppL Require Import NativeUnrTableSorted NativeUnrTableRequests NativeUnrTableArguments NativeUnrTableCache NativeUnrTableBuildTruthEntry NativeUnrTableBuildTruthLiteral NativeUnrTableBuildPrefixFlow NativeUnrTablePathStep NativeUnrTableRegistrationConstrain NativeUnrTableBirth NativeUnrTableSearch NativeUnrTableBuildPrefix NativeUnrTableStored NativeUnrTableSumRequest NativeUnrTableCacheMiss.
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation on_client y p := (exists site, snd (A.active (fst (snd y))) = AtClient site p).
Local Abbreviation host_walk := (walk NativeUnrBufferEndpoint.point event non_table_step).
Local Abbreviation cache_field a := (NativeCxxValue.member (at_cell a) F_values_).

Lemma no_prior_table : forall x es z, runs x es z -> before_dispatch x es ->
  forall prefix y, runs x prefix y -> List.length prefix < List.length es ->
  calling (snd y) = None.
Proof.
  intros * Run. induction Run as [x|x j v es z Step Tail IH];intros First prefix y Path Short.
  - cbn [List.length] in Short. lia.
  - inversion Path as [|u e w fs t One More];subst.
    + exact (First [] y j es eq_refl (Stay _ _ _ _)).
    + rewrite Step in One. injection One as <- <-.
      apply (IH (before_suffix x [j] v es ltac:(econstructor;[exact Step|constructor]) First) fs y More).
      cbn [List.length] in Short. lia.
Qed.

Lemma put_after_birth : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre u v tau own h K a addr idx k,
  let c := Invoke 137 [RLoc (cache_field a); RLoc (at_cell addr); RLoc (at_cell idx)] k in
  runs (initial i init) pre (u,v) -> List.length pre < n ->
  calling v = Some (at_host i tau own h c K) ->
  a < NativeUnrTableRouting.clock (u,v).
Proof.
  intros * Ready Ow Fit Earlier. intros * Start Short Call.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i)) (begun i init)
    (Stay _ _ _ _) (Nat.lt_le_incl _ _ Short) (Reached _ _ _ _ _ _ _)
    (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  destruct (called _ _ Call) as (b & old & p & rs & replies & -> & Table).
  pose proof (P.on_time _ _ _ View) as Clock.
  change (B.observes i p d /\ p = at_host i tau own h c K /\ rs = []) in View.
  destruct View as [Base [-> ->]].
  pose proof (running_source i tau own h c K d Base) as Eq. subst d.
  unfold NativeUnrTableRouting.clock. rewrite <- Clock.
  destruct (searched_map _ _ _ _ _ _ _ _ _ _ _ Ready Past (or_intror (or_intror (or_introl eq_refl))) I)
    as (order & ty & val & rows & Read).
  assert (Seen : client_at i (at_host i tau own h c K) (tau,Running c K (src own h))).
  { destruct Base as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  exact (NativeCxxLogic.fetch_root _ _ _ _ Read (running_below _ _ _ _ _ _ _ _ Seen)).
Qed.

Lemma cache_not_written : forall i init es z s a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  calls_before (reads_field (cache_field a)) i init a (List.length es) ->
  fetch (memory s) (cache_field a) = Some (map_value T_values []) ->
  ~ NativeUnrTableLastCache.cache_write i init es z s a.
Proof.
  intros * Ready Ow Fit Earlier Reads Empty.
  intros (pre & r & v & e & t & w & post & q & rows & _ & _ & _ & _ & _ & Event & _ & Changed & _).
  destruct Event as [(_ & Born)|(prefix & u & node & tau & own & h & K & addr & idx & k & site & fs &
    returned & back & Short & Start & Call & _)].
  - apply Changed. exact (eq_trans Empty (eq_sym Born)).
  - pose proof (put_after_birth _ _ _ Ready Ow Fit Earlier prefix u node tau own h K a addr idx k
      Start Short Call) as New.
    pose proof (Reads _ _ _ _ _ _ _ _ _ Start Short New Call _ eq_refl) as Never. discriminate.
Qed.

Lemma cache_after_other_calls : forall i init es z s a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  runs (initial i init) es z -> calls_before (reads_field (cache_field a)) i init a (List.length es) ->
  declaration_path i init es z s a ->
  fetch (memory s) (cache_field a) = Some (map_value T_values []) ->
  cache_access i init (List.length es) (fst (fst z)) s a.
Proof.
  intros * Ready Ow Fit Earlier Full Reads Path Empty.
  assert (Live : In a (map fst (memory s))).
  { unfold fetch in Empty. change (root (cache_field a)) with a in Empty.
    destruct (lookup a (memory s)) as [c|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  pose proof (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier (conj Path Live)) as Life.
  left. left. right. right. exists es,z. split;[exact Full|]. split;[reflexivity|].
  split;[reflexivity|]. split;[exact Life|].
  exact (cache_not_written _ _ _ _ _ _ Ready Ow Fit Earlier Reads Empty).
Qed.

Lemma cache_after_reads : forall i init es z s a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  runs (initial i init) es z -> reads_from i init a (List.length es) ->
  declaration_path i init es z s a ->
  fetch (memory s) (cache_field a) = Some (map_value T_values []) ->
  cache_access i init (List.length es) (fst (fst z)) s a.
Proof.
  intros * Ready Ow Fit Earlier Full Reads.
  exact (cache_after_other_calls _ _ _ _ _ _ Ready Ow Fit Earlier Full (reads_each_field _ _ _ _ Reads _)).
Qed.

Lemma fresh_cache : forall i init es z s a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall front x rest, es = front ++ rest -> runs (initial i init) front x -> runs x rest z ->
  NativeUnrTableRouting.clock x <= a -> before_dispatch x rest ->
  declaration_path i init es z s a ->
  fetch (memory s) (cache_field a) = Some (map_value T_values []) ->
  cache_access i init (List.length es) (fst (fst z)) s a.
Proof.
  intros * Ready Ow Fit Earlier front x rest Parts Run Tail Time First Path Empty.
  pose proof (routed_join _ _ _ _ _ Run Tail) as Full. rewrite <- Parts in Full.
  refine (cache_after_reads _ _ _ _ _ _ Ready Ow Fit Earlier Full _ Path Empty).
  rewrite Parts,length_app. refine (advance_reads _ _ _ _ _ _ Run
    (reads_before_birth _ _ _ Ready Ow Fit Earlier _ _ _ Run ltac:(rewrite Parts,length_app;lia) Time) _).
  intros * Start Short Call. rewrite (no_prior_table _ _ _ Tail First _ _ Start Short) in Call. discriminate.
Qed.

Definition previous_lookup i init (es : list event) z a :=
  exists prefix entry suffix tau own h K k key w sign t L,
    let cmd := cache_find a key k in let p := at_host i tau own h cmd K in
    List.length prefix < List.length es /\ es = prefix ++ suffix /\
    runs (initial i init) prefix entry /\ runs entry suffix z /\ calling (snd entry) = Some p /\
    client_at i p (tau,Running cmd K (State L (S key))) /\
    fetch L (cache_field a) = Some (map_value T_values []) /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t).

Lemma lookup_position : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall front x before start arm site replies tau own h K k key w sign t L
    r b st u rho cmd J held mem,
  let c := cache_find a key k in let call := at_host i tau own h c K in
  let dest := at_host i rho held mem cmd J in
  runs (initial i init) front x -> snd x = (A.Point (arm,AtClient site start) start [] replies,0) ->
  NativeUnrTableRouting.clock x <= a -> host_walk start before call ->
  (exists post, es = front ++ post /\ runs x post z) ->
  client_at i call (tau,Running c K (State L (S key))) ->
  fetch L (cache_field a) = Some (map_value T_values []) ->
  NativeKernelLinearValues.key_fits (w,sign,t) -> fetch L (at_cell key) = Some (enc_typed w sign t) ->
  z = (r,(A.Point (b,AtClient st dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a ->
  read_origin i init (List.length es) (fst r) cmd (src held mem) \/
  exists prefix entry e suffix,
    es = prefix ++ e :: suffix /\ runs (initial i init) prefix entry /\
    runs entry (e::suffix) z /\ calling (snd entry) = Some call /\ List.length front <= List.length prefix /\
    reads_from i init a (List.length prefix).
Proof.
  intros * Ready Ow Fit Earlier. intros * Start Here Time Walk (post & Split & Tail) Seen Empty Valid Key End Table Path.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  assert (At : on_client x start) by (rewrite Here;exists site;reflexivity).
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail At Call)
    as (y & rest & Parts & Skip & Suffix & Arrived).
  destruct (client_state i init front x Start start At) as (flag & old & n & Base).
  assert (Nil : n = 0) by (rewrite Here in Base;now injection Base). subst n.
  destruct (client_gap _ _ _ Walk _ _ _ _ Base Skip) as (Quiet & flag1 & site1 & On).
  assert (Hit : calling (snd y) = Some call) by (rewrite On;reflexivity).
  destruct rest as [|e rest].
  2: { right. exists (front ++ before),y,e,rest.
       split;[now rewrite Split,Parts,app_assoc|].
       split;[exact (routed_join _ _ _ _ _ Start Skip)|]. split;[exact Suffix|]. split;[exact Hit|]. rewrite length_app.
       split;[lia|]. exact (client_reads _ _ _ _ _ _ _ _ Start At Walk
         (reads_before_birth _ _ _ Ready Ow Fit Earlier _ _ _ Start
           ltac:(rewrite Split,length_app;lia) Time)). }
  assert (Same : y = z) by now inversion Suffix. rewrite Same in Hit,Skip. rewrite Call in Hit. unfold dest,call in Hit.
  injection Hit as E1 E2 E3 E4 E5. subst rho cmd J held mem.
  assert (Memory : src own h = State L (S key)).
  { destruct Seen as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
  rewrite app_nil_r in Parts. subst post.
  pose proof (fresh_cache i init es z (src own h) a Ready Ow Fit Earlier front x before
    Split Start Skip Time Quiet Path ltac:(rewrite Memory;exact Empty)) as History.
  rewrite End in History. left. split;[|reflexivity]. left. right. exists a. split;[exact History|].
  right. left. exists key,w,sign,t,k. split;[reflexivity|]. split;[exact Valid|now rewrite Memory].
Qed.
From CppL Require Import NativeUnrTableInitialBuilder NativeUnrTableConstraintReturn
  NativeUnrTableBuildConstrain NativeUnrTableBuildEither NativeUnrTableFinishText NativeUnrTableBuildNormalized
  NativeUnrTableRegistrationBound NativeUnrTableExpressionFrame.
From CppL Require NativeUnrTableBuildLimitRun NativeKernelLinearConstraints NativeUnrTableBuildFactCompare.
From CppL Require Import NativeUnrTableBuildLinks.

(* Rejoin the same caller with the appended constraint, or with the
   original builder if the allocation threw. *)
Lemma constraint_result : forall i init es z a size own k K L n ret F M cl ds limits G St dest env places,
  owed i -> fit (environment i) ->
  calling (snd z) = Some dest ->
  NativeKernelLinear.builder_at ((a,cl)::M) a ds limits G fuel_bound St ->
  constraint_resume (actual i) a k K L ret (Automatic a::F) ((a,cl)::M) env places ->
  constraint_at i init es z a size own k K L n ->
  (exists fresh, returned_read i init es z a own (fun v => Leave (ret (CReturn v)))
    (Automatic a::F) ((a,fresh)::M) size allocation_exit) \/
  exists p rest fresh pre y suffix tau live tick site,
    let cmd := request_done a env (p::rest) (fun u => Leave (ret u)) in
    let point := at_host i tau own live cmd (Automatic a::F) in
    let next := Linear.constrain St (Linear.enone 0) 1 in
    places = p::rest /\
    NativeKernelLinear.builder_at ((a,fresh)::M) a ds limits G fuel_bound next /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    size <= List.length pre /\ (reads_from i init a size -> reads_from i init a (List.length pre)) /\
    snd y = (A.outside false site point,0) /\
    client_at i point (tau,Running cmd (Automatic a::F) (State ((a,fresh)::M) tick)) /\ a < tick /\
    (forall before, List.length before = size -> only_reads i init before pre) /\
    (builder_links a ((a,cl)::M) 1 0 0 0 2 0 3 0 -> builder_links a ((a,fresh)::M) 1 0 0 0 2 0 3 0).
Proof.
  intros * Ow Fit Call Builder (Same & Raised & Passed)
    (prefix & x & post & tau & h & tag & H & old & cs & Cut & Start & Tail & Len & Through & Reads & [site On] & At & Read & Early).
  set (d := S (S (S n))). set (f := S (S (S (S (S d))))).
  set (N := (a,cl)::M). set (J := Automatic a::F).
  set (c := S (S f)).
  set (out := constraint_heap (actual i) L a tag (with_disjunctions H old) cs (constraint_value [] 1) f).
  set (answer := pushed_constraint (actual i) cs f).
  change (snd x = (A.outside false site (response_point (actual i) tau own h k K answer 0),0)) in On.
  change (client_at i (response_point (actual i) tau own h k K answer 0)
     (tau,ends k K (State out c) answer)) in At.
  unfold out,answer,constraint_heap,pushed_constraint in At,On.
  destruct (serve (actual i) (S f) 0 (insert_constraint cs)) as [e|] eqn:Decision.
  - left. set (leave := fun v => Leave (ret (CReturn v))).
    set (origin := (tau,ends k K (State L c) (Thrown e))).
    destruct (response_progress i origin [] (turn (actual i)) tau own h k K L c (Thrown e)
      leave J (State N c) (Thrown e) []
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At (Raised c e))
      as (steps & events & live & _ & _ & Move & _ & Seen).
    destruct (to_next_call _ _ _ Move _ _ _ _ Tail ltac:(exists site;now rewrite On) Call) as (y & suffix & Parts & Skip & Rem & There).
    exists cl,(prefix ++ events),y,suffix,tau,live,c,(Thrown e).
    split;[now rewrite Cut,Parts,app_assoc|].
    split;[exact (routed_join _ _ _ _ _ Start Skip)|]. split;[exact Rem|].
    split;[rewrite length_app;lia|]. split;[unfold c,f,d;lia|].
    split;[exists site;exact (unarmed_gap _ _ _ Move _ _ _ On Skip)|].
    exact (conj Seen (serve_kind _ _ _ _ _ Decision)).
  - set (fresh := Cell (S tag) (around (with_disjunctions H old) (cs ++ [constraint_value [] 1]))).
    assert (Changed : update a fresh N = (a,fresh)::M) by (unfold N;cbn [update];now rewrite Nat.eqb_refl).
    assert (Model : NativeKernelLinear.builder_at ((a,fresh)::M) a ds limits G fuel_bound
      (Linear.constrain St (Linear.enone 0) 1)).
    { rewrite <- Changed. rewrite Same in Read.
      refine (NativeUnrTableBuildLimitRun.limit_cons ds limits G N a fuel_bound St
        (with_disjunctions H old) tag cs [] 0 (Linear.enone 0) 1 (S tag) _
        Builder Read NativeKernelLinearConstraints.equiv_none _ _).
      - constructor.
      - pose proof (Forall_inv (serve_held _ _ _ _ Decision)) as Valid.
        pose proof (existing_distance _ _ _ Valid) as Length.
        change (Z.of_nat (S (List.length cs)) <= 2^63-1)%Z in Length.
        split;[unfold fits_wide;lia|]. split;[unfold fits_size;lia|]. now split. }
    set (origin := (tau,ends k K (State (update a fresh L) c) (Normal (accepted VUnit)))).
    pose proof (Passed c fresh _ eq_refl) as Pass. fold N in Pass. rewrite Changed in Pass.
    destruct places as [|p rest].
    + left. destruct (system_before_leave (actual i) M (S c) a fresh ds limits G fuel_bound
        (Linear.constrain St (Linear.enone 0) 1) ret F Model) as (v & last & Exit & Object).
      set (leave := fun v => Leave (ret (CReturn v))).
      destruct (response_progress i origin [] (turn (actual i)) tau own h k K (update a fresh L) c
        (Normal (accepted VUnit)) leave J (State ((a,last)::M) (S c)) (system_ok v) []
        ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At
        (NativeUnrTableClientPath.passage_join _ [] _ _ [] _ Pass Exit))
        as (steps & events & live & _ & _ & Move & _ & Seen).
      destruct (to_next_call _ _ _ Move _ _ _ _ Tail ltac:(exists site;now rewrite On) Call)
        as (y & suffix & Parts & Skip & Rem & There).
      exists last,(prefix ++ events),y,suffix,tau,live,(S c),(system_ok v).
      split;[now rewrite Cut,Parts,app_assoc|].
      split;[exact (routed_join _ _ _ _ _ Start Skip)|]. split;[exact Rem|].
      split;[rewrite length_app;lia|]. split;[unfold c,f,d;lia|].
      split;[exists site;exact (unarmed_gap _ _ _ Move _ _ _ On Skip)|exact (conj Seen I)].
    + set (next := request_done a env (p::rest) (fun u => Leave (ret u))).
      destruct (response_progress i origin [] (turn (actual i)) tau own h k K (update a fresh L) c
        (Normal (accepted VUnit)) (fun _ => next) J (State ((a,fresh)::M) (S c)) (Normal (RVal VUnit)) []
        ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At Pass)
        as (steps & events & live & _ & _ & Move & _ & Seen).
      destruct (to_next_call _ _ _ Move _ _ _ _ Tail ltac:(exists site;now rewrite On) Call)
        as (y & suffix & Parts & Skip & Rem & There).
      assert (Point : snd y = (A.outside false site (at_host i tau own live next J),0))
        by exact (unarmed_gap _ _ _ Move _ _ _ On Skip).
      pose proof (routed_join _ _ _ _ _ Start Skip) as Reach.
      assert (Whole : es = (prefix ++ events) ++ suffix) by now rewrite Cut,Parts,app_assoc.
      assert (Time : a < S c) by (unfold c,f,d;lia).

      right. exists p,rest,fresh,(prefix ++ events),y,suffix,tau,live,(S c),site.
      split;[reflexivity|]. split;[exact Model|]. split;[exact Whole|].
      split;[exact Reach|]. split;[exact Rem|]. split;[rewrite length_app;lia|].
      assert (OnClient : on_client x (response_point (actual i) tau own h k K (Normal (accepted VUnit)) 0)).
      { exists site. now rewrite On. }
      split;[intro From;rewrite length_app;exact (client_reads _ _ _ _ _ _ _ _ Start OnClient Move (Reads From))|].
      split;[exact Point|]. split;[exact Seen|]. split;[exact Time|].
      split.
      * intros before Equal. exact (through_join _ _ _ _ _ _ (Through before Equal)
          (through_client _ _ _ _ _ _ _ _ Start OnClient Move)).
      * intros Links. rewrite <- Changed. rewrite Same in Read.
        exact (NativeUnrTableBuildFactCompare.compared_links a N tag H old cs (S tag)
          old (cs ++ [constraint_value [] 1]) _ _ _ _ _ _ _ _ Read Links).
Qed.

Lemma resume_constraint : forall i init es z a size own k K L n ret F M cl ds limits G St dest bound env places,
  owed i -> fit (environment i) ->
  calling (snd z) = Some dest ->
  NativeKernelLinear.builder_at ((a,cl)::M) a ds limits G fuel_bound St ->
  builder_links a ((a,cl)::M) 1 0 0 0 2 0 3 0 ->
  fetch ((a,cl)::M) (cache_field a) = Some (map_value T_values []) ->
  constraint_resume (actual i) a k K L ret (Automatic a::F) ((a,cl)::M) env places ->
  remaining_facts a M bound env places ->
  constraint_at i init es z a size own k K L n ->
  (exists fresh, returned_read i init es z a own (fun v => Leave (ret (CReturn v)))
    (Automatic a::F) ((a,fresh)::M) size allocation_exit) \/
  exists p rest fresh pre y suffix tau live tick site,
    let cmd := request_done a env (p::rest) (fun u => Leave (ret u)) in
    let point := at_host i tau own live cmd (Automatic a::F) in
    let next := Linear.constrain St (Linear.enone 0) 1 in
    places = p::rest /\ List.length rest < bound /\
    NativeKernelLinear.builder_at ((a,fresh)::M) a ds limits G fuel_bound next /\
    es = pre ++ suffix /\ runs (initial i init) pre y /\ runs y suffix z /\
    size <= List.length pre /\ (reads_from i init a size -> reads_from i init a (List.length pre)) /\
    snd y = (A.outside false site point,0) /\
    client_at i point (tau,Running cmd (Automatic a::F) (State ((a,fresh)::M) tick)) /\ a < tick /\
    with_refusals i point own a ret F M next (remaining_facts a M (List.length rest)).
Proof.
  intros * Ow Fit Call Builder Links Empty Resume Remaining Returned.
  destruct (constraint_result i init es z a size own k K L n ret F M cl ds limits G St dest env places
      Ow Fit Call Builder Resume Returned)
    as [Done|(p & rest & fresh & pre & y & suffix & tau & live & tick & site & -> & Model & Whole &
        Reach & Rem & Len & Reads & Point & Seen & Time & _ & Transfer)];[now left|].
  set (next := request_done a env (p::rest) (fun u => Leave (ret u))) in *.
  set (J := Automatic a::F) in *.
  assert (There : on_client y (at_host i tau own live next J)) by (exists site;now rewrite Point).
  destruct Remaining as (Short & pc & pl & ps & goal & facts & Fs & P & j & Env & Goal &
    Earlier & Fits & Admit & Sizes & Valid & Length & Points).
  subst env. cbn [List.length] in Short.
  destruct (fact_tail a M fresh j p rest Fs Length Points) as (Later & Typed).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Model) as (fields & Obj).
  set (leave := fun u => Leave (ret u)).
  destruct (builder_turn (actual i) pc pl ps goal facts a rest leave J ((a,fresh)::M) tick
      fields Obj Typed) as (cb & Text & Reply).
  set (request := builder_request a goal rest cb).
  destruct (client_progress i (tau,Running next J (State ((a,fresh)::M) tick)) [] (turn (actual i))
    tau own live next J ((a,fresh)::M) tick (fun _ => request) J
    (State ((a,fresh)::M) tick) (Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Seen Text)
    as (_ & steps' & live' & _ & _ & Turn & _ & Here).
  set (U := Linear.constrain St (Linear.enone 0) 1).
  pose proof (Transfer Links) as Active.
  destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Builder Model eq_refl eq_refl eq_refl)
    as (_ & Cache & _).
  pose proof (facts_before_member i own ret F M a pc pl ps goal facts ds limits G U Fs P fresh
    (List.length rest) Ow Fit Goal Earlier Fits Admit Sizes Valid Model Active (eq_trans Cache Empty)
    rest (S j) tau live' cb tick (Nat.le_refl _) ltac:(cbn [List.length] in Length;lia)
    Later Time Reply Here) as Next.
  destruct (boundary_prefix _ _ _ _ _ _ _ _ _ _ _ Turn Next)
    as [(out' & picks & finish & L' & final_tick & result & Exit & AtEnd & Late & Only & last & Cells)|Op].
  * left. subst L'. destruct (to_next_call _ _ _ Exit _ _ _ _ Rem There Call)
      as (mid & after & Split & Walk & Path & Arrived).
    exists last,(pre ++ out'),mid,after,picks,finish,final_tick,result.
    split;[now rewrite Whole,Split,app_assoc|].
    split;[exact (routed_join _ _ _ _ _ Reach Walk)|]. split;[exact Path|].
    split;[rewrite length_app;lia|]. split;[exact Late|].
    split;[exists site;exact (unarmed_gap _ _ _ Exit _ _ _ Point Walk)|exact (conj AtEnd Only)].
  * right. exists p,rest,fresh,pre,y,suffix,tau,live,tick,site.
    split;[reflexivity|]. split;[exact Short|]. split;[exact Model|]. split;[exact Whole|].
    split;[exact Reach|]. split;[exact Rem|]. exact (conj Len (conj Reads (conj Point (conj Seen (conj Time Op))))).
Qed.

(* The only change made by a failed literal comparison is to the
   constraint vector. Carry both the original caller and the actual
   reads up to the first value that needs a polynomial. *)
Definition polynomial_request i init es z a cs :=
  literal_request cs i init es z a \/ factor_request cs i init es z a.

Definition tracked_read i init a (keep : list NativeUnrMachine.frame -> NativeCxxLogic.heap -> Prop)
    (prefix : list event) F L (_ : nat * bool * Syntax.term) :=
  reads_from i init a (List.length prefix) /\ keep F L.

Definition polynomial_with i init es z a own keep cs :=
  literal_from cs (tracked_read i init a keep) own i init es z a \/ factor_from cs (tracked_read i init a keep) own i init es z a.

Lemma polynomial_raw : forall i init es z a own keep cs,
  polynomial_with i init es z a own keep cs -> polynomial_request i init es z a cs.
Proof.
  intros * [Read|Factor].
  - left. exact (literal_from_request _ _ _ _ _ _ _ _ Read).
  - right. exact (factor_from_request _ _ _ _ _ _ _ _ Factor).
Qed.

Lemma polynomial_at_lookup : forall i init es z a,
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
  reads_from i init a (List.length prefix) ->
  forall keep : list NativeUnrMachine.frame -> NativeCxxLogic.heap -> Prop, keep K L ->
  read_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/
    exists ty, root ty <> a /\ miss_at i init es z a own ret P M size ty r St (List.length prefix) /\
    (returned_read i init es z a own (fun v => Leave (ret (CReturn v))) P M size rejected_system \/
      (expression_under i init es z a ty r St
        (fun who n F U => who = own /\ failed_lookup (actual i) n F U ret P M /\ value_frame a n F U) /\
       (forall cs, r = Nat.pred fuel_bound -> St = NativeUnrTableFreshTerms.constraints_only cs ->
        initial_links a -> polynomial_with i init es z a own keep cs \/
        returned_read i init es z a own (fun v => Leave (ret (CReturn v))) P M size rejected_system))).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Cut Beg Tail Here End At Empty Valid Key Bound
    (term & ty & Prepared) Reads keep Kept.
  destruct (empty_lookup_with i init es z a Ready Ow Fit Earlier Prior prefix entry e rest tau own h K k key
    w sign t L rho held mem cmd J (fun v => Leave (ret (CReturn v))) P M size r St rejected_system term ty
    Cut Beg Tail Here End At Empty Valid Key Bound Prepared (tracked_read i init a keep)
    (fun later Flow => conj (reads_preserved _ _ _ _ Flow a Reads) Kept)) as [Done|Miss];[now left|right].
  destruct Prepared as (n & f & ds & limits & G & _ & _ & _ & _ & Apart & _).
  exists ty. split;[exact Apart|]. split.
  { destruct Miss as (pre & x & suffix & picks & out & F & U & addr & p & m & j & w' & s & t' &
      defs & lim & ctx & d & Eq & Start & Path & On & Live & Model & Low & Time & Cache & Typed &
      Val & Norm & Read & Restore & Short & Fresh & More & _).
    exists pre,x,suffix,picks,out,F,U,addr,p,m,j,w',s,t',defs,lim,ctx,d.
    do 16 (split;[assumption|]). exact (fun _ => More). }
  destruct (polynomial_result_from _ (fun _ _ _ _ => True) i init es z a dest own
    (fun v => Leave (ret (CReturn v))) P M size ty r St rejected_system Ow Fit End Miss
    (fun _ _ _ _ _ _ _ => I)) as [Done|[Read Next]];[now left|right].
  split;[exact Read|]. intros cs Level Start.
  exact (Next cs Level Start Apart (fun _ _ _ _ Seen => proj1 Seen)).
Qed.

Definition system_refusal i a ret K N F L :=
  exists cl, refusal_after (actual i) a F L ret (Automatic a::K) ((a,cl)::N) (Nat.pred fuel_bound) /\
    exists bound env places, remaining_facts a N bound env places /\
      next_operand_after (actual i) a F L
        (system_exit (actual i) a ret (Automatic a::K) ((a,cl)::N))
        (system_pass (actual i) a ret (Automatic a::K) ((a,cl)::N) env places).

Definition after_constraint_from i init es z a own ret K M St (next : list Certificate.constraint -> Prop) :=
  (exists env p rest cl ds limits G,
     request_at i init es z a own ret K env (p::rest) ((a,cl)::M) /\
     NativeKernelLinear.builder_at ((a,cl)::M) a ds limits G fuel_bound
       (Linear.constrain St (Linear.enone 0) 1)) /\
  exists cs cell ty since,
    let U := NativeUnrTableFreshTerms.constraints_only cs in
    root ty <> a /\ reads_from i init a since /\
    (exists size, miss_at i init es z a own ret (Automatic a::K) ((a,cell)::M) size ty
       (Nat.pred fuel_bound) U since) /\
    expression_under i init es z a ty (Nat.pred fuel_bound) U
      (fun who n F L => who = own /\
       failed_lookup (actual i) n F L ret (Automatic a::K) ((a,cell)::M) /\ value_frame a n F L) /\
    next cs.

Lemma after_constraint_map : forall i init es z a own ret K M St (P Q : list Certificate.constraint -> Prop),
  (forall cs, P cs -> Q cs) ->
  after_constraint_from i init es z a own ret K M St P ->
  after_constraint_from i init es z a own ret K M St Q.
Proof.
  intros * Step (First & cs & cl & ty & since & Apart & Reads & Miss & Continue & Next).
  split;[exact First|]. exists cs,cl,ty,since.
  exact (conj Apart (conj Reads (conj Miss (conj Continue (Step cs Next))))).
Qed.

Definition after_constraint i init es z a next :=
  resumed_constraint i init es z a /\
  exists own ret K M, after_constraint_from i init es z a own ret K M Linear.empty next.

Definition older_dispatch i init es a :=
  exists prefix entry e rest tau own h K id args k,
    let cmd := Invoke id args k in let p := at_host i tau own h cmd K in
    es = prefix ++ e :: rest /\ runs (initial i init) prefix entry /\
    calling (snd entry) = Some p /\ mutates cmd = true /\
    NativeUnrTableRouting.clock entry <= a.

(* A call still at or below the Builder's birth clock precedes the
   invocation. The host-only setup cannot contain a table dispatch. *)
Lemma setup_clock : forall i init n a,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall prefix x first arm name path mid picks own h cmd K M,
  runs (initial i init) prefix x -> snd x = (A.outside arm name first,0) ->
  runs x path mid -> host_walk first path (at_host i picks own h cmd K) ->
  client_at i (at_host i picks own h cmd K) (picks,Running cmd K (State M (S a))) ->
  forall gap y p, runs x gap y -> List.length prefix + List.length gap <= n ->
  calling (snd y) = Some p -> a < NativeUnrTableRouting.clock y.
Proof.
  intros * Ready Ow Fit Earlier. intros * Start Base Reach Walk View gap y p Beg Bound Call.
  destruct (client_gap _ _ _ Walk _ _ _ _ Base Reach) as [Quiet (flag & site & Here)].
  assert (Time : NativeUnrTableRouting.clock mid = S a).
  { unfold NativeUnrTableRouting.clock. rewrite Here. change (next (client h) + 0 = S a).
    rewrite Nat.add_0_r,<- (NativeUnrBufferHost.view_next own h).
    change (next (src own h) = S a).
    now rewrite (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ View). }
  destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Beg Reach) as
    [Same|[(j & u & tail & _ & _ & EarlierCall)|(j & u & tail & Step & More & Later)]].
  - rewrite Same,Time. lia.
  - rewrite EarlierCall in Quiet. rewrite (Quiet _ _ _ _ eq_refl Beg) in Call. discriminate.
  - assert (After : runs mid (j::tail) y) by (econstructor;eassumption).
    pose proof (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ After _
      (routed_join _ _ _ _ _ Start Reach) ltac:(rewrite Later,length_app in Bound;rewrite length_app;lia)).
    lia.
Qed.

Lemma first_builder_fresh : forall i init es a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix mid picks own h cmd K M,
  runs (initial i init) prefix mid ->
  host_walk (B.initial i init) prefix (at_host i picks own h cmd K) ->
  client_at i (at_host i picks own h cmd K) (picks,Running cmd K (State M (S a))) ->
  ~ older_dispatch i init es a.
Proof.
  intros * Ready Ow Fit Earlier. intros * Reach Walk View
    (pre & x & e & rest & tau & who & held & frames & id & args & k & Split & Start & Call & _ & Age).
  exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _
    (setup_clock i init _ a Ready Ow Fit Earlier [] (initial i init) (B.initial i init)
      false (Site (at_cell 0) 0 (State [] 0) (State [] 0) 0 0) prefix mid picks own h cmd K M
      (Stay _ _ _ _) eq_refl Reach Walk View pre x _ Start
      ltac:(rewrite Split,length_app;cbn [List.length];lia) Call) Age)).
Qed.

Lemma write_before_birth : forall i init es a,
  previous_write i init es -> reads_from i init a (List.length es) ->
  older_dispatch i init es a.
Proof.
  intros * (pre & x & e & post & picks & held & saved & F & id & args & resume & Cut & Start & Call & Mut) Reads.
  exists pre,x,e,post,picks,held,saved,F,id,args,resume.
  split;[exact Cut|]. split;[exact Start|]. split;[exact Call|]. split;[exact Mut|].
  apply Nat.nlt_ge. intro Late.
  pose proof (Reads _ _ _ _ _ _ _ _ _ Start ltac:(rewrite Cut,length_app;cbn [List.length];lia)
    Late Call) as Read. congruence.
Qed.

(* A pending fresh Expression cannot have received a nonempty tree
   from the read-only segment that led to the request. *)
Lemma pending_before_birth : forall i init es z a,
  pending_expression i init es z -> reads_from i init a (List.length es) ->
  older_dispatch i init es a.
Proof.
  intros * (prefix & entry & suffix & tau & own & h & K & k & dest &
    Split & _ & _ & _ & _ & _ & _ & Write & _).
  apply write_before_birth. rewrite Split. now apply write_prefix.
Qed.

Lemma constraint_loop_reads : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a ->
  forall own ret K M bound size k F L n ds limits G cl env places cs,
  let St := NativeUnrTableFreshTerms.constraints_only cs in
  reads_from i init a size ->
  NativeKernelLinear.builder_at ((a,cl)::M) a ds limits G fuel_bound St ->
  builder_links a ((a,cl)::M) 1 0 0 0 2 0 3 0 ->
  fetch ((a,cl)::M) (cache_field a) = Some (map_value T_values []) ->
  constraint_resume (actual i) a k F L ret (Automatic a::K) ((a,cl)::M) env places ->
  remaining_facts a M bound env places ->
  constraint_at i init es z a size own k F L n ->
  read_origin i init (List.length es) (fst r) cmd (src held mem) \/
  ((pending_query i init es z /\ incoming_tree i init es a) /\ older_dispatch i init es a /\ reads_from i init a (List.length es) \/ after_constraint_from i init es z a own ret K M St (polynomial_with i init es z a own (system_refusal i a ret K M))) \/
  exists fresh, returned_read i init es z a own (fun v => Leave (ret (CReturn v)))
    (Automatic a::K) ((a,fresh)::M) size allocation_exit.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Table Path own ret K M bound.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  induction bound as [bound IH] using lt_wf_ind.
  intros * Reads Builder Links Empty Resume Remaining Returned.
  destruct (resume_constraint i init es z a size own k F L n ret K M cl ds limits G St dest
    bound env places Ow Fit Call Builder Links Empty Resume Remaining Returned)
    as [Done|(p & rest & fresh & pre & y & post & tau & live & tick & tag & -> & Smaller & Model &
        Cut & Start & Tail & Len & Through & On & At & Time & Next)].
  { right. now right. }
  set (next := request_done a env (p::rest) (fun u => Leave (ret u))).
  set (point := at_host i tau own live next (Automatic a::K)).
  assert (Here : on_client y point) by (exists tag;now rewrite On).
  assert (First : request_at i init es z a own ret K env (p::rest) ((a,fresh)::M)).
  { exists pre,y,post,tau,live,tick. exact (conj Cut (conj Start (conj Tail (conj Here (conj At Time))))). }
  set (rows := cs ++ [Linear.finish (Linear.enone 0) 1]).
  set (U := NativeUnrTableFreshTerms.constraints_only rows).
  destruct Next as
    [(events & picks & out & H & key & t & w & sign & G' & cb & Walk & Back & Cache & Valid & Key & cell & Prepared & Keep)|
     (events & picks & out & H & d & G' & cb & Walk & Back & ds' & limits' & locals & cell & Current &
       Kept & Links' & Empty' & env' & places' & Resume' & Remaining')].
  all: destruct (to_next_call _ _ _ Walk _ _ _ _ Tail Here Call)
    as (pt & suffix & Parts & Skip & Rem & There).
  all: pose proof (unarmed_gap _ _ _ Walk _ _ _ On Skip) as AtCall.
  all: pose proof (routed_join _ _ _ _ _ Start Skip) as Begin.
  all: assert (Whole : es = (pre ++ events) ++ suffix) by now rewrite Cut,Parts,app_assoc.
  all: assert (Seen : reads_from i init a (List.length (pre ++ events)))
    by (rewrite length_app;exact (client_reads _ _ _ _ _ _ _ _ Start Here Walk (Through Reads))).
  - assert (Hit : calling (snd pt) = Some (at_host i picks own out (cache_find a key cb) G'))
      by (rewrite AtCall;reflexivity).
    destruct suffix as [|e suffix].
    + assert (Same : pt = z) by now inversion Rem. rewrite Same in Hit.
      pose proof (eq_trans (eq_sym Call) Hit) as Equal. unfold dest in Equal. injection Equal as E1 E2 E3 E4 E5. subst rho cmd J held mem.
      assert (Source : src own out = State H (S key)).
      { destruct Back as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
      rewrite app_nil_r in Whole. rewrite Same,<- Whole in Begin. rewrite <- Whole in Seen.
      pose proof (cache_after_reads _ _ _ _ _ _ Ready Ow Fit Earlier Begin Seen Path
        ltac:(now rewrite Source)) as History.
      rewrite End in History. left. split;[|reflexivity]. left. right. exists a. split;[exact History|].
      right. left. exists key,w,sign,t,cb. split;[reflexivity|]. split;[exact Valid|now rewrite Source].
    + destruct (polynomial_at_lookup _ _ _ _ _ Ready Ow Fit Earlier Prior
        (pre ++ events) pt e suffix picks own out G' cb key w sign t H rho held mem cmd J
        ret (Automatic a::K) ((a,cell)::M) size (Nat.pred fuel_bound) U
        Whole Begin Rem Hit Call Back Cache Valid Key ltac:(rewrite length_app;lia) Prepared Seen
        (system_refusal i a ret K M) (ex_intro _ cell (conj (proj1 Keep) (ex_intro _ (List.length rest) (proj2 Keep))))) as [Done|(ty & Away & Miss & Progress)].
      { rewrite End in Done. now left. }
      assert (Basis : initial_links a).
      { exists ((a,cl)::M),ds,limits,G,cs. exact (conj Builder Links). }
      right. destruct Progress as [Exit|(Continue & Next)].
      2: destruct (Next rows eq_refl eq_refl Basis) as [Request|Exit].
      2: { left. right. split;[exists env,p,rest,fresh,ds,limits,G;now split|].
           exists rows,cell,ty,(List.length (pre ++ events)).
           split;[exact Away|]. split;[exact Seen|]. split;[now exists size|exact (conj Continue Request)]. }
      all: destruct Exit as (prefix & entry & tail & sigma & h & c & result & Eq & Run & After & Short & Late &
         Spot & View & Only & _);right;exists cell,prefix,entry,tail,sigma,h,c,result;
         exact (conj Eq (conj Run (conj After (conj Short (conj Late (conj Spot (conj View Only))))))).
  - assert (Current' : exists ds limits G r St, NativeKernelLinear.builder_at H a ds limits G r St)
      by (do 5 eexists;exact Current).
    destruct (impossible_with_reads i init es z a Ready Ow Fit Earlier Prior
      (pre ++ events) pt suffix false tag picks own out G' cb H d r b site u rho cmd J held mem
      Whole Begin AtCall Rem Back End Table Current') as [Done|[[Wait ThroughScan]|More]].
    + now left.
    + right. left. left. exact (conj Wait (conj (pending_before_birth _ _ _ _ _ (proj1 (proj1 Wait)) (ThroughScan Seen)) (ThroughScan Seen))).
    + destruct (IH (List.length rest) Smaller _ cb G' H d ds' limits' locals cell env' places' rows
        Seen Kept Links' Empty' Resume' Remaining' More)
        as [Done|[[Wait|[_ Continue]]|(last & prefix & entry & tail & sigma & h & c & result &
          Eq & Run & After & Short & Return)]].
      * now left.
      * right. left. now left.
      * right. left. right. split;[exists env,p,rest,fresh,ds,limits,G;now split|exact Continue].
      * right. right. exists last,prefix,entry,tail,sigma,h,c,result.
        split;[exact Eq|]. split;[exact Run|]. split;[exact After|].
        split;[rewrite length_app in Short;lia|exact Return].
Qed.

Theorem constraint_loop : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a ->
  forall own ret K M bound size k F L n ds limits G cl env places cs,
  let St := NativeUnrTableFreshTerms.constraints_only cs in
  reads_from i init a size ->
  NativeKernelLinear.builder_at ((a,cl)::M) a ds limits G fuel_bound St ->
  builder_links a ((a,cl)::M) 1 0 0 0 2 0 3 0 ->
  fetch ((a,cl)::M) (cache_field a) = Some (map_value T_values []) ->
  constraint_resume (actual i) a k F L ret (Automatic a::K) ((a,cl)::M) env places ->
  remaining_facts a M bound env places ->
  constraint_at i init es z a size own k F L n ->
  read_origin i init (List.length es) (fst r) cmd (src held mem) \/
  (pending_query i init es z /\ older_dispatch i init es a \/ after_constraint_from i init es z a own ret K M St (polynomial_with i init es z a own (system_refusal i a ret K M))) \/
  exists fresh, returned_read i init es z a own (fun v => Leave (ret (CReturn v)))
    (Automatic a::K) ((a,fresh)::M) size allocation_exit.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * End Table Path. intros * Seen Builder Links Empty Resume Facts Here.
  destruct (constraint_loop_reads i init es z a Ready Ow Fit Earlier Prior r b site u rho cmd J held mem
    End Table Path own ret K M bound size k F L n ds limits G cl env places cs Seen Builder Links Empty Resume Facts Here)
    as [Done|[[[Wait [Old _]]|More]|Out]].
  - now left.
  - right. left. left. exact (conj (proj1 Wait) Old).
  - right. left. now right.
  - right. now right.
Qed.

(* Classify a table reached by this invocation, before resuming the
   suspended execution of the checker. *)
Definition after_reading i init es z a (next : Prop) :=
  (resumed_miss i init es z a /\ exists ty, root ty <> a /\
    expression_started i init es z a ty (Nat.pred fuel_bound) Linear.empty /\ next) \/
  exists prefix entry suffix arm site picks own held F resume L n,
    let cmd := impossible_call a resume in let call := at_host i picks own held cmd F in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\
    snd entry = (A.outside arm site call,0) /\ runs entry suffix z /\
    client_at i call (picks,Running cmd F (State L n)) /\
    (exists ds limits G r St, NativeKernelLinear.builder_at L a ds limits G r St) /\
    (pending_expression i init es z \/ after_constraint i init es z a (polynomial_request i init es z a)).

Definition pending_builder i init es z held mem :=
  exists a, declaration_path i init es z (src held mem) a /\
    first_builder_call i init es z a /\ after_reading i init es z a
      (literal_request [] i init es z a \/ factor_request [] i init es z a).

(* The witness for a pending read and its return address belong to the
   very same entry. In particular a constraint prefix does not create
   a fresh Builder or change the surrounding handler. *)
Definition reading_for_with (pending : Prop) i init es z a own ret K N size (next : Prop)
    (steps : list Certificate.constraint -> Prop) :=
  (exists cl ty since, root ty <> a /\
    miss_at i init es z a own ret (Automatic a::K) ((a,cl)::N) size ty
      (Nat.pred fuel_bound) Linear.empty since /\
    expression_under i init es z a ty (Nat.pred fuel_bound) Linear.empty
      (fun who n F L => who = own /\
       failed_lookup (actual i) n F L ret (Automatic a::K) ((a,cl)::N) /\ value_frame a n F L) /\
    next) \/
  exists prefix entry suffix arm site picks held F resume L n,
    let cmd := impossible_call a resume in let call := at_host i picks own held cmd F in
    es = prefix ++ suffix /\ runs (initial i init) prefix entry /\
    snd entry = (A.outside arm site call,0) /\ runs entry suffix z /\
    client_at i call (picks,Running cmd F (State L n)) /\
    (exists ds limits G r St, NativeKernelLinear.builder_at L a ds limits G r St) /\
    (pending /\ older_dispatch i init es a /\ reads_from i init a (List.length es) \/
     resumed_constraint i init es z a /\ after_constraint_from i init es z a own ret K N Linear.empty
       steps).

Definition reading_for i init es z a :=
  reading_for_with (pending_query i init es z /\ incoming_tree i init es a) i init es z a.

Definition reading_at i init es z a own ret K N size next :=
  reading_for i init es z a own ret K N size next
    (polynomial_with i init es z a own (system_refusal i a ret K N)).

Lemma reading_map : forall i init es z a own ret K N size (P Q : Prop),
  (P -> Q) -> reading_at i init es z a own ret K N size P ->
  reading_at i init es z a own ret K N size Q.
Proof.
  intros * Step [(cl & ty & since & Apart & Miss & Read & Next)|Scan];[left|now right].
  exists cl,ty,since. exact (conj Apart (conj Miss (conj Read (Step Next)))).
Qed.

Lemma reading_position : forall i init es z a own ret K N size next,
  reading_at i init es z a own ret K N size next -> after_reading i init es z a next.
Proof.
  intros * [(cl & ty & since & Apart & Miss & Read & Next)|
    (pre & x & tail & arm & site & picks & held & F & k & L & n & Cut & Start & At & Run & View & Model & Scan)].
  - left. split;[do 9 eexists;exact Miss|]. exists ty. split;[exact Apart|]. split;[|exact Next].
    destruct Read as (prefix & x & tail & tau & who & held & F & M & key & term & n & f & w & sign & t &
      ds & limits & G & d & Cut & Beg & Rest & Low & Time & Model & Valid & Key & Norm & Ty & Empty & _ & Run).
    exists prefix,x,tail,tau,who,held,F,M,key,term,n,f,w,sign,t,ds,limits,G,d.
    do 11 (split;[assumption|]). exact (conj (conj I I) Run).
  - right. exists pre,x,tail,arm,site,picks,own,held,F,k,L,n.
    split;[exact Cut|]. split;[exact Start|]. split;[exact At|]. split;[exact Run|].
    split;[exact View|]. split;[exact Model|]. destruct Scan as [[[[Wait _] _] _]|[Done More]];[now left|].
    right. split;[exact Done|]. exists own,ret,K,N.
    exact (after_constraint_map _ _ _ _ _ _ _ _ _ _ _ _ (polynomial_raw i init es z a own _) More).
Qed.

Definition builder_finish i init es z a own ret K N size :=
  (exists cl, rejected_read i init es z a own ret (Automatic a::K) ((a,cl)::N) size) \/
  exists cl, returned_read i init es z a own (fun v => Leave (ret (CReturn v)))
    (Automatic a::K) ((a,cl)::N) size allocation_exit.

Definition invocation_before i init es a size :=
  exists pre x, runs (initial i init) pre x /\ List.length pre = size /\
    size <= List.length (es : list event) /\ NativeUnrTableRouting.clock x <= a.

Definition invocation_at i init es z a size :=
  invocation_before i init es a size /\
  exists prefix entry suffix picks own h args k K,
    let start := at_host i picks own h (Invoke system_variant args k) K in
    es = prefix ++ suffix /\ List.length prefix = size /\
    runs (initial i init) prefix entry /\ runs entry suffix z /\
    on_client entry start /\
    forall pre y rest p, es = pre ++ rest -> runs (initial i init) pre y ->
      calling (snd y) = Some p -> NativeUnrTableRouting.clock y <= a ->
      List.length pre < size.

Definition pending_during i init es z held mem (history : nat -> Prop) (Q : Prop) :=
  exists a own ret K N size, declaration_path i init es z (src held mem) a /\
    first_builder_call i init es z a /\
    reading_at i init es z a own ret K N size (polynomial_with i init es z a own (system_refusal i a ret K N) []) /\
    invocation_at i init es z a size /\ (older_dispatch i init es a -> history size) /\
    (builder_finish i init es z a own ret K N size -> Q).

Definition pending_at i init es z held mem := pending_during i init es z held mem (fun _ => True).

Lemma pending_history : forall i init es z held mem (old new : nat -> Prop) (P Q : Prop),
  (forall size, old size -> new size) -> (P -> Q) -> pending_during i init es z held mem old P ->
  pending_during i init es z held mem new Q.
Proof.
  intros * Past Next (a & own & ret & K & N & size & Path & First & Read & Before & Prior & Done).
  exists a,own,ret,K,N,size. split;[exact Path|]. split;[exact First|]. split;[exact Read|].
  exact (conj Before (conj (fun writing => Past size (Prior writing)) (fun finished => Next (Done finished)))).
Qed.

Lemma pending_widen : forall i init es z held mem (P Q : Prop),
  (P -> Q) -> pending_at i init es z held mem P -> pending_at i init es z held mem Q.
Proof.
  intros * Next. exact (pending_history _ _ _ _ _ _ (fun _ => True) (fun _ => True) P Q (fun _ h => h) Next).
Qed.

Lemma pending_forget : forall i init es z held mem Q,
  pending_at i init es z held mem Q -> pending_builder i init es z held mem.
Proof.
  intros * (a & own & ret & K & N & size & Path & First & Read & _).
  exists a. split;[exact Path|]. split;[exact First|].
  exact (reading_position _ _ _ _ _ _ _ _ _ _ _ (reading_map _ _ _ _ _ _ _ _ _ _ _ _
    (polynomial_raw i init es z a own _ []) Read)).
Qed.

Lemma read_with_replies : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix x start armed entry replies first route own ret K N r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  runs (initial i init) prefix x ->
  snd x = (A.Point (armed,AtClient entry start) start [] replies,0) ->
  NativeUnrTableRouting.clock x <= a -> host_walk start route first ->
  (exists post, es = prefix ++ post /\ runs x post z) ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a ->
  forall (wrap : list NativeUnrMachine.frame -> NativeCxxLogic.heap -> cell -> Prop -> Prop)
     (keep : list NativeUnrMachine.frame -> NativeCxxLogic.heap -> Prop),
  (forall F L cl (P : Prop), wrap F L cl P -> P /\ keep F L) ->
  (exists bound, operation_with wrap i first own a ret K N Linear.empty (remaining_facts a N bound)) ->
  read_origin i init (List.length es) (fst r) cmd (src held mem) \/
  reading_at i init es z a own ret K N (List.length prefix) (first_builder_call i init es z a ->
    polynomial_with i init es z a own keep [] \/
    exists cl, rejected_read i init es z a own ret (Automatic a::K) ((a,cl)::N) (List.length prefix)) \/
  (exists cl, rejected_read i init es z a own ret (Automatic a::K) ((a,cl)::N) (List.length prefix)) \/
  exists cl, returned_read i init es z a own (fun v => Leave (ret (CReturn v)))
    (Automatic a::K) ((a,cl)::N) (List.length prefix) allocation_exit.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Start Here Time Walk (post & Split & Tail) End Table Path wrap keep Save Operation.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct Operation as [bound Operation].
  destruct Operation as
    [(events & picks & out & L & key & t & w & sign & F & next0 & Move & Back & Cache & Valid & Key & cl & Prepared)|
     (events & picks & out & L & n & F & resume & Move & Back & Model)].
  - destruct (lookup_position i init es z a Ready Ow Fit Earlier prefix x (route ++ events)
      start armed entry replies picks own out F next0 key w sign t L r b site u rho cmd J held mem
      Start Here Time (walks_together _ _ _ Walk _ _ Move) (ex_intro _ post (conj Split Tail))
      Back Cache Valid Key End Table Path) as [Done|Lookup];[now left|].
    destruct Lookup as (pre & y & e & rest & EqRun & Run & After & AtLookup & Len & Reads).
    destruct (Save _ _ _ _ Prepared) as [Lookup Keep].
    destruct (polynomial_at_lookup _ _ _ _ _ Ready Ow Fit Earlier Prior
      pre y e rest picks own out F next0 key w sign t L rho held mem cmd J ret (Automatic a::K) ((a,cl)::N)
      (List.length prefix) (Nat.pred fuel_bound) Linear.empty EqRun Run After AtLookup Call Back Cache Valid Key Len
      Lookup Reads keep Keep) as [Done|(ty & Away & Miss & Progress)].
    + rewrite End in Done. now left.
    + right. destruct Progress as [Exit|[Read Next]].
      * right. left. exists cl. now apply system_read.
      * left. left. exists cl,ty,(List.length pre). split;[exact Away|]. split;[exact Miss|].
        split;[exact Read|]. intro Builder.
        destruct (Next [] eq_refl eq_refl (links_at_entry _ _ _ _ _ Builder)) as [Live|Fail].
        -- now left.
        -- right. exists cl. now apply system_read.
  - destruct Model as (ds1 & lm1 & G1 & cl1 & Current & Builder & Links & Empty & env & places & Resume & Remaining).
    pose proof (walks_together _ _ _ Walk _ _ Move) as Both.
    assert (At : on_client x start) by (exists entry;now rewrite Here).
    destruct (to_next_call _ _ _ Both _ _ _ _ Tail At Call) as (pt & rest & Parts & Head & After & AtBegin).
    destruct (client_state i init prefix x Start start At) as (flag & old & number & Base).
    assert (Zero : number = 0) by (rewrite Here in Base;now injection Base). subst number.
    destruct (client_gap _ _ _ Both _ _ _ _ Base Head) as (_ & arm & site0 & AtCall).
    assert (Cut : es = (prefix ++ route ++ events) ++ rest) by now rewrite Split,Parts,app_assoc.
    pose proof (routed_join _ _ _ _ _ Start Head) as Begin.
    assert (Model : exists ds limits G r St, NativeKernelLinear.builder_at L a ds limits G r St)
      by (do 5 eexists;exact Current).
    destruct (impossible_with_reads i init es z a Ready Ow Fit Earlier Prior
      (prefix ++ route ++ events) pt rest arm site0 picks own out F resume L n r b site u rho cmd J held mem
      Cut Begin AtCall After Back End Table Model) as [Done|Next];[now left|].
    assert (Progress : read_origin i init (List.length es) (fst r) cmd (src held mem) \/
      ((pending_query i init es z /\ incoming_tree i init es a) /\ older_dispatch i init es a /\ reads_from i init a (List.length es) \/ resumed_constraint i init es z a /\
       after_constraint_from i init es z a own ret K N Linear.empty (polynomial_with i init es z a own (system_refusal i a ret K N))) \/
      exists cl, returned_read i init es z a own (fun v => Leave (ret (CReturn v)))
        (Automatic a::K) ((a,cl)::N) (List.length (prefix ++ route ++ events)) allocation_exit).
    { assert (Reads : reads_from i init a (List.length (prefix ++ route ++ events))).
      { rewrite length_app. exact (client_reads _ _ _ _ _ _ _ _ Start At Both
          (reads_before_birth _ _ _ Ready Ow Fit Earlier _ _ _ Start ltac:(rewrite Split,length_app;lia) Time)). }
      destruct Next as [[Wait ThroughScan]|Returned].
      { right. left. left. exact (conj Wait (conj (pending_before_birth _ _ _ _ _ (proj1 (proj1 Wait)) (ThroughScan Reads)) (ThroughScan Reads))). }
      destruct (constraint_loop_reads i init es z a Ready Ow Fit Earlier Prior r b site u rho cmd J held mem
        End Table Path own ret K N bound _ resume F L n ds1 lm1 G1 cl1 env places []
        Reads Builder Links Empty Resume Remaining Returned) as [Done|[[Wait|More]|Exit]].
      - now left.
      - right. left. now left.
      - right. left. right. split;[do 6 eexists;exact Returned|]. exact More.
      - right. now right. }
    destruct Progress as [Done|[Reached|Fail]].
    + now left.
    + right. left. right. exists (prefix ++ route ++ events),pt,rest,arm,site0,picks,out,F,resume,L,n.
      exact (conj Cut (conj Begin (conj AtCall (conj After (conj Back (conj Model Reached)))))).
    + right. right. right.
      destruct Fail as (new & pre & x0 & tail & tau & h & tick & answer & Eq & Run & Rest & Less & Last).
      exists new,pre,x0,tail,tau,h,tick,answer. split;[exact Eq|]. split;[exact Run|]. split;[exact Rest|].
      split;[rewrite length_app in Less;lia|exact Last].
Qed.

Lemma read_on_stack : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix x start armed entry replies first route own ret K N r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  runs (initial i init) prefix x ->
  snd x = (A.Point (armed,AtClient entry start) start [] replies,0) ->
  NativeUnrTableRouting.clock x <= a -> host_walk start route first ->
  (exists post, es = prefix ++ post /\ runs x post z) ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a ->
  first_operation i first own a ret K N ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
  reading_at i init es z a own ret K N (List.length prefix) (first_builder_call i init es z a ->
    (literal_request [] i init es z a \/ factor_request [] i init es z a) \/
    exists cl, rejected_read i init es z a own ret (Automatic a::K) ((a,cl)::N) (List.length prefix)) \/
  (exists cl, rejected_read i init es z a own ret (Automatic a::K) ((a,cl)::N) (List.length prefix)) \/
  exists cl, returned_read i init es z a own (fun v => Leave (ret (CReturn v)))
    (Automatic a::K) ((a,cl)::N) (List.length prefix) allocation_exit.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Start Here Time Walk Tail End Table Path Operation.
  destruct (read_with_replies i init es z a Ready Ow Fit Earlier Prior
    prefix x start armed entry replies first route own ret K N r b site u rho cmd J held mem
    Start Here Time Walk Tail End Table Path (fun _ _ _ (H : Prop) => H) (fun _ _ => True)
    (fun _ _ _ _ H => conj H I) Operation) as [[Done _]|[Pending|Exit]];[now left|right;left|right;now right].
  refine (reading_map _ _ _ _ _ _ _ _ _ _ _ _ _ Pending).
  intros More First. destruct (More First) as [Found|Fail];[left;exact (polynomial_raw _ _ _ _ _ _ _ _ Found)|now right].
Qed.

Lemma read_position : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall prefix x start armed entry replies first route own ret K N r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  runs (initial i init) prefix x ->
  snd x = (A.Point (armed,AtClient entry start) start [] replies,0) ->
  NativeUnrTableRouting.clock x <= a -> host_walk start route first ->
  (exists post, es = prefix ++ post /\ runs x post z) ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a ->
  first_operation i first own a ret K N ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/
  after_reading i init es z a (first_builder_call i init es z a ->
    (literal_request [] i init es z a \/ factor_request [] i init es z a) \/
    exists cl, rejected_read i init es z a own ret (Automatic a::K) ((a,cl)::N) (List.length prefix)) \/
  (exists cl, rejected_read i init es z a own ret (Automatic a::K) ((a,cl)::N) (List.length prefix)) \/
  exists cl, returned_read i init es z a own (fun v => Leave (ret (CReturn v)))
    (Automatic a::K) ((a,cl)::N) (List.length prefix) allocation_exit.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Start Here Time Walk Tail End Table Path Operation.
  destruct (read_on_stack i init es z a Ready Ow Fit Earlier Prior
    prefix x start armed entry replies first route own ret K N r b site u rho cmd J held mem
    Start Here Time Walk Tail End Table Path Operation) as [Done|[Pending|Exit]];[now left| |right;now right].
  right. left. exact (reading_position _ _ _ _ _ _ _ _ _ _ _ Pending).
Qed.

From CppL Require Import NativeUnrTableVariableReturn
  NativeUnrTablePickedDivisions NativeUnrTablePathReturn NativeUnrTableIndexGuard NativeUnrTableClientPath.

Lemma between_prefixes : forall x es y, runs x es y ->
  forall fs z post suffix, runs x fs z ->
  List.length es <= List.length fs -> es ++ post = fs ++ suffix ->
  exists events, post = events ++ suffix /\ runs y events z.
Proof.
  intros x es y Run. induction Run as [x|x j v es y One Tail IH];intros fs z post suffix Other Len Same.
  - exists fs. exact (conj Same Other).
  - inversion Other as [|u e w hs t Step More];subst;[inversion Len|].
    rewrite One in Step. injection Step as <- <-.
    apply (IH hs z post suffix More (le_S_n _ _ Len)). now injection Same.
Qed.

Lemma resume_answer_for : forall obj i z a own ret handler M n k K rows locals cl
    x post dest ds limits G Fs P before entry rest picks held d answer,
  let leave := fun v => Leave (ret (CReturn v)) in
  let F := Automatic a::system_stack handler n k K in
  let L := (a,cl)::system_cells M n rows locals in
  let final := response_point (actual i) picks own held leave F answer 0 in
  n < a -> calling (snd z) = Some dest ->
  system_reply ret -> (forall e, NativeCxxLogic.only_allocation e -> handler e = None) ->
  post = before ++ rest -> runs x before entry -> runs entry rest z -> a < d ->
  on_client entry final -> client_at i final (picks,ends leave F (State L d) answer) ->
  allocation_exit answer -> result_for obj ds limits G Fs P answer ->
  exists fs mid suffix tau out tick result,
    let final := response_point (actual i) tau own out k K result 0 in
    post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
    on_client mid final /\ client_at i final (tau,ends k K (State M tick) result) /\
    n < tick /\ result_for obj ds limits G Fs P result.
Proof.
  intros * Early Call Reply Catch Parts Head Tail Late At Seen Only Result.
  assert (Text : passage (actual i) [] (ends leave F (State L d) answer) (ends k K (State M d) answer)).
  { pose proof (system_return (actual i) handler n k K ret M rows locals d answer Reply Catch
      ltac:(intros e ->;exact Only)) as Back.
    unfold leave,F,L. destruct answer;[apply pass_leave|apply pass_drop];exact Back. }
  set (origin := (picks,ends leave F (State L d) answer)).
  destruct (response_progress i origin [] (turn (actual i)) picks own held leave F L d answer k K
    (State M d) answer [] ltac:(apply keep_course;[constructor|destruct answer;intros [Lost|Lost];discriminate])
    Seen Text) as (steps & events & live & _ & _ & After & _ & End).
  destruct (to_next_call _ _ _ After _ _ _ _ Tail At Call)
    as (y & suffix & More & Skip & Rem & There).
  exists (before ++ events),y,suffix,picks,live,d,answer.
  split;[now rewrite Parts,More,app_assoc|].
  split;[exact (routed_join _ _ _ _ _ Head Skip)|]. split;[exact Rem|].
  split;[exact There|]. split;[exact End|]. split;[lia|exact Result].
Qed.

Lemma resume_answer : forall i z a own ret handler M n k K rows locals cl
    x post dest ds limits G Fs P before entry rest picks held d answer,
  let leave := fun v => Leave (ret (CReturn v)) in
  let F := Automatic a::system_stack handler n k K in
  let L := (a,cl)::system_cells M n rows locals in
  let final := response_point (actual i) picks own held leave F answer 0 in
  n < a -> calling (snd z) = Some dest ->
  system_reply ret -> (forall e, NativeCxxLogic.only_allocation e -> handler e = None) ->
  post = before ++ rest -> runs x before entry -> runs entry rest z -> a < d ->
  on_client entry final -> client_at i final (picks,ends leave F (State L d) answer) ->
  allocation_exit answer -> system_result ds limits G Fs P answer ->
  exists fs mid suffix tau out tick result,
    let final := response_point (actual i) tau own out k K result 0 in
    post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
    on_client mid final /\ client_at i final (tau,ends k K (State M tick) result) /\
    n < tick /\ system_result ds limits G Fs P result.
Proof. exact (resume_answer_for system_object). Qed.

Lemma resume_rejection : forall i init es z a own ret handler M n k K rows locals cl
    prefix x post dest ds limits G Fs P,
  es = prefix ++ post -> runs (initial i init) prefix x ->
  n < a -> calling (snd z) = Some dest ->
  system_reply ret -> (forall e, NativeCxxLogic.only_allocation e -> handler e = None) ->
  rejected_read i init es z a own ret (Automatic a::system_stack handler n k K)
    ((a,cl)::system_cells M n rows locals) (List.length prefix) ->
  exists fs mid suffix tau out d answer,
    let final := response_point (actual i) tau own out k K answer 0 in
    post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
    on_client mid final /\ client_at i final (tau,ends k K (State M d) answer) /\
    n < d /\ emitted_result ds limits G Fs P answer.
Proof.
  intros * Split Start Early Call Reply Catch
    (pre & entry & rest & picks & held & d & answer & Cut & Beg & Tail & Len & Late & At & Seen & Only & Result).
  destruct (between_prefixes _ _ _ Start _ _ post rest Beg Len (eq_trans (eq_sym Split) Cut))
    as (before & Parts & Head).
  exact (resume_answer_for NativeKernelLinearSystemMain.emitted_system i z a own ret handler M n k K rows locals cl x post dest ds limits G Fs P
    before entry rest picks held d answer Early Call Reply Catch Parts Head Tail Late At Seen Only
    (refusal_result _ _ _ _ _ _ (fun facts => Result ds limits G facts P))).
Qed.

(* A Builder that returns before a member operation resumes the actual
   caller. In the remaining branch the first operation is on this path. *)
Theorem system_read_since : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k K pc pl goal ds limits G Fs P
    q f sp before rest v t r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  let returned :=
    (exists fs mid suffix tau out d answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M d) answer) /\
     n < d /\ emitted_result ds limits G Fs P answer) in
  returned \/ builder_at_request i init es z held mem cmd /\
    (receivers_before i init (List.length es) ->
      returned \/ read_origin i init (List.length es) (fst r) cmd (src held mem) \/
      pending_during i init es z held mem
        (fun size => size = List.length prefix /\ ~host_walk (B.initial i init) prefix first) returned).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail End Table Context Limits Locals Origin
    Window Goal Valid Bound Facts.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Split,length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  assert (Base : B.observes i first d) by exact (proj1 View).
  pose proof (NativeUnrTableReceivers.running_source i sigma own h c K d Base) as Eq. subst d.
  assert (Client : B.client_at i first (sigma,Running c K (src own h))).
  { destruct Base as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct (checked_system_path i init pi sigma own h k K M n pc pl goal ds limits G Fs P
    q f sp before rest v t Ready Ow Fit Past Client Context Limits Locals Origin Window Goal Valid Bound Facts)
    as (policy & full & tau & out & d & answer & Later & Good & _ & _ & _ & Seen & Branch).
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct Branch as [(fs & Run)|(fs & tau0 & held0 & state0 & frames & context & limit & ps & goal0 &
    facts & ret & addr & offset & count & fc & fl & N & clock & Walk & At & ReadC & ReadS & ReadL)].
  - left.
    destruct (to_next_call _ _ _ Run _ _ _ _ Tail (ex_intro _ entry eq_refl) Call)
      as (mid & suffix & Parts & Skip & Suffix & Arrived).
    exists fs,mid,suffix,tau,out,d,answer.
    exact (conj Parts (conj Skip (conj Suffix (conj Arrived (conj Seen (conj Later Good)))))).
  - set (a := S (S (S (S clock)))).
    destruct ReadL as (ReadL & Owner & Store & Since & ReturnTo & (handler & Frames & Handles) &
      ds0 & lim0 & G0 & Fs0 & P0 & sp0 & before0 & rest0 & v0 & t0 &
      AtContext & AtLimits & Locals0 & Rows & Orig & Window0 & Goal0 & Size & Ok & Limit & Sizes & All).
    destruct (declaration_at_request i init es z Ready Ow Fit Earlier prefix x post first tau0 held0 state0
      frames context limit ps goal0 facts arithmetic_kind None (after_builder arithmetic_kind) ret
      addr offset count fc fl N clock fs r b site u rho cmd J held mem Split Start Tail
      (ex_intro _ entry eq_refl) Walk At ReadC ReadS ReadL End Table) as (Path & Initial & pi0 & Reached0).
    destruct (dispatch_builder i init pi0 (turn (actual i)) tau0 held0 state0 ret frames N clock
      context limit ps goal0 facts addr offset count ds0 lim0 G0 sp0 before0 Fs0 rest0 v0 t0
      Ready Ow Fit Reached0 At AtContext AtLimits Locals0 ReadS Rows Orig Window0)
      as (Builder & Links & places & k0 & _ & h0 & Len & Points & Answer & _ & _ & Here & route & Go).
    assert (Early : root goal0 < a).
    { pose proof (NativeCxxLogic.fetch_root _ _ _ _ Goal0
        (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ At)). unfold a. lia. }
    pose proof (fun j l R A B => proj2 (Points j l R A B)) as Found.
    set (cell := Cell 0 (NativeUnrTableBuilder.empty_builder context limit addr offset count)).
    assert (Empty : fetch ((a,cell)::N) (field a F_values_) = Some (map_value NativeUnrTableStored.T_values [])).
    { unfold cell,fetch. cbn [root NativeCxxValue.member at_cell lookup]. now rewrite Nat.eqb_refl. }
    destruct (facts_before_member i held0 ret frames N a context limit ps goal0 facts
      ds0 lim0 G0 Linear.empty Fs0 P0 cell (List.length places) Ow Fit Goal0 Early Size Ok Sizes All Builder Links Empty
      places 0 tau0 h0 k0 (S a) (Nat.le_refl _) Len Found (Nat.lt_succ_diag_r a) Answer Here)
      as [(events & picks & finish & L & tick & result & Exit & AtEnd & Late & Only & cl & Cells)|NextOperation].
    { subst held0 frames N L.
      destruct (leaving_system i init pi sigma own h k K M n pc pl goal ds limits G Fs P
        q f sp before rest v t a ret handler ((fs ++ route) ++ events) picks finish cl tick result
        Ready Ow Fit Past Client Context Limits Locals Origin Window Goal Valid Bound Facts
        ReturnTo Handles (NativeUnrTableArguments.walks_together _ _ _
          (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Go) _ _ Exit) AtEnd Only)
        as (Result & path & final & Back & Last).
      left. destruct (to_next_call _ _ _ Back _ _ _ _ Tail (ex_intro _ entry eq_refl) Call)
        as (mid & suffix & Parts & Skip & Suffix & Arrived).
      exists path,mid,suffix,picks,final,tick,result.
      split;[exact Parts|]. split;[exact Skip|]. split;[exact Suffix|]. split;[exact Arrived|].
      split;[exact Last|]. split;[unfold a in Late;lia|exact Result]. }
    right.
    pose proof (ex_intro (fun bound => first_operation_for i
      (at_host i tau0 held0 h0 (builder_request a goal0 places k0) (Automatic a::frames)) held0 a ret frames N
      Linear.empty (remaining_facts a N bound)) (List.length places) (operation_entry _ _ _ _ _ _ _ _ _ NextOperation)) as Operation.
    destruct (builder_choice N a goal0 Fs0 P0 places 0 k0 Goal0 Early Size Ok Sizes All Len Found)
      as (refute & argument & Q & Choice & Read & Low & FitsQ & OkQ & Which).
    destruct (to_next_call _ _ _ (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Go)
      _ _ _ _ Tail (ex_intro _ entry eq_refl) Call) as (mid & rest1 & Parts & Skip & Suffix & Arrived).
    assert (FirstCall : first_builder_call i init es z a).
    { exists Q,(prefix ++ (fs ++ route)),mid,rest1,tau0,held0,h0,frames,k0,context,limit,ps,goal0,facts,ret,
        addr,offset,count,N,ds0,lim0,G0,Fs0,P0,places,refute,argument.
      split;[now rewrite Split,Parts,app_assoc|].
      split;[exact (routed_join _ _ _ _ _ Start Skip)|]. split;[exact Suffix|].
      rewrite <- Choice. split.
      { exists prefix,x,first,armed,entry,(fs ++ route),replies.
        split;[reflexivity|]. split;[exact Start|]. split;[reflexivity|]. split;[unfold a;lia|].
        exact (conj Skip (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Go)). }
      split;[exact Arrived|]. split;[exact Here|].
      split;[exact Builder|]. split;[exact Links|].
      split;[cbn [born memory next];now rewrite NativeCxxLogic.fetch_there by lia|].
      split;[exact Low|]. split;[exact FitsQ|]. split;[exact OkQ|]. split;[reflexivity|].
      split;[exact Answer|]. split;[exact Goal0|]. split;[exact Early|].
      split;[exact Size|]. split;[exact Ok|]. split;[exact Limit|].
      exact (conj Sizes (conj All (conj Len (conj Found (conj Operation Which))))). }
    split.
    2: { intro Prior.
         lazymatch goal with |- ?returned \/ _ =>
           assert (Resume : builder_finish i init es z a held0 ret frames N (List.length prefix) -> returned)
         end.
         { intros [(cl & Exit0)|(cl & Return)];subst held0 frames N.
           - exact (resume_rejection i init es z a own ret handler M n k K rows locals cl
               prefix x post dest ds limits G Fs P Split Start ltac:(unfold a;lia) Call ReturnTo Handles Exit0).
           - destruct Return as (pre & y & suffix & picks & live & tick & result & Cut & Beg & Rest &
               Len0 & Late & [place There] & Live & Only).
             destruct (between_prefixes _ _ _ Start _ _ post suffix Beg Len0 (eq_trans (eq_sym Split) Cut))
               as (path & Parts0 & Run).
             refine (resume_answer_for NativeKernelLinearSystemMain.emitted_system i z a own ret handler M n k K rows locals cl x post dest ds limits G Fs P
               path y suffix picks live tick result ltac:(unfold a;lia) Call ReturnTo Handles Parts0 Run Rest Late
               ltac:(exists place;now rewrite There) Live Only _).
             destruct (NativeUnrTableCacheOrigin.source_interval i init (List.length es) Ready Earlier
               x path y Run prefix pi _ Start ltac:(rewrite Split,Parts0,!length_app;lia) Past View)
               as (policy0 & events0 & last & _ & Interval & Seen0).
             set (leave := fun v => Leave (ret (CReturn v))) in *.
             set (F := Automatic a::system_stack handler n k K) in *.
             set (L := (a,cl)::system_cells M n rows locals) in *.
             assert (Last : last = (picks,ends leave F (State L tick) result)).
             { rewrite There in Seen0.
               refine (single_view i (A.outside false place (response_point (actual i) picks own live leave F result 0),0)
                 last _ eq_refl _ Seen0 _).
               - destruct result;reflexivity.
               - destruct Live as (Raw & Track & _).
                 destruct result;exact (conj eq_refl (conj Ow (conj Fit (conj Raw Track)))). }
             subst last.
             refine (scoped_system i sigma own h k K M n pc pl goal ds limits G Fs P q f sp before rest v t
               a ret handler policy0 events0 picks cl tick result Ow Client Context Limits Locals Origin Window
               Goal Valid Bound Facts ReturnTo Handles _ Only).
             apply keep_course;[exact Interval|destruct result;intros [Lost|Lost];discriminate]. }
         destruct (read_with_replies i init es z a Ready Ow Fit Earlier Prior prefix x first armed entry replies
           _ (fs ++ route) held0 ret frames N r b site u rho cmd J held mem
           Start eq_refl ltac:(unfold a;lia)
           (walks_together _ _ _ Walk _ _ Go) (ex_intro _ post (conj Split Tail)) End Table Path
           (fun F L cl (H : Prop) => H /\ refusal_after (actual i) a F L ret (Automatic a::frames) ((a,cl)::N) (Nat.pred fuel_bound) /\
             exists env pending, remaining_facts a N (List.length places) env pending /\
               next_operand_after (actual i) a F L
                 (system_exit (actual i) a ret (Automatic a::frames) ((a,cl)::N))
                 (system_pass (actual i) a ret (Automatic a::frames) ((a,cl)::N) env pending))
           (system_refusal i a ret frames N) (fun _ _ cl _ W =>
             conj (proj1 W) (ex_intro _ cl (conj (proj1 (proj2 W)) (ex_intro _ (List.length places) (proj2 (proj2 W))))))
           (ex_intro _ (List.length places) NextOperation))
           as [Origin0|[Pending0|Exit]];[right;now left| |left;exact (Resume Exit)].
         assert (Reading : reading_at i init es z a held0 ret frames N (List.length prefix)
              (polynomial_with i init es z a held0 (system_refusal i a ret frames N) []) \/
            exists cl, rejected_read i init es z a held0 ret (Automatic a::frames)
              ((a,cl)::N) (List.length prefix)).
         { destruct Pending0 as [(cell1 & ty1 & since & Apart1 & Miss1 & Read1 & Next1)|Scan];[|left;now right].
           destruct (Next1 FirstCall) as [Request|Exit];[|now right].
           left. left. exists cell1,ty1,since. exact (conj Apart1 (conj Miss1 (conj Read1 Request))). }
         destruct Reading as [Active|Failed].
         - right. right. exists a,held0,ret,frames,N,(List.length prefix).
           split;[exact Path|]. split;[exact FirstCall|]. split;[exact Active|]. split.
           2: { split;[|exact Resume]. intro Older. split;[reflexivity|]. intro PriorPath.
                exact (first_builder_fresh i init es a Ready Ow Fit Earlier _ _ _ _ _ _ _ _
                  (routed_join _ _ _ _ _ Start Skip)
                  (walks_together _ _ _ PriorPath _ _ (walks_together _ _ _ Walk _ _ Go))
                  Here Older). }
           split.
           { exists prefix,x. split;[exact Start|]. split;[reflexivity|]. split.
             - rewrite Split,length_app. lia.
             - unfold a. lia. }
           exists prefix,x,post,sigma,own,h,[RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals],k,K.
           refine (conj Split (conj eq_refl (conj Start (conj Tail (conj (ex_intro _ entry eq_refl) _))))).
           intros pre y rest2 p Cut Beg AtCall Age. apply Nat.nle_gt. intro After.
           destruct (between_prefixes _ _ _ Start _ _ post rest2 Beg After
             (eq_trans (eq_sym Split) Cut)) as (gap & EqGap & Step).
           destruct (client_state i init prefix x Start first (ex_intro _ entry eq_refl))
             as (flag & old & tick & Setup).
           assert (Nil : tick = 0) by (injection Setup;auto). subst tick.
           pose proof (setup_clock i init _ a Ready Ow Fit Earlier _ _ _ _ _ _ _ _ _ _ _ _ _
             Start Setup Skip (walks_together _ _ _ Walk _ _ Go) Here gap y p Step
             ltac:(rewrite Split,EqGap,!length_app;lia) AtCall) as Newer. lia.
         - left. exact (Resume (or_introl Failed)). }
    exists a. split;[exact Path|]. split;[exact FirstCall|].
    split.
    + intro Live. pose proof (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier (conj Path Live)) as Life.
      exact (proj1 (NativeUnrTableLastCache.builder_field _ _ _ _ _ _ Ready Ow Fit Earlier Life)).
    + split.
      * intros field_id p Safe Use. right. right. right. right. right. left.
        exists es,z,a,field_id. exact (conj eq_refl (conj eq_refl (conj (or_intror Path) (conj Safe Use)))).
      * intro Guard. right. exists es,z. exact (conj eq_refl (conj eq_refl (conj Path Guard))).
Qed.

Theorem system_read_until : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k K pc pl goal ds limits G Fs P
    q f sp before rest v t r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  let returned :=
    (exists fs mid suffix tau out d answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M d) answer) /\
     n < d /\ emitted_result ds limits G Fs P answer) in
  returned \/ builder_at_request i init es z held mem cmd /\
    (receivers_before i init (List.length es) ->
      returned \/ row_origin i init (List.length es) (fst r) cmd (src held mem) \/
      pending_at i init es z held mem returned).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail End Table Context Limits Locals Origin
    Window Goal Valid Bound Facts.
  destruct (system_read_since i init es z Ready Ow Fit Earlier
    prefix post previous armed entry replies sigma own h k K pc pl goal ds limits G Fs P
    q f sp before rest v t r b site u rho cmd J held mem Split Start Tail End Table Context Limits Locals
    Origin Window Goal Valid Bound Facts) as [Done|[Build More]];[now left|].
  right. split;[exact Build|]. intro Prior. destruct (More Prior) as [Done|[[Found _]|Active]];[now left|right;now left|].
  right. right. exact (pending_history _ _ _ _ _ _ _ (fun _ => True) _ _ (fun _ _ => I) (fun q => q) Active).
Qed.

Theorem system_read_with_emission : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k K pc pl goal ds limits G Fs P
    q f sp before rest v t r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  let returned :=
    (exists fs mid suffix tau out d answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M d) answer) /\
     n < d /\ emitted_result ds limits G Fs P answer) in
  returned \/ builder_at_request i init es z held mem cmd /\
    (receivers_before i init (List.length es) ->
      returned \/ row_origin i init (List.length es) (fst r) cmd (src held mem) \/
      pending_builder i init es z held mem).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail End Table Context Limits Locals Origin
    Window Goal Valid Bound Facts.
  destruct (system_read_until i init es z Ready Ow Fit Earlier
    prefix post previous armed entry replies sigma own h k K pc pl goal ds limits G Fs P
    q f sp before rest v t r b site u rho cmd J held mem Split Start Tail End Table Context Limits Locals
    Origin Window Goal Valid Bound Facts) as [Done|[Build More]];[now left|].
  right. split;[exact Build|]. intro Prior. destruct (More Prior) as [Done|[Found|Active]];[now left|right;now left|].
  right. right. exact (pending_forget _ _ _ _ _ _ _ Active).
Qed.

Theorem system_read_at_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k K pc pl goal ds limits G Fs P
    q f sp before rest v t r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  let returned :=
    (exists fs mid suffix tau out d answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M d) answer) /\
     n < d /\ system_result ds limits G Fs P answer) in
  returned \/ builder_at_request i init es z held mem cmd /\
    (receivers_before i init (List.length es) ->
      returned \/ row_origin i init (List.length es) (fst r) cmd (src held mem) \/
      pending_builder i init es z held mem).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail End Table Context Limits Locals Origin
    Window Goal Valid Bound Facts.
  pose proof (system_read_with_emission i init es z Ready Ow Fit Earlier
    prefix post previous armed entry replies sigma own h k K pc pl goal ds limits G Fs P
    q f sp before rest v t r b site u rho cmd J held mem Split Start Tail End Table Context Limits Locals
    Origin Window Goal Valid Bound Facts) as Result.
  destruct Result as [Done|[Build More]].
  2: right; split;[exact Build|]; intro Prior; destruct (More Prior) as [Done|Other];[|now right].
  all: left; destruct Done as (fs & mid & suffix & tau & out & d & answer & Eq & Head & Run & At & Seen & Later & Good).
  all: exists fs,mid,suffix,tau,out,d,answer.
  all: exact (conj Eq (conj Head (conj Run (conj At (conj Seen (conj Later (output_result _ _ _ _ _ _ Good))))))).
Qed.

Theorem system_at_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k K pc pl goal ds limits G Fs P
    q f sp before rest v t r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let rows := VSpan sp (List.length before) (List.length Fs) in
  let locals := VSpan q f (List.length G) in
  let c := system_call pc rows goal pl locals k in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  NativeKernelLinearSystem.span_argument M (RVal locals) G ->
  NativeKernelLinearSystemMain.fact_origin M sp v ->
  NativeKernelLinearSystemMain.fact_window True sp v t before (map enc_of_prop Fs) rest ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length Fs) -> every NativeKernelTrees.prop_fits Fs ->
  (exists fs mid suffix tau out d answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M d) answer) /\
     n < d /\ system_result ds limits G Fs P answer) \/
  builder_at_request i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail End Table Context Limits Locals Origin
    Window Goal Valid Bound Facts.
  destruct (system_read_at_request i init es z Ready Ow Fit Earlier
    prefix post previous armed entry replies sigma own h k K pc pl goal ds limits G Fs P
    q f sp before rest v t r b site u rho cmd J held mem Split Start Tail End Table Context Limits Locals
    Origin Window Goal Valid Bound Facts) as [Done|[Build _]];[now left|now right].
Qed.

From Stdlib Require Import String Bool.
From CppL Require Import NativeCxxSyntax NativeCxxParser NativeUnrLibrary NativeUnrTableArguments.
From CppL Require NativeUnrBufferFactSource NativeUnrBufferAgreement NativeUnrSource NativeUnrRun NativeUnrMarks.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation scope := NativeUnrBufferFactSource.under_scope.
Local Abbreviation text := (NativeUnrSource.eval kernel_names kernel_global kernel_layout kernel_tables marks scope).

Definition system_operands :=
  [EId "context" []; EId "facts" []; EId "proposition" []; EId "limits" []; EId "locals" []].
Definition translate_facts := ECall (EFunction 465) system_operands.

Fixpoint translation_sites (s : stmt) : list expr :=
  match s with
  | SSeq a b | SIf _ _ _ a b => translation_sites a ++ translation_sites b
  | SBlock a | STry a _ => translation_sites a
  | SDecl _ "system" (IEq x) => [x]
  | _ => []
  end.
Lemma system_operand_site :
  match kernel_function 321 with
  | Some f => match fn_body f with Some s => translation_sites s | _ => [] end
  | None => []
  end = [translate_facts].
Proof. vm_compute. reflexivity. Qed.

Lemma system_conversion : forall env pc a goal pl l R U V W X k,
  assoc "context" env = Some (LRef R pc) ->
  assoc "facts" env = Some (LObj U (at_cell a)) ->
  assoc "proposition" env = Some (LRef V goal) ->
  assoc "limits" env = Some (LRef W pl) ->
  assoc "locals" env = Some (LRef X (at_cell l)) ->
  text env translate_facts k =
    Invoke 92 [RLoc (at_cell a)] (fun facts => Invoke 92 [RLoc (at_cell l)] (fun locals =>
      Invoke system_variant [RLoc pc;facts;RLoc goal;RLoc pl;locals] k)).
Proof.
  intros * C A G L S. unfold translate_facts,system_operands.
  cbn [NativeUnrSource.eval].
  unfold NativeUnrSource.roles_in,NativeUnrSource.conversion_code,NativeUnrSource.handed.
  cbn [NativeUnrSource.eval
    NativeUnrSource.drops_self NativeUnrSource.object_class NativeUnrSource.resting
    NativeUnrSource.rests NativeUnrSource.variable_named filter].
  rewrite C,A,G,L,S. cbn [negb NativeUnrSource.object_class].
  unfold NativeUnrSource.variable_named,NativeUnrSource.rests. cbn [NativeUnrSource.resting].
  rewrite C,A,G,L,S. reflexivity.
Qed.

From CppL Require NativeUnrBufferBound NativeUnrBufferSimple.
Local Abbreviation returned_view a g xs := (RVal (VSpan (Place a (Some g) []) 0 (List.length xs))).
Lemma inside_restored : forall E sigma m c es ns h r v own out,
  bruns E (kernel_buffer E) c es ns (BStopped (Returned h r)) ->
  H.j_back (H.joint_of (member E) m) h r = Some (v,own,out) ->
  host_walk (E,(sigma,H.inside m c)) (es ++ [Action Control])
    (E,(sigma,H.PRunning (H.p_next m v) (H.p_frames m) own out)).
Proof.
  intros * Run Back. remember (BStopped (Returned h r)) as stop eqn:Final in Run.
  induction Run as [x|x e y fs notes z One Rest IH].
  - subst x. econstructor;[|constructor].
    unfold non_table_step,B.stepP,B.advance,H.ppace.
    cbn [at_table snd fst H.inside H.pstep H.pleave H.parranges]. now rewrite Back.
  - cbn [app]. econstructor;[|exact (IH Final)].
    destruct x;[| |discriminate One];
      unfold non_table_step,B.stepP,B.advance,H.ppace;
      cbn [at_table snd fst H.inside H.pstep H.pleave H.parranges];now rewrite One.
Qed.

Lemma inside_return : forall E sigma m c es ns h r v own,
  bruns E (kernel_buffer E) c es ns (BStopped (Returned h r)) ->
  H.j_back (H.joint_of (member E) m) h r = Some (v,own,h) ->
  host_walk (E,(sigma,H.inside m c)) (es ++ [Action Control])
    (E,(sigma,H.PRunning (H.p_next m v) (H.p_frames m) own h)).
Proof. intros. eapply inside_restored;eassumption. Qed.

Lemma span_route : forall E sigma own h k K a g t data xs cap,
  own a = true -> buffer_at E t a g data xs cap h ->
  exists es, host_walk (E,(sigma,H.PRunning (Invoke 92 [RLoc (at_cell a)] k) K own h)) es
    (E,(sigma,H.PRunning (k (returned_view a g xs)) K own h)).
Proof.
  intros * Own Buffer.
  set (m := H.Pending 92 [RLoc (at_cell a)] k K own h).
  destruct (NativeUnrBufferSimple.simple_marked _ _ _ NativeUnrBufferSimple.Span) as [Mark _].
  assert (Member : join own 92 [RLoc (at_cell a)] = H.JMember).
  { unfold join. rewrite Mark. assert (Whole : H.whole own (at_cell a) = true) by (unfold H.whole;cbn [root at_cell];now rewrite Own).
    cbn [Marks.mark_role]. now rewrite Whole. }
  assert (Joint : H.joint_of (member E) m =
    H.Joint (text_of 92 DSpan own h a t BReturn)
      (room_of (NativeUnrBufferMachine.header kernel_anatomy t data (List.length xs) cap))
      (fun h' r => option_map (fun v => (v,own,h')) (NativeUnrBufferAgreement.handed a g data (List.length xs) r))).
  { unfold H.joint_of,m. cbn [H.p_held H.p_store H.p_index H.p_args]. unfold member.
    rewrite Mark. cbn [root at_cell]. rewrite (proj1 Buffer).
    cbn [Marks.mark_role]. rewrite header_parts_header,Nat2Z.id. reflexivity. }
  destruct (NativeUnrBufferBound.ends _ _ _ _ _
    (NativeUnrBufferAgreement.span_agrees E E own t a g data xs cap h Own Buffer))
    as (gs & ns & h' & result & Run & _ & -> & r & -> & Hand & _).
  assert (Back : H.j_back (H.joint_of (member E) m) h r = Some (returned_view a g xs,own,h)).
  { rewrite Joint. cbn [H.j_back]. now rewrite Hand. }
  exists (Action Control :: gs ++ [Action Control]).
  refine (Move _ _ _ _ _ _ _ _ _ (inside_return E sigma m _ gs ns h r _ _ Run Back)).
  assert (Outside : table_member 92 = false) by (vm_compute;reflexivity).
  unfold non_table_step,B.stepP,B.advance,H.ppace.
  cbn [at_table calls_table snd fst H.inside H.pstep H.pperform H.parranges].
  rewrite Outside,Member. change (member E own h 92 [RLoc (at_cell a)]) with (H.joint_of (member E) m).
  now rewrite Joint.
Qed.

From CppL Require NativeUnrBufferSize NativeUnrBufferCalls NativeUnrBufferClient.

(* An unheld cell takes the ordinary marked entry. Its projection also
   uses the generation of the client cell, including for an empty vector. *)
Lemma ordinary_span : forall E sigma own h k K a g t xs,
  own a = false ->
  lookup a (memory (client h)) = Some (Cell g (VVec t xs)) ->
  host_walk (E,(sigma,H.PRunning (Invoke 92 [RLoc (at_cell a)] k) K own h))
    [Action Control; Action Access; Action Access; Action Control]
    (E,(sigma,H.PRunning (k (returned_view a g xs)) K own h)).
Proof.
  intros * Plain Read.
  destruct (NativeUnrBufferSimple.simple_marked _ _ _ NativeUnrBufferSimple.Span) as [Mark _].
  assert (Whole : H.whole own (at_cell a) = false).
  { unfold H.whole. cbn [root at_cell]. now rewrite Plain. }
  assert (Member : join own 92 [RLoc (at_cell a)] = H.JOutside).
  { unfold join. rewrite Mark. cbn [Marks.mark_role]. now rewrite Whole. }
  assert (Outside : table_member 92 = false) by (vm_compute; reflexivity).
  econstructor.
  { unfold non_table_step,B.stepP,B.advance,H.ppace.
    cbn [at_table calls_table snd fst H.pstep H.pperform H.parranges].
    rewrite Outside,Member. reflexivity. }
  rewrite (NativeUnrBufferCalls.entered_member _ _ _ Mark).
  cbv beta iota zeta delta [NativeUnrSource.member_program Marks.mark_role NativeUnrLibrary.into
    NativeUnrLibrary.sequel NativeUnrLibrary.load NativeUnrLibrary.part NativeUnrLibrary.done].
  econstructor.
  { unfold non_table_step,B.stepP,B.advance,H.ppace.
    cbn [at_table calls_table snd fst H.pstep H.pperform H.parranges].
    rewrite Whole. unfold NativeUnrBufferMachine.resolve.
    cbn [at_cell root]. rewrite Read,Plain.
    cbn [current version at_cell NativeUnrBufferMachine.spot_fetch].
    unfold fetch. cbn [at_cell root]. rewrite Read. reflexivity. }
  econstructor.
  { unfold non_table_step,B.stepP,B.advance,H.ppace.
    cbn [at_table calls_table snd fst H.pstep H.pperform H.parranges].
    cbn [contents calls_table H.pperform root at_cell]. rewrite Read. reflexivity. }
  econstructor; [reflexivity|constructor].
Qed.

Lemma current_span : forall E sigma own h k K a t xs,
  H.tidy E own h ->
  fetch (memory (src own h)) (at_cell a) = Some (VVec t xs) ->
  exists g es,
    let p := Place a (Some g) [] in
    fetch (memory (src own h)) p = Some (VVec t xs) /\
    host_walk (E,(sigma,H.PRunning (Invoke 92 [RLoc (at_cell a)] k) K own h)) es
      (E,(sigma,H.PRunning (k (RVal (VSpan p 0 (List.length xs)))) K own h)).
Proof.
  intros * Tidy Read. destruct (own a) eqn:Own.
  2: { unfold fetch in Read. cbn [root at_cell] in Read.
       rewrite (NativeUnrBufferClient.view_plain _ _ _ Own) in Read.
       destruct (lookup a (memory (client h))) as [[g v]|] eqn:At; [|discriminate].
       change (Some v = Some (VVec t xs)) in Read. injection Read as ->.
       exists g,[Action Control; Action Access; Action Access; Action Control].
       split;[|exact (ordinary_span E sigma own h k K a g t xs Own At)].
       unfold fetch. cbn [root]. rewrite (NativeUnrBufferClient.view_plain _ _ _ Own),At.
       cbn [current version generation]. now rewrite Nat.eqb_refl. }
  assert (Whole : H.whole own (at_cell a) = true) by (unfold H.whole;cbn [root at_cell];now rewrite Own).
  destruct (NativeUnrBufferSize.held_cell _ _ _ _ Tidy Whole)
    as [Bad|(t' & g & data & seq & cap & Buffer & Visible)].
  { rewrite Read in Bad. discriminate. }
  rewrite Read in Visible. injection Visible as <- <-.
  destruct (span_route E sigma own h k K a g t data xs cap Own Buffer) as (es & Steps).
  exists g,es. split;[|exact Steps]. cbn [root at_cell] in Buffer.
  unfold fetch. cbn [root]. rewrite (NativeUnrBufferAgreement.view_buffer _ _ _ _ _ _ _ _ _ Own Buffer).
  cbn [current version generation]. now rewrite Nat.eqb_refl.
Qed.

Lemma ready_client : forall i sigma own h c K d,
  B.observes i (at_host i sigma own h c K) d -> H.tidy (actual i) own h.
Proof.
  intros * (_ & _ & _ & [_ Seen] & _). cbn [snd] in Seen. now inversion Seen.
Qed.

From CppL Require NativeKernelFactObjects NativeKernelCheckLin NativeKernelFactEvidence.

(* The call in check_under passes two buffers by span. Take their live
   generations and sizes from their headers. The two conversion bodies
   preserve the store and do not consume a caller evaluation order. *)
Theorem facts_read_at_request : forall i init es z,
  ready i -> owed i -> fit (NativeUnrTarget.environment i) -> earlier i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k K env pc a goal pl l R U V W X
      ds limits G assumptions facts proof P t ty r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let c := text env translate_facts k in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  assoc "context" env = Some (LRef R pc) ->
  assoc "facts" env = Some (LObj U (at_cell a)) ->
  assoc "proposition" env = Some (LRef V goal) ->
  assoc "limits" env = Some (LRef W pl) ->
  assoc "locals" env = Some (LRef X (at_cell l)) ->
  fetch M (at_cell a) = Some (VVec t (NativeKernelFactObjects.statements facts)) ->
  fetch M (at_cell l) = Some (VVec ty (map enc_ty (rev G))) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length G) -> every NativeKernelTrees.ty_fits G ->
  fits_evid (NELin facts proof) -> Forall (NativeKernelCheckLin.fact_ok ds limits G assumptions) facts ->
  let returned :=
    (exists fs mid suffix tau out d answer Fs,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M d) answer) /\
     n < d /\ map native_of_prop Fs = map fst facts /\ system_result ds limits G Fs P answer) in
  returned \/ builder_at_request i init es z held mem cmd /\
    (receivers_before i init (List.length es) ->
      returned \/ row_origin i init (List.length es) (fst r) cmd (src held mem) \/
      pending_builder i init es z held mem).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail End Table C A Q L S0
    Values Binders Context Limits Goal Valid Size Types Fits Checked.
  destruct (NativeKernelFactEvidence.decoded_rows _ _ _ _ _ _ Fits Checked)
    as (Fs & Same & Rows & Bound & Each). rewrite Rows in Values.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Split,length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  pose proof (ready_client i sigma own h c K d (proj1 View)) as Tidy.
  set (two := fun rows => Invoke 92 [RLoc (at_cell l)] (fun locals =>
    Invoke system_variant [RLoc pc;rows;RLoc goal;RLoc pl;locals] k)).
  pose proof (system_conversion _ _ _ _ _ _ _ _ _ _ _ k C A Q L S0) as Form.
  destruct (current_span (actual i) sigma own h two K a t (map enc_of_prop Fs)
    Tidy Values) as (g & left & Facts & First).
  rewrite length_map in First.
  set (sp := Place a (Some g) []) in *.
  set (rows := VSpan sp 0 (List.length Fs)).
  set (one := fun locals => Invoke system_variant [RLoc pc;RVal rows;RLoc goal;RLoc pl;locals] k).
  destruct (current_span (actual i) sigma own h one K l ty (map enc_ty (rev G))
    Tidy Binders) as (gen & right & Locals & Second).
  rewrite length_map,length_rev in Second.
  set (q := Place l (Some gen) []) in *.
  set (locals := VSpan q 0 (List.length G)).
  set (op := system_call pc rows goal pl locals k).
  set (call := at_host i sigma own h op K).
  assert (Both : host_walk first (left ++ right) call).
  { unfold first,c. rewrite Form. exact (NativeUnrTableArguments.walks_together _ _ _ First _ _ Second). }
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (to_next_call _ _ _ Both _ _ _ _ Tail (ex_intro _ entry eq_refl) Call)
    as (y & rest & Parts & Skip & Suffix & s & On).
  pose proof (routed_join _ _ _ _ _ Start Skip) as Prefix.
  assert (Equals : es = (prefix ++ left ++ right) ++ rest) by (rewrite Split,Parts,app_assoc;reflexivity).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Equals,!length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi' & d' & _ & Present & _).
  destruct y as [store [[[flag segment] client notes policy] ticks]].
  cbn [snd fst A.active] in On. subst segment.
  destruct ticks as [|m].
  2: { destruct Present as [_ (? & ? & ? & ? & ? & ? & ? & Pending & _)]. discriminate Pending. }
  destruct Present as [_ [Eq Empty]]. cbn [snd fst A.client_point A.active A.sent] in Eq,Empty.
  subst client notes.
  assert (Loc : NativeKernelLinearSystem.span_argument M (RVal locals) G).
  { exists q,0,ty,[],[]. cbn [app]. rewrite app_nil_r. exact (conj eq_refl (conj eq_refl (conj Locals (conj Size Types)))). }
  assert (Window : NativeKernelLinearSystemMain.fact_window True sp (VVec t (map enc_of_prop Fs))
    t [] (map enc_of_prop Fs) []).
  { left. unfold NativeKernelLinearSystemMain.window. now rewrite app_nil_r. }
  assert (Origin : NativeKernelLinearSystemMain.fact_origin M sp (VVec t (map enc_of_prop Fs))) by now left.
  destruct (system_read_at_request i init es z Ready Ow Fit Earlier (prefix ++ left ++ right) rest
    store flag s policy sigma own h k K pc pl goal ds limits G Fs P q 0 sp [] [] _ t
    r b site u rho cmd J held mem Equals Prefix Suffix End Table Context Limits Loc Origin Window
    Goal Valid Bound Each) as [Done|[Build Step]].
  2: right;split;[exact Build|intro Prior;destruct (Step Prior) as [Done|Other];[|now right]].
  all: left;destruct Done as (fs & mid & suffix & tau & out & last & answer & Cut & Trace & After &
      Returned & Seen & Later & Good).
  all: exists ((left ++ right) ++ fs),mid,suffix,tau,out,last,answer,Fs.
  all: split;[now rewrite Parts,Cut,app_assoc|].
  all: exact (conj (routed_join _ _ _ _ _ Skip Trace) (conj After (conj Returned
    (conj Seen (conj Later (conj Same Good)))))).
Qed.

Theorem facts_at_request : forall i init es z,
  ready i -> owed i -> fit (NativeUnrTarget.environment i) -> earlier i init (List.length es) ->
  forall prefix post previous armed entry replies sigma own h k K env pc a goal pl l R U V W X
      ds limits G assumptions facts proof P t ty r b site u rho cmd J held mem,
  let M := memory (src own h) in
  let n := next (src own h) in
  let c := text env translate_facts k in
  let first := at_host i sigma own h c K in
  let x := (previous,(A.Point (armed,AtClient entry first) first [] replies,0)) in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  assoc "context" env = Some (LRef R pc) ->
  assoc "facts" env = Some (LObj U (at_cell a)) ->
  assoc "proposition" env = Some (LRef V goal) ->
  assoc "limits" env = Some (LRef W pl) ->
  assoc "locals" env = Some (LRef X (at_cell l)) ->
  fetch M (at_cell a) = Some (VVec t (NativeKernelFactObjects.statements facts)) ->
  fetch M (at_cell l) = Some (VVec ty (map enc_ty (rev G))) ->
  NativeKernelInterface.context_at M (RLoc pc) ds -> limits_at M (RLoc pl) limits ->
  fetch M goal = Some (enc_of_prop P) ->
  NativeKernelTrees.prop_fits P -> fits_size (List.length G) -> every NativeKernelTrees.ty_fits G ->
  fits_evid (NELin facts proof) -> Forall (NativeKernelCheckLin.fact_ok ds limits G assumptions) facts ->
  (exists fs mid suffix tau out d answer Fs,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M d) answer) /\
     n < d /\ map native_of_prop Fs = map fst facts /\ system_result ds limits G Fs P answer) \/
  builder_at_request i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail End Table C A Q L S0
    Values Binders Context Limits Goal Valid Size Types Fits Checked.
  destruct (facts_read_at_request i init es z Ready Ow Fit Earlier
    prefix post previous armed entry replies sigma own h k K env pc a goal pl l R U V W X
    ds limits G assumptions facts proof P t ty r b site u rho cmd J held mem
    Split Start Tail End Table C A Q L S0 Values Binders Context Limits Goal Valid Size Types Fits Checked)
    as [Done|[Build _]];[now left|now right].
Qed.
