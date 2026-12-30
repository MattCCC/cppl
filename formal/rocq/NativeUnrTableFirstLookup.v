From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrScope
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableClientPath NativeUnrTableRouting NativeUnrTableOrigin NativeUnrTableAlive
  NativeUnrTableReceivers NativeUnrTableOwnership NativeUnrTableRevisit NativeUnrTableBuilderFrame
  NativeUnrTableRowAccess NativeUnrTableSumRequest NativeUnrTableSumCalls NativeUnrTableBufferFrame
  NativeUnrTableSorted NativeUnrTableRequests NativeUnrTableBuildProposition NativeUnrTableBuildEqualityInputs
  NativeUnrTableBuildLinks NativeUnrTableBuildFactOperands NativeUnrTableBuildPrefix NativeUnrTableValueLookup
  NativeUnrTableBuildPrefixKey NativeUnrTableBuildPrefixFlow NativeUnrTableBirth NativeUnrTableCache
  NativeUnrTablePathStep NativeUnrTableRegistrationConstrain NativeUnrTableBuildFacts NativeUnrTableBuildEntry
  NativeUnrTableInput NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableRegistrationInput
  NativeUnrTableCompared NativeUnrTablePathConvertText NativeUnrTableRegistrationBound
  NativeUnrTableBuildRequest NativeUnrTableBuildSystem NativeUnrTableBuildNormalPair
  NativeUnrTableBuildNormalized NativeUnrTableBuildNormalCompare NativeUnrTableBuildTruthTests
  NativeUnrTableBuildTruthCall NativeUnrTableBuildTruth.
From CppL Require NativeCxxLogic NativeKernelTrees NativeKernelLinear NativeKernelLinearValues
  NativeKernelLinearSystem NativeUnrTableLastCache NativeUnrTableArguments NativeUnrTableBuilder
  NativeUnrSource NativeUnrRun NativeUnrBufferHost NativeUnrBufferEndpoint NativeUnrTableStack
  NativeUnrBufferSource NativeUnrBufferAgreement NativeUnrTableSecured NativeKernelSubtractDiagnostic NativeUnrTablePathRepeat Linear Syntax.
From CppL Require Import NativeUnrTableCheckRoot NativeUnrTableCheckLifetime.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation at_host i sigma own h cmd K :=
  ((actual i,(sigma,NativeUnrBufferHost.PRunning cmd K own h)) : NativeUnrBufferEndpoint.point).
Local Abbreviation client_at := NativeUnrBufferEndpoint.client_at.
Local Abbreviation runs := (walk NativeUnrTableRouting.point event NativeUnrTableRouting.stepP).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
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
  assert (Live : In a (map fst (memory s))).
  { unfold fetch in Empty. change (root (cache_field a)) with a in Empty.
    destruct (lookup a (memory s)) as [c|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  pose proof (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier (conj Path Live)) as Life.
  left. left. right. right. exists es,z. split;[exact Full|]. split;[reflexivity|].
  split;[reflexivity|]. split;[exact Life|].
  intros (pre & r & v & e & t & w & post & q & rows & _ & _ & _ & _ & _ & Event & _ & Changed & _).
  destruct Event as [(_ & Born)|(prefix & u & node & tau & own & h & K & addr & idx & k & site & fs &
    returned & back & Short & Start & Call & _)].
  - apply Changed. exact (eq_trans Empty (eq_sym Born)).
  - pose proof (put_after_birth _ _ _ Ready Ow Fit Earlier prefix u node tau own h K a addr idx k
      Start Short Call) as New.
    destruct (NativeUnrTableLastCache.routed_order _ _ _ _ _ Run Start)
      as [Same|[(j & mid & more & One & Rest & Eq)|(j & mid & more & One & Rest & Eq)]].
    + rewrite Same in Time. lia.
    + assert (Span : runs x (j::more) (u,node)) by (econstructor;eassumption).
      pose proof (no_prior_table _ _ _ Tail First _ _ Span
        ltac:(rewrite Eq,Parts,!length_app in Short;lia)) as No.
      change (calling node = None) in No. congruence.
    + assert (Span : runs (u,node) (j::more) x) by (econstructor;eassumption).
      pose proof (NativeUnrTableLastCache.routed_clocks _ _ _ Ready Ow Fit Earlier _ _ _ Span _ Start
        ltac:(rewrite Parts,Eq,!length_app;lia)). lia.
Qed.

Lemma builder_unwind : forall E d err k K M,
  passage E [] (Unwound err (Caller k :: K) (State M d)) (Unwound err K (State M d)).
Proof. intros. refine (crossing _ _ (Action Unwind) _ _ _ _ _ _);[exact I|intros;reflexivity|apply resting]. Qed.

Lemma builder_rejection : forall E a err f k K M env places ret start,
  let leave := fun v => Leave (ret (CReturn v)) in
  builder_answer a env places (fun u => Leave (ret u)) k ->
  core_error err ->
  passage E (rejection_cost f err) start
    (ends Return (Caller k::K) (State M (rejection_clock f err)) (rejected_type E f err)) ->
  exists price d result, f <= d /\ passage E price start (ends leave K (State M d) result).
Proof.
  intros * (_ & Refuse) Error Exit.
  set (d := rejection_clock f err) in *.
  assert (Later : f < d) by (unfold d,rejection_clock;destruct (owns_storage err);lia).
  destruct (rejected_type E f err) as [v|e] eqn:Decision.
  - assert (Eq : v = rejected err).
    { unfold rejected_type in Decision. destruct (owns_storage err);[destruct (serve E (S f) 0 (copy_needs err))|];
        congruence. }
    subst v. exists (rejection_cost f err ++ copy_request err (S d)),(after err (S d)),(translation_failure E d err).
    split;[unfold after;destruct (owns_storage err);lia|].
    eapply passage_join;[exact Exit|].
    eapply pass_control;[split;[reflexivity|intros;split;[exact I|reflexivity]]|intros;reflexivity|].
    exact (Refuse E K M d err Error).
  - exists (rejection_cost f err),d,(Thrown e). split;[lia|].
    rewrite <- (app_nil_r (rejection_cost f err)). exact (passage_join _ _ _ _ _ _ Exit (builder_unwind E d e k K M)).
Qed.

Lemma decline_operand : forall E refute a p n M q w s K k f prior env places ret,
  let N := eq_store M n q w s in
  let F := equality_frame n (Caller k::K) in
  let leave := fun v => Leave (ret (CReturn v)) in
  builder_answer a env places (fun u => Leave (ret u)) k ->
  early_value prior ->
  exists price d result, f <= d /\
    passage E price (ends (proposition_lhs refute a p n) F (State N f) prior)
      (ends leave K (State M d) result).
Proof.
  intros * Reply Declined.
  destruct prior as [v|e].
  2: { exists [],f,(Thrown e). split;[lia|]. apply pass_drop,pass_drop,builder_unwind. }
  destruct Declined as (err & -> & Error).
  exact (builder_rejection E a err f k K M env places ret _ Reply Error
    (reject_expression refute E a p n M q w s (Caller k::K) f err LeftValue Error)).
Qed.

Lemma decline_normal : forall E refute a p n M q K k f prior loc env places ret,
  let where_ := option_map fst loc in
  let R := normal_locals loc (eq_store M n q 1 false) in
  let J := normal_frames where_ (equality_frame n (Caller k::K)) in
  let leave := fun v => Leave (ret (CReturn v)) in
  builder_answer a env places (fun u => Leave (ret u)) k ->
  normalization_stopped prior ->
  exists price d result, f <= d /\
    passage E price (ends (normal_cont refute a p n where_) J (State R f) prior)
      (ends leave K (State M d) result).
Proof.
  intros * Reply Declined. destruct prior as [v|e].
  - destruct Declined as (err & -> & Error).
    exact (builder_rejection E a err f k K M env places ret _ Reply Error
      (reject_normal refute E a p n M q (Caller k::K) f err loc Error)).
  - exists [],f,(Thrown e). split;[lia|].
    destruct loc as [[j t]|];cbn [J R ends where_ option_map normal_frames normal_locals equality_frame
      eq_store eq_memory normal_slot]; repeat apply pass_drop; apply builder_unwind.
Qed.

Lemma direct_until_lookup : forall i tau own h K k refute p a M n ds limits G r St w sign x y env places ret,
  let c := proposition_call refute a p k in let first := at_host i tau own h c K in
  let origin := (tau,Running c K (State M n)) in let leave := fun v => Leave (ret (CReturn v)) in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G r St ->
  builder_links a M 1 0 0 0 2 0 3 0 ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt w sign) x y)) -> root p < a ->
  NativeKernelTrees.prop_fits (Syntax.PEq (Syntax.TInt w sign) x y) ->
  ((Nat.eqb w 1 && negb sign) = false \/
   (w = 1 /\ sign = false /\ at_comparison i first own M n refute a p k K x y)) ->
  (exists events picks held d answer,
    let final := response_point (actual i) picks own held leave K answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave K (State M d) answer) /\ a < d) \/
  (exists events picks held L key t F next,
    let cmd := cache_find a key next in let final := at_host i picks own held cmd F in
    host_walk first events final /\ client_at i final (picks,Running cmd F (State L (S key))) /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred r) St /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t)).
Proof.
  intros * Ow Fit At Builder Links Reply Read Low (Width & Size & _) Bit.
  pose proof (running_below _ _ _ _ _ _ _ _ At) as Below.
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Obj Below) as Early.
  change (a < n) in Early.
  pose proof (NativeCxxLogic.fetch_root _ _ _ _ Read Below) as Back.
  set (F := equality_frame n (Caller k::K)).
  set (command := eq_command refute a p n).
  assert (Ready : exists cl picks held tick events,
    let q := equality_part p cl in let H := eq_store M n q w sign in
    let dest := at_host i picks own held command F in
    fetch M q = Some (eq_value w sign x y) /\ n < tick /\ host_walk first events dest /\
    client_at i dest (picks,Running command F (State H tick))).
  { destruct Bit as [Bit|(-> & -> & Test)];[|exact Test].
    destruct (direct_equality_entry (actual i) refute a p k K M n w sign x y Back Read Bit)
      as (cl & _ & Eq & Enter).
    set (N := eq_store M n (equality_part p cl) w sign).
    destruct (client_progress i origin [] (turn (actual i)) tau own h c K M n (fun _ => command)
      F (State N (S (S n))) (Normal (RVal VUnit)) []
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At Enter)
      as (steps & events & held & _ & _ & Walk & _ & Seen).
    exists cl,tau,held,(S (S n)),events. split;[exact Eq|]. split;[lia|exact (conj Walk Seen)]. }
  destruct Ready as (cl & sigma & saved & tick & head & Eq & TimeAt & Start & Ready).
  set (q := equality_part p cl) in *. change (root q < n) in Back.
  set (N := eq_store M n q w sign).
  set (term := NativeCxxValue.member q F_lhs).
  set (invoke := builder_value a term (at_cell (S n)) (proposition_lhs refute a p n)).
  destruct (equality_builder _ _ _ q w sign _ _ _ _ _ _ _ _ _ _ _ _ _ Builder Links Early)
    as (Current & _).
  destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Current) as (fs & Value).
  pose proof (NativeUnrTableBuildEqualityInputs.first_operand (actual i) refute a p n M q w sign F
    tick fs Value) as Get.
  assert (Arg : fetch N term = Some (enc_of_term x)).
  { assert (EqN : fetch N q = Some (eq_value w sign x y)).
    { unfold N,eq_store,eq_memory. rewrite !NativeCxxLogic.fetch_there by (first [exact (Nat.lt_neq _ _ Back)|exact (Nat.lt_neq _ _ (Nat.lt_trans _ _ _ Back (Nat.lt_succ_diag_r n)))]). exact Eq. }
    eapply NativeCxxLogic.fetch_member;[exact EqN|reflexivity]. }
  set (initial := (sigma,Running command F (State N tick))).
  destruct (client_progress i initial [] (turn (actual i)) sigma own saved command F N tick (fun _ => invoke) F
    (State N (S tick)) (Normal (RVal VUnit)) []
    ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) Ready Get)
    as (pre & out & live & _ & _ & Operand & _ & Seen).
  pose proof (NativeUnrTableArguments.walks_together _ _ _ Start _ _ Operand) as Walk.
  destruct (value_before_table i sigma own live (proposition_lhs refute a p n) F N (S tick)
    a term (at_cell (S n)) ds limits G r St x w sign Ow Fit Seen Current Arg (Nat.lt_neq _ _ Low) Size
    (NativeCxxLogic.fetch_here _ _ _ [] _) ltac:(change (S n <> a);lia) Width)
    as [(events & picks & held & d & result & es & Move & Run & Here & Later & _ & Exit)|
        (events & picks & held & f & t & R & es & Move & _ & Here & _ & _ & Model & Key & Got & _)].
  - left. destruct (decline_operand (actual i) refute a p n M q w sign K k d result env places ret Reply Exit)
      as (price & clock & answer & Time & Done).
    destruct (response_progress i _ es (turn (actual i)) picks own held (proposition_lhs refute a p n)
      F N d result leave K (State M clock) answer price Run Here Done)
      as (steps & tail & new & _ & _ & Last & _ & Final).
    exists ((head ++ out) ++ events ++ tail),picks,new,clock,answer. split;[|split;[exact Final|lia]].
    eapply NativeUnrTableArguments.walks_together;[exact Walk|].
    exact (NativeUnrTableArguments.walks_together _ _ _ Move _ _ Last).
  - right. eexists ((head ++ out) ++ events),picks,held,_,_,t,_,_.
    split;[exact (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Move)|].
    exact (conj Here (conj Model (conj Key Got))).
Qed.

Definition previous_lookup i init (es : list event) z a :=
  exists prefix entry suffix tau own h K k key w sign t L,
    let cmd := cache_find a key k in let p := at_host i tau own h cmd K in
    List.length prefix < List.length es /\ es = prefix ++ suffix /\
    runs (initial i init) prefix entry /\ runs entry suffix z /\ calling (snd entry) = Some p /\
    client_at i p (tau,Running cmd K (State L (S key))) /\
    fetch L (cache_field a) = Some (map_value T_values []) /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t).

Lemma lookup_in_run : forall i init es z a,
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
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/ previous_lookup i init es z a.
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
  2: { right. exists (front ++ before),y,(e::rest),tau,own,h,K,k,key,w,sign,t,L.
       split;[rewrite Split,Parts,!length_app;cbn [List.length];lia|].
       split;[now rewrite Split,Parts,app_assoc|].
       split;[exact (routed_join _ _ _ _ _ Start Skip)|].
       exact (conj Suffix (conj Hit (conj Seen (conj Empty (conj Valid Key))))). }
  assert (Same : y = z) by now inversion Suffix. rewrite Same in Hit,Skip. rewrite Call in Hit. unfold dest,call in Hit.
  injection Hit as E1 E2 E3 E4 E5. subst rho cmd J held mem.
  assert (Memory : src own h = State L (S key)).
  { destruct Seen as ([_ Shown] & _). cbn [snd] in Shown. inversion Shown. reflexivity. }
  rewrite app_nil_r in Parts. subst post.
  pose proof (fresh_cache i init es z (src own h) a Ready Ow Fit Earlier front x before
    Split Start Skip Time Quiet Path ltac:(rewrite Memory;exact Empty)) as History.
  rewrite End in History. left. left. right. exists a. split;[exact History|].
  right. left. exists key,w,sign,t,k. split;[reflexivity|]. split;[exact Valid|now rewrite Memory].
Qed.

Lemma builder_left : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix post mid first events picks own out K ret d answer N r b site u rho cmd J held mem,
  let leave := fun v => Leave (ret (CReturn v)) in
  let final := response_point (actual i) picks own out leave (Automatic a::K) answer 0 in
  let dest := at_host i rho held mem cmd J in
  es = prefix ++ post -> runs (initial i init) prefix mid -> runs mid post z -> on_client mid first ->
  host_walk first events final ->
  client_at i final (picks,ends leave (Automatic a::K) (State N d) answer) -> a < d ->
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  ~ In a (map fst (memory (src held mem))).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail On Walk Seen Later End Table Live.
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail On Call)
    as (last & rest & Parts & Head & After & LeaveAt).
  assert (Lt : a < next (src own out)).
  { destruct Seen as ([_ Shown] & _). destruct answer;cbn [final ends response_point snd] in Shown;
      inversion Shown;subst;exact Later. }
  refine (left_before_request i init es z Ready Ow Fit Earlier (prefix ++ events) rest last
    picks own out K a (fun v => ret (CReturn v)) answer r b site u rho cmd J held mem
    _ _ After LeaveAt Lt End Table Live).
  + now rewrite Split,Parts,app_assoc.
  + exact (routed_join _ _ _ _ _ Start Head).
Qed.

Lemma failed_before_leave : forall i first own k K M n refute a p env places ret,
  let leave := fun v => Leave (ret (CReturn v)) in
  builder_answer a env places (fun u => Leave (ret u)) k ->
  failed_normal i first own k K M n refute a p ->
  exists events picks held d answer,
    let final := response_point (actual i) picks own held leave K answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave K (State M d) answer) /\ n < d.
Proof.
  intros * Reply (picks & out & q & f & loc & prior & before & Walk & Seen & Early & Error).
  set (where_ := option_map fst loc).
  set (callback := normal_cont refute a p n where_).
  set (R := normal_locals loc (eq_store M n q 1 false)).
  set (J := normal_frames where_ (equality_frame n (Caller k::K))).
  set (origin := (picks,ends callback J (State R f) prior)).
  destruct (decline_normal (actual i) refute a p n M q K k f prior loc env places ret Reply Error)
    as (price & d & result & Later & Exit).
  assert (StayHere : through_call i origin (table_reply i (turn (actual i))) [] origin).
  { apply keep_course;[constructor|]. unfold origin. destruct prior;intros [Lost|Lost];discriminate. }
  destruct (response_progress i origin [] (turn (actual i)) picks own out callback J R f
    prior leave K (State M d) result price StayHere Seen Exit)
    as (steps & events & held & _ & _ & Move & _ & End).
  exists (before ++ events),picks,held,d,result.
  split;[exact (NativeUnrTableArguments.walks_together _ _ _ Walk _ _ Move)|].
  split;[exact End|lia].
Qed.

Definition asking_truth i init es z a :=
  exists front origin start arm st route replies mid post tau own h K k env places ret
      ds limits G M q f lhs d rhs j source term t holds cb,
    let n := S a in let R := truth_store (eq_store M n q 1 false) f lhs d rhs j source in
    let F := truth_stack (Caller k::Automatic a::K) n f d j in
    let test := ask_truth a term holds cb in let here := at_host i tau own h test F in
    es = front ++ route ++ post /\ runs (initial i init) front origin /\
    snd origin = (A.Point (arm,AtClient st start) start [] replies,0) /\
    NativeUnrTableRouting.clock origin <= a /\ runs origin route mid /\ runs mid post z /\
    host_walk start route here /\ on_client mid here /\
    client_at i here (tau,Running test F (State R (S (S j)))) /\
    S n < f /\ f < d /\ d < j /\
    NativeKernelLinear.builder_at R a ds limits G fuel_bound Linear.empty /\
    builder_links a R 1 0 0 0 2 0 3 0 /\
    fetch R (cache_field a) = Some (map_value T_values []) /\
    fetch R term = Some (enc_of_term t) /\ root term <> a /\ NativeKernelTrees.term_fits t /\
    truth_return cb /\ builder_answer a env places (fun u => Leave (ret u)) k.

Lemma equation_prefix : forall i tau own h K k refute p a M n ds limits G w sign x y env places ret,
  let c := proposition_call refute a p k in let first := at_host i tau own h c K in
  let origin := (tau,Running c K (State M n)) in let leave := fun v => Leave (ret (CReturn v)) in
  owed i -> fit (environment i) -> client_at i first origin ->
  NativeKernelLinear.builder_at M a ds limits G fuel_bound Linear.empty ->
  builder_links a M 1 0 0 0 2 0 3 0 ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  fetch M p = Some (enc_of_prop (Syntax.PEq (Syntax.TInt w sign) x y)) -> root p < a ->
  NativeKernelTrees.prop_fits (Syntax.PEq (Syntax.TInt w sign) x y) ->
  a < n ->
  ((exists events picks held d answer,
    let final := response_point (actual i) picks own held leave K answer 0 in
    host_walk first events final /\ client_at i final (picks,ends leave K (State M d) answer) /\ a < d) \/
  (exists events picks held L key t F next,
    let cmd := cache_find a key next in let final := at_host i picks own held cmd F in
    host_walk first events final /\ client_at i final (picks,Running cmd F (State L (S key))) /\
    NativeKernelLinear.builder_at L a ds limits G (Nat.pred fuel_bound) Linear.empty /\
    NativeKernelLinearValues.key_fits (w,sign,t) /\ fetch L (at_cell key) = Some (enc_typed w sign t))) \/
  ((Nat.eqb w 1 && negb sign) = true /\
   at_truth i first own M n a k K ds limits G fuel_bound Linear.empty 1 0 0 0 2 0 3 0).
Proof.
  intros * Ow Fit At Builder Links Reply Read Low Size Early.
  pose proof (direct_until_lookup i tau own h K k refute p a M n ds limits G fuel_bound Linear.empty
    w sign x y env places ret Ow Fit At Builder Links Reply Read Low Size) as Direct.
  destruct (Nat.eqb w 1 && negb sign) eqn:Bit;[|left;exact (Direct (or_introl eq_refl))].
  apply andb_true_iff in Bit. destruct Bit as [Width Sign].
  apply Nat.eqb_eq in Width. apply negb_true_iff in Sign. subst w sign.
  destruct (boolean_equation i tau own h k K M n refute a p ds limits G
    fuel_bound Linear.empty x y 1 0 0 0 2 0 3 0 [] (truth_invoked _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    Ow Fit At Builder Links Read (Nat.lt_neq _ _ Low) Size ltac:(unfold fits_size;cbn;lia)
    ltac:(exists 0;intros;reflexivity)) as (_ & [Fail|[Compare|Truth]]).
  - destruct (failed_before_leave i first own k K M n refute a p env places ret Reply Fail)
      as (events & picks & out & d & answer & Walk & Seen & Later).
    left. left. exists events,picks,out,d,answer. split;[exact Walk|]. split;[exact Seen|lia].
  - left. exact (Direct (or_intror (conj eq_refl (conj eq_refl Compare)))).
  - right. exact (conj eq_refl Truth).
Qed.

Theorem equation_request : forall i init es z a,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall r b site u rho cmd J held mem w sign x y,
  let dest := at_host i rho held mem cmd J in
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  declaration_path i init es z (src held mem) a -> In a (map fst (memory (src held mem))) ->
  first_builder_call_for i init es z a (Syntax.PEq (Syntax.TInt w sign) x y) ->
  (row_origin i init (List.length es) (fst r) cmd (src held mem) \/ previous_lookup i init es z a) \/
  ((Nat.eqb w 1 && negb sign) = true /\ asking_truth i init es z a).
Proof.
  intros * Ready Ow Fit Earlier. intros * End Table Path Live
    (prefix & mid & post & tau & own & h & K & k & pc & pl & ps & goal & facts & ret & q & f &
     count & M & ds & limits & G & Fs & P & places & refute & p & Split & Start & Tail &
     (front & origin & entry & arm & st & route & replies & Cut & Begin & Here & Time & Skip & Moves) &
     On & At & Builder & Links & Read & Low & Size & _ & _ & Reply & _).
  set (N := memory (born (NativeUnrTableBuilder.empty_builder pc pl q f count) (State M a))) in *.
  destruct (equation_prefix i tau own h (Automatic a::K) k refute p a N (S a) ds limits G
    w sign x y (in_builder pc pl ps goal facts a) places ret
    Ow Fit At Builder Links Reply Read Low Size (Nat.lt_succ_diag_r a))
    as [[(events & picks & out & d & answer & Walk & Seen & Later)|
          (events & picks & out & L & key & t & F & next0 & Walk & Seen & Model & Valid & Key)]|
         (Bit & Truth)].
  - exfalso. exact (builder_left i init es z a Ready Ow Fit Earlier prefix post mid _ events
      picks own out K ret d answer N r b site u rho cmd J held mem Split Start Tail On
      Walk Seen Later End Table Live).
  - left. assert (Empty : fetch L (cache_field a) = Some (map_value T_values [])).
    { destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Builder Model eq_refl eq_refl eq_refl) as (_ & Same & _).
      rewrite Same. unfold N,fetch. cbn [born memory next root NativeCxxValue.member at_cell lookup].
      now rewrite Nat.eqb_refl. }
    refine (lookup_in_run i init es z a Ready Ow Fit Earlier front origin (route ++ events)
      entry arm st replies picks own out F next0 key w sign t L r b site u rho cmd J held mem
      Begin Here Time (NativeUnrTableArguments.walks_together _ _ _ Moves _ _ Walk) _
      Seen Empty Valid Key End Table Path).
    exists (route ++ post). split;[now rewrite Split,Cut,app_assoc|].
    exact (routed_join _ _ _ _ _ Skip Tail).
  - right. split;[exact Bit|].
    destruct Truth as (picks & saved & part & g & lhs & d & rhs & j & source & term & t & holds & cb &
      events & Walk & Seen & _ & Early & Later & Last & Model & Kept & Arg & Off & Fits & Result).
    assert (Call : calling (snd z) = Some dest).
    { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
    destruct (to_next_call _ _ _ Walk _ _ _ _ Tail On Call)
      as (pt & rest & Parts & Head & After & AtTruth).
    exists front,origin,entry,arm,st,(route ++ events),replies,pt,rest,picks,own,saved,K,k,
      (in_builder pc pl ps goal facts a),places,ret,ds,limits,G,N,part,g,lhs,d,rhs,j,source,term,t,holds,cb.
    split;[now rewrite Split,Cut,Parts,!app_assoc|]. split;[exact Begin|]. split;[exact Here|].
    split;[exact Time|]. split;[exact (routed_join _ _ _ _ _ Skip Head)|]. split;[exact After|].
    split;[exact (NativeUnrTableArguments.walks_together _ _ _ Moves _ _ Walk)|].
    split;[exact AtTruth|]. split;[exact Seen|]. split;[exact Early|]. split;[exact Later|]. split;[exact Last|].
    split;[exact Model|]. split;[exact Kept|]. split.
    + destruct (builder_tables _ _ _ _ _ _ _ _ _ _ Builder Model eq_refl eq_refl eq_refl) as (_ & Same & _).
      rewrite Same. unfold N,fetch. cbn [born memory next root NativeCxxValue.member at_cell lookup].
      now rewrite Nat.eqb_refl.
    + exact (conj Arg (conj Off (conj Fits (conj Result Reply)))).
Qed.

Lemma false_leaves : forall E refute p a M cell n K k env places ret ds limits G r St,
  let N := (a,cell)::M in let F := Automatic a::K in
  let c := proposition_call refute a p k in let leave := fun v => Leave (ret (CReturn v)) in
  NativeKernelLinear.builder_at N a ds limits G r St ->
  builder_answer a env places (fun u => Leave (ret u)) k ->
  (refute = true -> places = []) ->
  fetch N p = Some (enc_of_prop Syntax.PFalse) ->
  exists price L d answer, n <= d /\
    passage E price (Running c F (State N n)) (ends leave F (State L d) answer).
Proof.
  intros * Builder (Yes & No) Last Read.
  pose proof (false_calls E a p k F N n refute Read) as Entry.
  destruct refute.
  - specialize (Last eq_refl). subst places.
    destruct (NativeKernelLinear.builder_class _ _ _ _ _ _ _ Builder) as (fields & Obj).
    destruct (system_before_leave E M (S n) a cell ds limits G r St ret K Builder)
      as (v & cl & Move & Object).
    exists [],((a,cl)::M),(S n),(system_ok v). split;[lia|].
    exact (passage_join E [] _ _ [] _ Entry
      (passage_join E [] _ _ [] _ (Yes E F N n VUnit fields Obj) Move)).
  - unfold false_result in Entry.
    set (d := NativeUnrTablePathRepeat.diagnostic_clock E (S n) false_message) in *.
    assert (Later : n <= d).
    { unfold d,NativeUnrTablePathRepeat.diagnostic_clock. destruct (serve _ _ _ _);lia. }
    destruct (serve E (S n) 0 [Text (String.length false_message)]).
    + exists (NativeUnrTablePathRepeat.diagnostic_cost (S n) false_message),N,d,(Thrown e).
      exact (conj Later Entry).
    + set (err := NativeKernelSubtractDiagnostic.malformed false_message).
      exists (NativeUnrTablePathRepeat.diagnostic_cost (S n) false_message ++ copy_request err (S d)),
        N,(after err (S d)),(translation_failure E d err).
      split;[unfold after;destruct (owns_storage err);lia|].
      eapply passage_join;[exact Entry|]. apply No. exists 6%Z,false_message. split;[lia|reflexivity].
Qed.

Definition pending_lookup i init es z held mem cmd :=
  builder_at_request i init es z held mem cmd /\
  exists a, declaration_path i init es z (src held mem) a /\
    (~ In a (map fst (memory (src held mem))) \/ previous_lookup i init es z a \/ asking_truth i init es z a).

Theorem builder_first_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall r b site u rho cmd J held mem,
  let dest := at_host i rho held mem cmd J in
  z = (r,(A.Point (b,AtClient site dest) dest [] u,0)) -> at_table dest = true ->
  builder_at_request i init es z held mem cmd ->
  row_origin i init (List.length es) (fst r) cmd (src held mem) \/ pending_lookup i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier. intros * End Table Active.
  pose proof Active as (a & Path & (Q & Call) & _).
  destruct (in_dec Nat.eq_dec a (map fst (memory (src held mem)))) as [Live|Gone].
  2: { right. split;[exact Active|]. exists a. split;[exact Path|now left]. }
  pose proof Call as (prefix & mid & post & tau & own & h & K & k & pc & pl & ps & goal & facts & ret & q & f &
     count & M & ds & limits & G & Fs & P & places & refute & p & Split & Start & Tail & _ &
     On & At & Builder & Links & Read & Low & Size & Allowed & _ & Reply & _ & _ & _ & _ & _ & _ & _ & _ & _ & Which).
  destruct Q as [T x y| | | | | |];try contradiction.
  - destruct T as [w sign| | |];try contradiction.
    destruct (equation_request _ _ _ _ _ Ready Ow Fit Earlier r b site u rho cmd J held mem
      w sign x y End Table Path Live Call) as [[Done|Look]|(_ & Ask)].
    + now left.
    + right. split;[exact Active|]. exists a. split;[exact Path|]. right. now left.
    + right. split;[exact Active|]. exists a. split;[exact Path|]. right. now right.
  - set (cell := Cell 0 (NativeUnrTableBuilder.empty_builder pc pl q f count)).
    set (N := (a,cell)::M). set (F := Automatic a::K).
    set (c := proposition_call refute a p k).
    set (entry := (tau,Running c F (State N (S a)))).
    assert (Last : refute = true -> places = []).
    { destruct Which as [(Empty & _)|(t & _ & No & _)];congruence. }
    destruct (false_leaves (actual i) refute p a M cell (S a) K k (in_builder pc pl ps goal facts a)
      places ret ds limits G fuel_bound Linear.empty Builder Reply Last Read)
      as (price & L & d & result & Later & Exit).
    destruct (client_progress i entry [] (turn (actual i)) tau own h c F N (S a)
      (fun v => Leave (ret (CReturn v))) F (State L d) result price
      ltac:(apply keep_course;[constructor|intros [Lost|Lost];discriminate]) At Exit)
      as (steps & events & out & _ & _ & Move & _ & Seen).
    exfalso. exact (builder_left i init es z a Ready Ow Fit Earlier prefix post mid _ events
      tau own out K ret d result L r b site u rho cmd J held mem Split Start Tail On
      Move Seen Later End Table Live).
Qed.

Lemma first_arithmetic_request : forall i init es z R cmd held mem,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  live_arithmetic i init es z R cmd held mem -> builder_at_request i init es z held mem cmd ->
  row_origin i init (List.length es) (fst (fst z)) cmd (src held mem) \/ pending_lookup i init es z held mem cmd.
Proof.
  intros * Ready Ow Fit Earlier
    (prefix & post & previous & armed & entry & replies & sigma & own & h & k & ret & K & env &
      pc & a & goal & pl & l & U & V & W & X & Y & ds & limits & G & assumptions & facts & proof & P &
      t & ty & A & ar & p & r & b & site & u & rho & J & _ & _ & _ & End & Table & _) Active.
  subst z. exact (builder_first_request _ _ _ _ Ready Ow Fit Earlier r b site u rho cmd J held mem
    eq_refl Table Active).
Qed.

Local Abbreviation past_to i init pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i init) d).

(* In the arithmetic branch an active Builder that has not yet
   consulted a table must have reached a call to truth. *)
Theorem table_with_first_lookup :
  (forall i init, ready i ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> (at_table p = true -> needs_caller i init es z cmd s) ->
   (live_arithmetic i init es z (fst r) cmd own h ->
      row_origin i init n (fst r) cmd s \/ pending_lookup i init es z own h cmd) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
   after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s \/
   active_sum i init es z (fst r) cmd s \/ live_checker i init es z (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply table_with_arithmetic.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request More Linear.
  apply (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request More).
  intro Live. destruct (Linear Live) as [Done|Active];[now left|].
  exact (first_arithmetic_request i init es z (fst r) cmd own h Ready
    (proj1 (proj2 View)) (proj1 (proj2 (proj2 View))) Earlier Live Active).
Qed.
