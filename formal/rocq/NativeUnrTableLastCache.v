From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxLogic NativeCxxHeapLogic NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelLinearState NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable
  NativeKernelOrderedTableRotate NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeUnrBufferSource NativeUnrLibrary NativeUnrTableLogic.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin.
From CppL Require Import NativeUnrTableCompared NativeUnrTableHeaderFrame NativeUnrTableCopyFrame
  NativeUnrTableStored NativeUnrTableDonors NativeUnrTableCopyReceipt NativeUnrTableAddressPath NativeUnrTableReclamation
  NativeUnrTableRegionUpdate NativeUnrTableSecured.
From CppL Require NativeUnrTableCacheTag NativeUnrTableCache NativeUnrTableCacheRegions NativeKernelLinearValues.
From CppL Require NativeKernelObjectMatch NativeUnrRun NativeUnrMarks NativeUnrSource.
From CppL Require NativeUnrTableCacheOrigin.
From CppL Require Import NativeUnrTableRevisit.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation store R := (memory (space R)).

Lemma returned_edit : forall r v e t w,
  stepP (r,v) = Some (e,(t,w)) ->
  (forall a, outside_cache a v w) \/
  exists s, writes_site v e w s /\ fst t = save (fst r) s /\
    (exists b E waiting ctx st, A.active (fst v) = (b,AtText E waiting ctx st)).
Proof.
  intros * Step. unfold outside_cache.
  destruct (A.active (fst v)) as [b [s p|E waiting ctx st|s p]] eqn:Here;try (left;exact (fun _ => I)).
  destruct (A.active (fst w)) as [b' [u q|E' wait' ctx' st'|u q]] eqn:Next;try (left;exact (fun _ => I)).
  right. exists u.
  assert (Pick : select (fst r) v = Some v).
  { unfold select,calling. destruct v as [[active client notes policy] num].
    cbn [fst A.active] in Here. subst active. now destruct num. }
  assert (Prep : prepare r v = Some (fst r)).
  { unfold prepare,copying. rewrite Here. now destruct (snd r) as [[l x]|]. }
  unfold stepP in Step. rewrite Pick,Prep in Step.
  destruct (P.stepP v) as [[j y]|] eqn:Move;[|discriminate].
  injection Step as -> <- <-. split.
  - exists q. split;[now rewrite Next|]. rewrite Here.
    pose proof (loan_transition _ _ _ Move) as Loan.
    rewrite Here,Next in Loan. cbn [loan_step segment_step] in Loan.
    destruct (table_step E ctx st) as [[j final]|] eqn:One;[|discriminate].
    unfold deliver in Loan. destruct (receive E waiting final) as [[x y']|] eqn:Back;[|discriminate].
    injection Loan as -> _ -> ->. destruct b;exists final;now split.
  - split;[cbn [fst];unfold commit;now rewrite Here,Next|].
    exists b,E,waiting,ctx,st. reflexivity.
Qed.

Definition cache_event i sigma n a r v e t w value :=
  let p := field a F_values_ in
  (NativeUnrTableCacheOrigin.declared_at p v e /\ value = Some (map_value T_values [])) \/
  (exists prefix u node tau own h K addr idx k site fs returned back,
    let start := at_host i tau own h
      (Invoke 137 [RLoc p;RLoc (at_cell addr);RLoc (at_cell idx)] k) K in
    List.length prefix < n /\ runs (initial i sigma) prefix (u,node) /\
    calling node = Some start /\ fst (r : NativeUnrTableRouting.store) = fst u /\ locate (fst u) start = Some site /\
    body (AtSite site start) fs (AtClient returned back) /\ writes_site v e w returned /\
    fst (t : NativeUnrTableRouting.store) = save (fst u) returned /\ value = fetch (response_memory back) p).

Lemma previous_cache : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e t w a q,
  let p := field a F_values_ in
  List.length pre < n -> runs (initial i sigma) pre (r,v) ->
  stepP (r,v) = Some (e,(t,w)) -> addresses (fst t) p = Some q ->
  (addresses (fst r) p = Some q /\ leaves_table p (fst r) v e (fst t) w q) \/
  exists value, cache_event i sigma n a r v e t w value.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e t w a q p Lt Run Step Addr.
  assert (Same : same_place p (field (root p) F_values_) = true).
  { unfold p,same_place. cbn [root NativeCxxValue.member at_cell]. now rewrite Nat.eqb_refl. }
  destruct (NativeUnrTableCacheOrigin.cache_step _ _ _ _ _ _ _ Same Step Addr) as [Start|[Decl _]].
  2: { right. eexists. left. exact (conj Decl eq_refl). }
  assert (Keep : (forall s, writes_site v e w s -> slot s = q -> memory (node_store s) = store (fst r)) ->
    addresses (fst r) p = Some q /\ leaves_table p (fst r) v e (fst t) w q).
  { intro Flat. split;[exact Start|]. split;[right;exists a;exact (conj eq_refl Addr)|].
    intros site Write. destruct (Nat.eq_dec (slot site) q) as [Eq|Other];[right;exact (Flat _ Write Eq)|now left]. }
  destruct (returned_edit _ _ _ _ _ Step) as [Outside|(s & Write & Save & b & E & wait & ctx & st & Text)].
  { left. apply Keep. intros s Write <-.
    exact (cache_writes Empty _ _ _ Ready Ow Fit Earlier Inputs pre _ _ _ _ _ _ Lt Run Write Start (Outside a)). }
  assert (Unique : forall site, writes_site v e w site -> s = site).
  { destruct Write as (back & After & _). intros site (other & End & _).
    rewrite After in End. now injection End. }
  destruct (Nat.eq_dec (slot s) q) as [<-|Other].
  2: { left. apply Keep. intros site Wrote Eq. rewrite <- (Unique _ Wrote) in Eq. contradiction. }
  pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Source.
  destruct (saved_from _ _ _ _ _ _ _ _ Source Write)
    as [(back & prefix & u & node & y & site & fs & Short & Head & Mem & Call & Found & Path)|
        (old & y & next & l & z & Armed & _)].
  2: { rewrite Text in Armed. discriminate. }
  destruct (prior_call (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ Short Head Call)
    as (pi & tau & own & h & K & id & args & k & -> & Past & Base & Owned & Link).
  rewrite <- Mem in Start,Found,Save.
  pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Short)) as Before.
  pose proof (saved_for Empty _ _ Ready _ _ _ _ _ _ _ _ _ _ _ _ _ Head Call Past Base Before Link
    Found Path Owned) as Effect.
  destruct (proj2 Effect a Start) as [Unchanged|(addr & idx & next & Eq)].
  - left. apply Keep. intros site' Wrote _. rewrite <- (Unique _ Wrote),<- Mem. exact Unchanged.
  - injection Eq as -> -> ->. right. eexists. right.
    exists prefix,u,node,tau,own,h,K,addr,idx,next,site,fs,s,back.
    exact (conj Short (conj Head (conj Call (conj (eq_sym Mem) (conj Found
      (conj Path (conj Write (conj Save eq_refl)))))))).
Qed.

Lemma cache_suffix : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall a q x es z, runs x es z ->
  forall prefix, runs (initial i sigma) prefix x ->
  List.length prefix + List.length es <= n -> addresses (fst (fst z)) (field a F_values_) = Some q ->
  (addresses (fst (fst x)) (field a F_values_) = Some q /\
    passes_table (field a F_values_) q x es) \/
  exists pre r v e t w post value,
    es = pre ++ e :: post /\ runs x pre (r,v) /\
    stepP (r,v) = Some (e,(t,w)) /\ runs (t,w) post z /\
    addresses (fst t) (field a F_values_) = Some q /\
    cache_event i sigma n a r v e t w value /\ passes_table (field a F_values_) q (t,w) post.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs a q x es z Run.
  induction Run as [x|[r v] e [t w] fs z Step Tail IH];intros prefix Start Bound End.
  - left. split;[exact End|]. intros [|] * Eq;discriminate.
  - cbn [List.length] in Bound.
    destruct (IH _ (one_more _ _ _ _ _ Start Step) ltac:(rewrite length_app;cbn [List.length];lia) End)
      as [[Here Safe]|(pre & u & b & j & out & d & post & value & -> & Before & Rest)].
    2: { right. exists (e::pre),u,b,j,out,d,post,value.
         split;[reflexivity|]. split;[econstructor;eassumption|exact Rest]. }
    destruct (previous_cache Empty _ _ _ Ready Ow Fit Earlier Inputs prefix _ _ _ _ _ a q ltac:(lia)
      Start Step Here) as [[Prev Idle]|[value Event]].
    + left. split;[exact Prev|]. intros [|first before] y j out post Eq Walk One.
      * inversion Walk;subst. injection Eq as <- <-. rewrite Step in One. injection One as <-. exact Idle.
      * inversion Walk as [|? f nextPoint tail ? Step0 Steps];subst. rewrite Step in Step0.
        injection Step0 as <- <-. injection Eq as Eq. exact (Safe before y j out post Eq Steps One).
    + right. exists [],r,v,e,t,w,fs,value.
      exact (conj eq_refl (conj (Stay _ _ _ _) (conj Step (conj Tail (conj Here (conj Event Safe)))))).
Qed.

Definition latest i sigma es z a value :=
  exists pre r v e t w post q,
    es = pre ++ e :: post /\ runs (initial i sigma) pre (r,v) /\
    stepP (r,v) = Some (e,(t,w)) /\ runs (t,w) post z /\
    addresses (fst t) (field a F_values_) = Some q /\
    cache_event i sigma (List.length es) a r v e t w value /\
    passes_table (field a F_values_) q (t,w) post.

Theorem last_cache : empty_at_launch ->
  forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall es z a q, runs (initial i sigma) es z ->
  earlier i sigma (List.length es) -> receivers_before i sigma (List.length es) ->
  addresses (fst (fst z)) (field a F_values_) = Some q ->
  exists value, latest i sigma es z a value.
Proof.
  intros Empty i sigma Ready Ow Fit es z a q Run Earlier Inputs Addr.
  destruct (cache_suffix Empty _ _ _ Ready Ow Fit Earlier Inputs a q _ _ _ Run []
    (Stay _ _ _ _) (Nat.le_refl _) Addr)
    as [[Bad _]|(pre & r & v & e & t & w & post & value & From)];[discriminate|].
  exists value,pre,r,v,e,t,w,post,q. exact From.
Qed.

Lemma history_at_last : forall i sigma es z a s,
  latest i sigma es z a (fetch (memory s) (field a F_values_)) ->
  cache_history i sigma (List.length es) (fst (fst z)) s a.
Proof.
  intros i sigma es z a s (pre & r & v & e & t & w & post & q & -> & Prefix & Step & Tail & Addr & Event & Safe).
  assert (Lt : List.length pre < List.length (pre ++ e :: post)).
  { rewrite length_app. cbn [List.length]. lia. }
  assert (Bound : List.length (pre ++ [e]) + List.length post <= List.length (pre ++ e :: post)).
  { rewrite !length_app. cbn [List.length]. lia. }
  pose proof (one_more _ _ _ _ _ Prefix Step) as Through.
  destruct Event as [[Decl Fetch]|(prefix & u & node & tau & own & h & K & addr & idx & k &
    site & fs & returned & back & Short & Head & Call & Same & Found & Path & Writes & Save & Get)].
  - left. split;[|exact Fetch].
    exists (pre ++ [e]),(t,w),post,z.
    split;[exact Bound|]. split;[exact Through|]. split;[exact Tail|]. split;[reflexivity|]. split.
    { right. intros slot Got. cbn [fst] in Got. rewrite Addr in Got. now injection Got as <-. }
    right. destruct v as [[active c notes replies] num].
    destruct Decl as (b & site & E & tau & K & own & h & fs & k & Act & Root & Eq).
    cbn [fst A.active] in Act. subst active.
    exists pre,r,b,site,E,tau,(VObj C_Builder fs),k,K,own,h,c,notes,replies,num,e,
      (i_order T_values),(i_key T_values),(i_value T_values),[].
    split;[exact Lt|]. split;[exact Prefix|]. split;[exact Step|]. split;[exact Fetch|].
    change (a = next (client h)) in Root. rewrite <- Root.
    destruct fs as [|[key val] rest];[repeat split;now right;right;left|].
    destruct val;try (repeat split;now right;right;left).
  - right. exists prefix,u,node,tau,own,h,K,addr,idx,k,site,fs,returned,back,(pre ++ [e]),(t,w),post,z.
    split;[exact Short|]. split;[exact Head|]. split;[exact Call|]. split;[exact Found|]. split;[exact Path|].
    split;[exact Bound|]. split;[exact Through|]. split;[exact Save|]. split;[exact Tail|].
    split;[reflexivity|]. split;[|exact Get].
    right. intros slot Got. rewrite Save in Addr. change (addresses (fst u) (field a F_values_) = Some q) in Addr.
    rewrite Addr in Got. now injection Got as <-.
Qed.

(* The remaining comparison is on the client heap.  The routed run
   supplies the actual last installation or emplace and the interval
   protecting its physical table. *)
Definition cache_contents i sigma n R s a :=
  cache_history i sigma n R s a \/
  exists es z q, runs (initial i sigma) es z /\ List.length es = n /\
    fst (fst z) = R /\ addresses R (field a F_values_) = Some q /\
    (forall value, latest i sigma es z a value -> fetch (memory s) (field a F_values_) = value).

Theorem cache_from_contents : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s a, cache_contents i sigma n R s a -> cache_history i sigma n R s a.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s a [Done|(es & z & q & Run & <- & <- & Addr & Agree)].
  - exact Done.
  - destruct (last_cache Empty _ _ Ready Ow Fit _ _ _ _ Run Earlier Inputs Addr) as [value Last].
    apply history_at_last. rewrite (Agree _ Last). exact Last.
Qed.
