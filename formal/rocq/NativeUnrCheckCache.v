(* A charged read of a mapped expression uses the actual Builder birth
   and the physical cache. A disagreement after its last saved image
   must have an intervening write through the values_ field. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSemantics NativeCxxMachine NativeUnrKernelMembers NativeCxxPlatform
  NativeKernelProgram NativeKernelObjects NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrBufferDefinitions
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableAlive NativeUnrTableOwnership
  NativeUnrTableOrigin NativeUnrTableRevisit NativeUnrTableBufferFrame NativeUnrTableCopiedRows
  NativeUnrTableRowAccess NativeUnrTableSorted NativeUnrTableRequests NativeUnrTableLastCache
  NativeUnrTableBuilderFrame NativeUnrTableAgreement NativeUnrTableStored NativeUnrTableDonors
  NativeUnrTableCache NativeUnrTableRouting.
From CppL Require NativeUnrBufferSource NativeCxxLogic NativeUnrTableBuilder NativeUnrBufferAgreement
  NativeUnrSource NativeUnrTableCacheTag NativeUnrTableCombination NativeUnrCheckDelivery
  NativeUnrTableCompared NativeUnrTableReceivers NativeUnrTableCacheOrigin.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation field a f := (NativeCxxValue.member (at_cell a) f).
Local Abbreviation cached a g j :=
  (NativeCxxValue.member (NativeUnrSource.row_at (stamped g (field a F_values_)) j) s_second).
Module D := NativeUnrCheckDelivery.

Lemma cached_visible : forall M a g j v, fetch M (cached a g j) = Some v ->
  In a (map fst M) /\ exists w, fetch M (field a F_values_) = Some w.
Proof.
  intros * Get. unfold fetch,current in *.
  cbn [root at_cell stamped NativeCxxValue.member NativeUnrSource.row_at version NativeCxxValue.path app] in *.
  destruct (lookup a M) as [[stamp obj]|] eqn:Found;[|discriminate Get].
  split;[exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Found))|].
  cbn [generation contents] in *. destruct (Nat.eqb g stamp);[|discriminate Get].
  cbn [path_get] in *. destruct (step_get (PField F_values_) obj) as [w|];[now exists w|discriminate Get].
Qed.

Lemma changed_cache : forall i init es z s a,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  builder_lifetime i init es z s a -> cache_write i init es z s a ->
  forall value, fetch (memory s) (field a F_values_) = Some value ->
  targeted i init (List.length es) z a F_values_.
Proof.
  intros * Ready Check Ow Fit Earlier Life
    (pre & r & v & e & t & w & post & q & rows & Split & Prefix & Step &
      Tail & _ & _ & _ & _ & Lost & _) value Read.
  refine (changed_field i init es z s a F_values_ Ready Check Ow Fit Earlier Life _ _ _ Read).
  destruct Lost as (before & y & j & out & rest & Parts & Walk & Change & Client & RunOut &
    b & start & pi & d & back & Here & _).
  pose proof (routed_join _ _ _ _ _ (one_more _ _ _ _ _ Prefix Step) Walk) as Head.
  exists ((pre ++ [e]) ++ before),y,j,out,rest,b,start,T_values,rows.
  assert (Size : List.length ((pre ++ [e]) ++ before) + S (List.length rest) <= List.length es).
  { rewrite Split,Parts. repeat rewrite length_app. cbn [List.length]. rewrite length_app. cbn [List.length]. lia. }
  split;[exact Size|]. split;[exact Head|]. split.
  - destruct Change as (? & ? & ? & ? & ? & ? & ? & _ & _ & One & _). exact One.
  - split;[exact RunOut|]. split;[exact Here|]. split;[exact Change|]. split.
    + destruct Client as (? & ? & ? & _ & _ & _ & _ & Zero & _). exact Zero.
    + exact (client_assignment i init (List.length es) Ready Ow Fit Earlier
        ((pre ++ [e]) ++ before) y j out a F_values_ T_values rows
        ltac:(exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Size)) Head Change Client b start Here).
Qed.

Definition other_demand R s a g j f :=
  exists seq x ds back,
    fetch (memory s) (cached a g j) = Some (enc_expression seq x) /\
    owner R s (cached a g j) seq /\ f (enc_expression seq x) = Acquire ds back /\
    (seq <> [] -> ds <> List.repeat (Row (i_key T_terms) (i_value T_terms)) (List.length seq)) /\
    forall ret k, reads_cached ret k ->
    Load (cached a g j) f <> k (RLoc (NativeUnrSource.row_at (stamped g (field a F_values_)) j)).

Lemma other_request : forall i init n R s a g j f,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  cache_history i init n R s a ->
  requests_rows i init n R (Load (cached a g j) f) s ->
  ~ row_origin i init n R (Load (cached a g j) f) s -> other_demand R s a g j f.
Proof.
  intros * Ready Ow Fit Earlier Prior History
    (v & l & term & ds & back & path & t0 & w0 & t1 & w1 & tau & own & h & K & Read & _ & Ask & _) Missing.
  destruct (cached_table NativeUnrTableCacheTag.launched_cache i init n Ready Ow Fit Earlier Prior
    R s a History) as (slot & tag & t & rs & g' & Addr & Table & Values & _ & Client).
  assert (Stamp : g = g').
  { destruct Client as (obj & Here & _).
    unfold fetch,current in Read. cbn [root at_cell stamped NativeCxxValue.member NativeUnrSource.row_at version] in Read.
    change (lookup a (memory s) = Some (Cell g' obj)) in Here. rewrite Here in Read.
    cbn [generation] in Read. destruct (Nat.eqb g g') eqn:Now;[now apply Nat.eqb_eq|discriminate]. }
  subst g'.
  pose proof (mapped_index _ _ _ _ _ j _ Client Read) as Index.
  rewrite (NativeUnrTableCompared.shown_length _ _ _ _ (proj1 Values)) in Index.
  apply (proj2 (nth_error_Some _ _)) in Index.
  destruct (nth_error (cells t) j) as [b|] eqn:Nth;[|contradiction].
  destruct (NativeUnrTableCompared.shown_reads _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 Table))
    (proj1 Values) Client Nth) as (key & left & right & (te & seq & y & -> & -> & Held) & Here & At).
  pose proof (NativeCxxLogic.fetch_member _ _ s_second _ (enc_expression seq y) At eq_refl) as Other.
  change (fetch (memory s) (cached a g j) = Some (enc_expression seq y)) in Other.
  rewrite Read in Other. injection Other as ->.
  assert (Owned : owner R s (cached a g j) seq).
  { right. exists a,g,j,slot,tag,t,rs. exact (conj eq_refl (conj Addr (conj Table (conj Values Client)))). }
  exists seq,y,ds,back. split;[exact Read|]. split;[exact Owned|]. split;[exact Ask|]. split.
  - intros Nonempty Needs. apply Missing. left. left.
    intros x p u demands k Get Expr Charge _. rewrite Read in Get. injection Get as <-.
    change (Some (cached a g j,y) = Some (p,u)) in Expr. injection Expr as <- <-.
    rewrite Ask in Charge. injection Charge as <- <-. exists seq. exact (conj Read (conj Owned (conj Nonempty Needs))).
  - intros ret k Reads Eq. apply Missing. left. left. rewrite Eq.
    exact (cached_access i R s a g g j slot tag t rs k ret Addr Table Values Client Reads).
Qed.

Definition cache_birth i init es z a :=
  exists prefix x e y post, es = prefix ++ e :: post /\
    runs (NativeUnrTableRouting.initial i init) prefix x /\ stepP x = Some (e,y) /\
    runs y post z /\ NativeUnrTableCacheOrigin.declared_at (field a F_values_) (snd x) e.

Lemma actual_birth : forall i init es R b site u tau q f K own h,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] u,0)) in
  forall prefix x post first owner k F M n j args,
  es = prefix ++ post -> runs (NativeUnrTableRouting.initial i init) prefix x ->
  D.builder_born i first x post z owner k F M n j args ->
  exists a, cache_birth i init es z a /\
    (In a (map fst (memory (src own h))) -> builder_lifetime i init es z (src own h) a).
Proof.
  intros * Cut Prefix
    (pc & goal & pl & rows & locals & fs & mid & rho & base & J & context & limit & ps & target &
      facts & ret & v & u0 & count & d & setup & before & saved & after & suffix &
      _ & _ & _ & Split & Start & _ & _ & _ & _ & _ & _ & Steps & [label Active] & View & Step & _ & _ & Run & _).
  set (value := NativeUnrTableBuilder.empty_builder context limit v u0 count).
  set (a := S (S (S (S d)))).
  pose proof (NativeUnrTableCombination.running_view _ _ _ _ _ _ _ View) as Seen.
  assert (Root : a = next (client saved)).
  { change (a = next (src owner saved)). now rewrite Seen. }
  destruct before as [[R0 mark] [[[armed st] c notes policy] digits]], after as [t w].
  cbn [snd fst A.active] in Active. subst st.
  pose proof (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Prefix Start) Steps) as Path.
  assert (Parts : es = ((prefix ++ fs) ++ setup) ++ BeginCell value :: suffix).
  { rewrite Cut,Split. now repeat rewrite app_assoc. }
  exists a. split.
  - do 5 eexists. refine (conj Parts (conj Path (conj Step (conj Run _)))).
    cbn [snd]. unfold value,NativeUnrTableBuilder.empty_builder.
    exists armed,label,(actual i),rho,J,owner,saved. do 2 eexists. exact (conj eq_refl (conj Root eq_refl)).
  - intro Live.
    exists ((prefix ++ fs) ++ setup),R0,mark,armed,label,c,notes,policy,digits,(actual i),rho,
      context,limit,v,u0,count. eexists. exists J,owner,saved,(BeginCell value),t,w,suffix,
      R,b,site,u,tau,(Load q f),K,own,h.
    exact (conj Parts (conj Path (conj Step (conj Run (conj eq_refl (conj eq_refl (conj Root Live))))))).
Qed.

From CppL Require NativeUnrCheckSlots NativeUnrTableStable NativeUnrTableChangedStep.

Definition assigned_field i init n z a f :=
  exists prefix y out post b site T rs g pi G tau F s replace dest w k N,
    let p := A.client_point (fst (snd y)) in let e := ChangeCell replace dest w in
    let d := (tau,Running (Write replace dest w k) F s) in
    List.length prefix + S (List.length post) <= n /\
    runs (NativeUnrTableRouting.initial i init) prefix y /\ stepP y = Some (e,out) /\
    runs out post z /\ A.active (fst (snd y)) = (b,AtClient site p) /\
    H.outside NativeUnrBufferJoin.join (snd (snd p)) = true /\
    reaches drawing reply event count (stepping i) pi (begun i init) d /\
    NativeUnrBufferJoin.led i G d /\ B.observes i p d /\
    map_at T rs g s (field a f) /\ assign replace (memory s) dest w = Some N /\
    root dest = a /\ NativeUnrCheckSlots.map_effect N a f T rs replace dest w.

Lemma map_assignment : forall i init n z a f,
  owed i -> f <> s_second -> targeted i init n z a f -> assigned_field i init n z a f.
Proof.
  intros * Ow Distinct (prefix & y & e & out & post & b & site & T & rs &
    Size & Run & Step & End & Here & Outside & Direct & replace & dest & w & tail & -> & Path).
  destruct Direct as (pi & G & tau & F & s & flag & q & val & k & N & g &
    Event & Past & Led & Base & Map & Put & Lost & Root & _).
  injection Event as <- <- <-.
  exists prefix,y,out,post,b,site,T,rs,g,pi,G,tau,F,s,replace,dest,w,k,N.
  refine (conj Size (conj Run (conj Step (conj End (conj Here (conj Outside
    (conj Past (conj Led (conj Base (conj Map (conj Put (conj (eq_sym Root) _)))))))))))).
  exact (NativeUnrCheckSlots.map_effect_at i G tau F s replace dest w k N a f T rs g tail
    Ow Led Map Put (eq_sym Root) Distinct Path Lost).
Qed.

Lemma cached_not_empty : forall M a g j v, fetch M (cached a g j) = Some v ->
  fetch M (field a F_values_) <> Some (map_value T_values []).
Proof.
  intros * Get Empty. unfold fetch,current in *.
  cbn [root at_cell stamped NativeCxxValue.member NativeUnrSource.row_at version NativeCxxValue.path app] in *.
  destruct (lookup a M) as [[stamp obj]|] eqn:Found;[|discriminate Get].
  cbn [generation contents] in *. destruct (Nat.eqb g stamp);[|discriminate Get].
  cbn [path_get] in *. destruct (step_get (PField F_values_) obj) as [w|];[|discriminate Get].
  injection Empty as ->. destruct j;discriminate Get.
Qed.

Definition cache_edit i init es z a :=
  exists prefix y out post b site rs g pi G tau F s replace dest w k N,
    let p := A.client_point (fst (snd y)) in let e := ChangeCell replace dest w in
    let d := (tau,Running (Write replace dest w k) F s) in
    es = prefix ++ e :: post /\
    runs (NativeUnrTableRouting.initial i init) prefix y /\ stepP y = Some (e,out) /\
    runs out post z /\ A.active (fst (snd y)) = (b,AtClient site p) /\
    H.outside NativeUnrBufferJoin.join (snd (snd p)) = true /\
    reaches drawing reply event count (stepping i) pi (begun i init) d /\
    NativeUnrBufferJoin.led i G d /\ B.observes i p d /\
    map_at T_values rs g s (field a F_values_) /\ assign replace (memory s) dest w = Some N /\
    root dest = a /\ NativeUnrCheckSlots.map_effect N a F_values_ T_values rs replace dest w /\
    (NativeCxxValue.path dest = [PField F_values_] -> replace = true).

Lemma edit_or_reset : forall i init es z s a,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  forall value, fetch (memory s) (field a F_values_) = Some value ->
  fetch (memory s) (field a F_values_) <> Some (map_value T_values []) ->
  forall pre x post rs, es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
  client_loss i init rs a x post z ->
  cache_edit i init es z a \/
  (rs <> [] /\ exists prefix t rest,
      es = prefix ++ rest /\ runs (NativeUnrTableRouting.initial i init) prefix t /\
      client_loss i init [] a t rest z).
Proof.
  intros * Ready Check Ow Fit Earlier Prior Life value Read Nonempty pre x post rs Split Prefix
    (before & y & e & out & rest & Parts & Walk & Change & Client & RunOut &
      b & start & rho & d & back & Here & _ & _ & _ & Move & _ & _ & Safe).
  pose proof (routed_join _ _ _ _ _ Prefix Walk) as Head.
  assert (Cut : es = (pre ++ before) ++ e :: rest) by (rewrite Split,Parts,app_assoc;reflexivity).
  assert (Size : List.length (pre ++ before) + S (List.length rest) <= List.length es)
    by (rewrite Cut,(length_app (pre ++ before) (e :: rest));reflexivity).
  assert (One : stepP y = Some (e,out)).
  { destruct Change as (? & ? & ? & ? & ? & ? & ? & _ & _ & Step & _). exact Step. }
  destruct (client_assignment i init (List.length es) Ready Ow Fit Earlier
    (pre ++ before) y e out a F_values_ T_values rs
    ltac:(exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Size)) Head Change Client b start Here)
    as [Outside Direct].
  destruct Client as (b' & site & back' & _ & AtBack & _ & _ & Zero & Shape).
  assert (Same : back' = back).
  { destruct Shape as [(r & E & wait & ctx & st & final & Text & _)|
      (r & u & hist & call & _ & _ & _ & _ & Step)].
    - rewrite Here in Text. discriminate.
    - rewrite Move in Step. now injection Step. }
  rewrite Same in AtBack.
  destruct (changed_path i init es z s a F_values_ Ready Check Ow Fit Earlier Life
    (pre ++ before) y e out rest b start T_values rs Size Head One RunOut Here Change
    Zero Outside Direct F_values_ value Read) as (replace & dest & w & tail & -> & Path).
  destruct Direct as (pi & G & tau & F & m & flag & q & val & k & N & g &
    Event & Past & Led & Base & Map & Put & Lost & Root & _).
  injection Event as <- <- <-.
  pose proof (NativeUnrCheckSlots.map_effect_at i G tau F m replace dest w k N a F_values_ T_values rs g tail
    Ow Led Map Put (eq_sym Root) ltac:(discriminate) Path Lost) as Effect.
  assert (Edited : (NativeCxxValue.path dest = [PField F_values_] -> replace = true) ->
                   cache_edit i init es z a).
  { intro Done. exists (pre ++ before),y,out,rest,b,start,rs,g,pi,G,tau,F,m,replace,dest,w,k,N.
    exact (conj Cut (conj Head (conj One (conj RunOut (conj Here (conj Outside
      (conj Past (conj Led (conj Base (conj Map (conj Put (conj (eq_sym Root)
      (conj Effect Done))))))))))))). }
  destruct Effect as [(Full & After & Diff & [Replace|[Reset Init]])|
    (j & suffix & key & val & tag & first & lhs & second & rhs & updated & Row & _)].
  - left. exact (Edited (fun _ => proj1 Replace)).
  - right. assert (Empty : w = map_value T_values []).
    { destruct Init as [(base & _ & _ & Fresh)|Moved];[exact (Fresh eq_refl)|exact Moved]. }
    split;[intro Old;rewrite Old in Diff;contradiction|].
    exists ((pre ++ before) ++ [ChangeCell replace dest w]),out,rest.
    split;[rewrite Cut,<- (app_assoc (pre ++ before) [ChangeCell replace dest w] rest);reflexivity|].
    pose proof (one_more _ _ _ _ _ Head One) as BaseStep. split;[exact BaseStep|].
    apply (only_client_loss _ _ _ _ _ _ _ Safe).
    assert (Memory : N = client_memory back).
    { destruct (client_pace _ _ _ _ _ _ _ Ready Past Base Outside Move)
        as (active & last & _ & Run & Image).
      unfold on,stepping,pace in Run. cbn [snd fst NativeUnrMachine.step NativeUnrMachine.perform rest_of] in Run.
      rewrite Put in Run. injection Run as <-.
      destruct back as [E [policy code]],Image as [_ At]. cbn [snd] in At.
      inversion At;subst;reflexivity. }
    destruct Change as (hist & start' & events & last & old & stamp & current &
      Was & _ & _ & _ & Follow & Final & _ & _ & Low & Now & _).
    destruct (continued _ _ _ _ _ _ _ Ready Was Follow) as (More & theta & Moved).
    pose proof (NativeUnrTableChangedStep.observed_memory _ _ _ _ Final Now) as Store.
    rewrite AtBack in Store. rewrite Memory,<-Store,Empty in After.
    destruct (NativeUnrTableStable.current_map T_values [] current (field a F_values_) eq_refl)
      as [[g' Clear]|Impossible];[|contradiction].
    refine (NativeUnrTableChangedStep.first_changed_step NativeUnrTableCacheTag.launched_cache i init (List.length es)
      Ready Ow Fit Earlier Prior _ _ _ RunOut _ _ _ _ _ _ _ _ _
      BaseStep _ Moved Final Now Clear eq_refl (Nat.lt_le_trans _ _ _ Low More)
      (proj1 (proj2 (builder_field i init es z s a Ready Ow Fit Earlier Life))) Nonempty).
    rewrite (length_app (pre ++ before) [_]). cbn [List.length]. lia.
  - left. apply Edited. rewrite Row. discriminate.
Qed.

Lemma cache_edit_at : forall i init es z s a,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  cache_write i init es z s a ->
  forall value, fetch (memory s) (field a F_values_) = Some value ->
  fetch (memory s) (field a F_values_) <> Some (map_value T_values []) ->
  cache_edit i init es z a.
Proof.
  intros * Ready Check Ow Fit Earlier Prior Life
    (pre & r & v & e & t & w & post & q & rows & Split & Prefix & Step &
      Tail & _ & _ & _ & _ & Lost & _) value Read Nonempty.
  pose proof (edit_or_reset i init es z s a Ready Check Ow Fit Earlier Prior Life
    value Read Nonempty) as Next.
  destruct (Next (pre ++ [e]) (t,w) post rows ltac:(rewrite Split,<-app_assoc;reflexivity)
    (one_more _ _ _ _ _ Prefix Step) Lost)
    as [Done|(_ & front & u & rest & Parts & Begin & Another)];[exact Done|].
  destruct (Next front u rest [] Parts Begin Another) as [Done|[Impossible _]];
    [exact Done|contradiction].
Qed.

Definition read_cache i init es z :=
  exists R b site u tau q f K own h,
    let p := at_host i tau own h (Load q f) K in
    let s := src own h in
    z = (R,(A.Point (b,AtClient site p) p [] u,0)) /\
    (exists a, cache_birth i init es z a /\
       forall g j, q = cached a g j ->
       builder_lifetime i init es z s a /\
       (~ row_origin i init (List.length es) (fst R) (Load q f) s ->
        (cache_write i init es z s a /\ targeted i init (List.length es) z a F_values_ /\
         assigned_field i init (List.length es) z a F_values_ /\ cache_edit i init es z a) \/
        (cache_history i init (List.length es) (fst R) s a /\ other_demand (fst R) s a g j f))).

Theorem classify_cache : forall i init es R b site u tau q f K own h,
  let p := at_host i tau own h (Load q f) K in
  let z := (R,(A.Point (b,AtClient site p) p [] u,0)) in
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  requests_rows i init (List.length es) (fst R) (Load q f) (src own h) ->
  forall prefix x post sigma held mem j args k J,
  es = prefix ++ post -> runs (NativeUnrTableRouting.initial i init) prefix x -> runs x post z ->
  D.classified_at_load i init es z prefix x post sigma held mem j args k J ->
  read_cache i init es z.
Proof.
  intros * Ready Check Ow Fit Earlier Prior Request prefix x post sigma held mem j args k J
    Cut Before After [_ Birth]. exists R,b,site,u,tau,q,f,K,own,h. split;[reflexivity|].
  destruct (actual_birth i init es R b site u tau q f K own h prefix x post _ _ _ _ _ _ _ _
    Cut Before Birth) as (a & Decl & Live).
  exists a. split;[exact Decl|]. intros g index Eq. subst q.
  assert (Visible : In a (map fst (memory (src own h))) /\
    exists w, fetch (memory (src own h)) (field a F_values_) = Some w).
  { destruct Request as (v & l & term & ds & back & path & t0 & w0 & t1 & w1 & rho & own' & h' & K' & Read & _).
    exact (cached_visible _ _ _ _ _ Read). }
  destruct Visible as [Member [value Read]]. specialize (Live Member). split;[exact Live|].
  intro Missing.
  assert (Run : runs (NativeUnrTableRouting.initial i init) es z).
  { rewrite Cut. exact (routed_join _ _ _ _ _ Before After). }
  destruct (cache_at_builder NativeUnrTableCacheTag.launched_cache i init Ready Ow Fit es z
    (src own h) a Run Earlier Prior Live) as [History|Change].
  + right. split;[exact History|].
    exact (other_request _ _ _ _ _ _ _ _ _ Ready Ow Fit Earlier Prior History Request Missing).
  + left. split;[exact Change|].
    pose proof (changed_cache i init es z (src own h) a Ready Check Ow Fit Earlier Live Change value Read) as Target.
    split;[exact Target|]. split.
    * exact (map_assignment i init (List.length es) z a F_values_ Ow ltac:(discriminate) Target).
    * refine (cache_edit_at i init es z (src own h) a Ready Check Ow Fit Earlier Prior
        Live Change value Read _).
      destruct Request as (v & l & term & ds & back & path & t0 & w0 & t1 & w1 & rho & own' & h' & K' & At & _).
      exact (cached_not_empty _ _ _ _ _ At).
Qed.
