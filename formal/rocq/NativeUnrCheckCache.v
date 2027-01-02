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

From CppL Require NativeUnrBufferStack NativeUnrBufferReview.

Lemma no_typed_move : forall v fields, moved_from v <> VObj C_TypedTerm fields.
Proof.
  intros v fields. destruct v;try discriminate. cbn [moved_from].
  match goal with
  | |- context[Pos.eqb ?c s_pair] => destruct (Pos.eqb c s_pair) eqn:Test;[|discriminate];
      intro Eq;injection Eq as -> _;discriminate Test
  end.
Qed.

Definition edit_source i G tau F s replace dest w k f (rs : list (value * value)) :=
  let d := (tau,Running (Write replace dest w k) F s) in
  let observed := @NativeUnrBufferStack.same_container
    (NativeUnrBufferReview.Reading (NativeUnrTableCacheTag.earlier_read i (G,d))) dest w in
  (NativeCxxValue.path dest = [PField f] -> NativeUnrBufferStack.plain_update_field f = false ->
     replace = true -> observed) /\
  (forall j, NativeCxxValue.path dest = [PField f;PRow j] ->
     replace = false /\ exists key item, nth_error rs j = Some (key,item) /\
       w = moved_from (VPair key item)) /\
  (forall j, NativeCxxValue.path dest = [PField f;PRow j;PField s_first] ->
     forall fields, w <> VObj C_TypedTerm fields).

Lemma field_edit_source : forall i G tau F s replace dest w k N a f T rs g,
  owed i -> NativeUnrBufferJoin.led i G (tau,Running (Write replace dest w k) F s) ->
  map_at T rs g s (field a f) -> assign replace (memory s) dest w = Some N ->
  root dest = a -> NativeUnrCheckSlots.map_effect N a f T rs replace dest w ->
  edit_source i G tau F s replace dest w k f rs.
Proof.
  intros * Ow Run Map Put Root Effect.
  split.
  { intros Path Guard ->.
    refine (proj2 (NativeUnrTableCacheTag.protected_container _ _ _ _ _ _ _ _ [] f
      Ow Run Path Guard (or_intror _))).
    destruct Map as (v & Lookup & _ & Field).
    change (lookup a (memory s) = Some (Cell g v)) in Lookup.
    change (path_get [PField f] v = Some (map_value T rs)) in Field.
    unfold assign in Put. unfold fetch. rewrite Root,Lookup in Put |- *.
    destruct (current dest _);[|discriminate].
    change (exists o kt vt entries, path_get (NativeCxxValue.path dest) v = Some (VMap o kt vt entries)).
    rewrite Path,Field. do 4 eexists;reflexivity. }
  split;[exact (NativeUnrCheckSlots.pair_write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Run Map Put Root Effect)|].
  intros j Path fields Eq.
  destruct (NativeUnrCheckSlots.nested_object _ _ _ _ _ _ _ _ _ [PField f;PRow j] (PField s_first)
    Ow Run Path ltac:(discriminate) (or_intror eq_refl) _ _ Eq) as [_ (old & _ & Move)].
  exact (no_typed_move old fields (eq_trans (eq_sym Move) Eq)).
Qed.

From CppL Require NativeKernelLinearValues NativeKernelDefine.

Lemma direct_key_write : forall i G tau F s replace dest w k f rs j suffix
    key item c first lhs second rhs updated,
  edit_source i G tau F s replace dest w k f rs ->
  NativeCxxValue.path dest = PField f :: PRow j :: suffix ->
  nth_error rs j = Some (key,item) ->
  path_set suffix w (VPair key item) = Some (VObj c [(first,lhs);(second,rhs)]) ->
  list_set j (lhs,rhs) rs = Some updated ->
  suffix = [] \/ suffix = [PField s_first] ->
  forall keys, map fst updated <> map NativeKernelLinearValues.enc_key keys.
Proof.
  intros * (_ & Pair & Key) Path Index Write Change Direct keys Typed.
  pose proof (NativeKernelDefine.list_get_set _ _ _ _ _ Change) as At.
  pose proof (in_map fst _ _ (nth_error_In _ _ At)) as Found.
  rewrite Typed in Found. apply in_map_iff in Found as ([[u sign] term] & Eq & _).
  change (enc_typed u sign term = lhs) in Eq.
  destruct Direct as [->| ->].
  - destruct (Pair _ Path) as [_ (a & b & Hit & Move)]. rewrite Index in Hit. injection Hit as <- <-.
    rewrite Move in Write.
    change (Some (VPair (moved_from key) (moved_from item)) = Some (VObj c [(first,lhs);(second,rhs)])) in Write.
    injection Write as _ _ <- _ _. exact (no_typed_move key _ (eq_sym Eq)).
  - change (Some (VPair w item) = Some (VObj c [(first,lhs);(second,rhs)])) in Write. injection Write as _ _ <- _ _.
    exact (Key _ Path _ (eq_sym Eq)).
Qed.

Definition field_transition f T i init es z a
    (keep : list (value * value) -> bool -> place -> value -> NativeCxxLogic.heap -> Prop) :=
  exists prefix y out post b site rs g pi G tau F s replace dest w k N,
    let p := A.client_point (fst (snd y)) in let e := ChangeCell replace dest w in
    let d := (tau,Running (Write replace dest w k) F s) in
    es = prefix ++ e :: post /\
    runs (NativeUnrTableRouting.initial i init) prefix y /\ stepP y = Some (e,out) /\
    runs out post z /\ A.active (fst (snd y)) = (b,AtClient site p) /\
    H.outside NativeUnrBufferJoin.join (snd (snd p)) = true /\
    reaches drawing reply event count (stepping i) pi (begun i init) d /\
    NativeUnrBufferJoin.led i G d /\ B.observes i p d /\
    map_at T rs g s (field a f) /\ assign replace (memory s) dest w = Some N /\
    root dest = a /\ NativeUnrCheckSlots.map_effect N a f T rs replace dest w /\
    (edit_source i G tau F s replace dest w k f rs /\
     (forall U, NativeUnrBufferStack.table_field f = Some U ->
       T = U /\ (NativeCxxValue.path dest = [PField f] ->
         exists updated, w = map_value T updated /\ (updated <> [] ->
           replace = true /\ NativeUnrTableCacheTag.map_revision i (G,d) dest T updated)))) /\
    keep rs replace dest w N.

Definition cache_transition := field_transition F_values_ T_values.

Definition cache_edit i init es z a :=
  cache_transition i init es z a
    (fun _ replace dest _ _ => NativeCxxValue.path dest = [PField F_values_] -> replace = true).

Lemma next_field_edit : forall f T, f <> s_second -> forall i init es z s a,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  forall value, fetch (memory s) (field a f) = Some value ->
  forall pre x post rs, es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
  field_loss f T i init rs a x post z ->
  field_transition f T i init es z a (fun old _ _ _ N =>
    old = rs /\ forall updated, fetch N (field a f) = Some (map_value T updated) ->
    fetch (memory s) (field a f) <> Some (map_value T updated) ->
    exists prefix t rest, es = prefix ++ rest /\ runs (NativeUnrTableRouting.initial i init) prefix t /\
      List.length rest < List.length post /\ field_loss f T i init updated a t rest z).
Proof.
  intros f T Distinct. intros * Ready Check Ow Fit Earlier Prior Life value Read pre x post rs Split Prefix
    (before & y & e & out & rest & Parts & Walk & Change & Client & RunOut &
      b & start & rho & d & back & Here & _ & _ & _ & Move & _ & _ & Safe).
  pose proof (routed_join _ _ _ _ _ Prefix Walk) as Head.
  assert (Cut : es = (pre ++ before) ++ e :: rest) by (rewrite Split,Parts,app_assoc;reflexivity).
  assert (Size : List.length (pre ++ before) + S (List.length rest) <= List.length es)
    by (rewrite Cut,(length_app (pre ++ before) (e :: rest));reflexivity).
  assert (One : stepP y = Some (e,out)).
  { destruct Change as (? & ? & ? & ? & ? & ? & ? & _ & _ & Step & _). exact Step. }
  destruct (client_assignment i init (List.length es) Ready Ow Fit Earlier
    (pre ++ before) y e out a f T rs
    ltac:(exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) Size)) Head Change Client b start Here)
    as [Outside Direct].
  destruct Client as (b' & site & back' & _ & AtBack & _ & _ & Zero & Shape).
  assert (Same : back' = back).
  { destruct Shape as [(r & E & wait & ctx & st & final & Text & _)|
      (r & u & hist & call & _ & _ & _ & _ & Step)].
    - rewrite Here in Text. discriminate.
    - rewrite Move in Step. now injection Step. }
  rewrite Same in AtBack.
  destruct (changed_path i init es z s a f Ready Check Ow Fit Earlier Life
    (pre ++ before) y e out rest b start T rs Size Head One RunOut Here Change
    Zero Outside Direct f value Read) as (replace & dest & w & tail & -> & Path).
  destruct Direct as (pi & G & tau & F & m & flag & q & val & k & N & g &
    Event & Past & Led & Base & Map & Put & Lost & Root & _).
  injection Event as <- <- <-.
  pose proof (NativeUnrCheckSlots.map_effect_at i G tau F m replace dest w k N a f T rs g tail
    Ow Led Map Put (eq_sym Root) Distinct Path Lost) as Effect.
  exists (pre ++ before),y,out,rest,b,start,rs,g,pi,G,tau,F,m,replace,dest,w,k,N.
  refine (conj Cut (conj Head (conj One (conj RunOut (conj Here (conj Outside
    (conj Past (conj Led (conj Base (conj Map (conj Put (conj (eq_sym Root)
    (conj Effect _))))))))))))).
  split.
  { split;[exact (field_edit_source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ow Led Map Put (eq_sym Root) Effect)|].
    intros U Known.
    destruct Change as (history & current & events & last & t & stamp & t' &
      _ & Obs & _ & _ & _ & _ & _ & _ & Low & _).
    pose proof (single_view _ _ _ _ Zero Outside Obs Base) as Eq. subst current.
    change (a < count (tau,Running (Write replace dest w k) F m)) in Low.
    rewrite (P.on_time _ _ _ Obs) in Low.
    destruct (allocated_builder_at_write _ _ _ _ _ _ Ready Check Ow Fit Earlier Life
      _ _ _ _ _ _ _ _ _ Head ltac:(lia) Zero Outside Base Low)
      as (H & fields & initk & Run & Born & _ & Fresh).
    destruct (NativeUnrTableCacheTag.table_image_at_write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f U
      Check Ow Run Born Known (Fresh _ _ Known) (eq_sym Root) Put Map) as [TypeOf Written].
    split;[exact TypeOf|]. intro Full.
    destruct Effect as [(_ & Updated & _ & Mode)|
      (j & tail' & key & val & tag & first & lhs & second & rhs & updated & Row & _)].
    2: { rewrite Full in Row. discriminate. }
    destruct (Written w Updated) as [items Eq]. exists items. split;[exact Eq|]. intro Many.
    destruct Mode as [[-> _]|[_ Reset]].
    - split;[reflexivity|]. refine (NativeUnrTableCacheTag.nonempty_replacement _ _ _ _ _ _ _ _ [] f _ _
        Ow Led Full _ Eq Many).
      unfold NativeUnrBufferStack.plain_update_field. unfold NativeUnrBufferStack.table_field in Known.
      destruct (Pos.eqb f F_values_), (Pos.eqb f F_variables_), (Pos.eqb f F_divisions_),
        (Pos.eqb f F_ranges_);try reflexivity;discriminate.
    - exfalso. apply Many.
      assert (Empty : w = map_value T []).
      { destruct Reset as [(base & _ & _ & Init)|Moved];[|exact Moved].
        rewrite TypeOf. exact (Init _ Known). }
      rewrite Eq in Empty. unfold map_value in Empty. now injection Empty. }
  split;[reflexivity|]. intros updated After Nonempty.
  exists ((pre ++ before) ++ [ChangeCell replace dest w]),out,rest.
  split;[rewrite Cut,<- (app_assoc (pre ++ before) [ChangeCell replace dest w] rest);reflexivity|].
  pose proof (one_more _ _ _ _ _ Head One) as BaseStep. split;[exact BaseStep|].
  split;[rewrite Parts,length_app;cbn [List.length];lia|].
  apply (only_field_loss _ _ _ _ _ _ _ _ _ Safe).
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
  rewrite AtBack in Store. rewrite Memory,<-Store in After.
  destruct (NativeUnrTableStable.current_map T updated current (field a f) eq_refl)
    as [[g' Clear]|Impossible];[|contradiction].
  refine (NativeUnrTableChangedStep.first_changed_step NativeUnrTableCacheTag.launched_cache i init (List.length es)
    Ready Ow Fit Earlier Prior _ _ _ RunOut _ _ _ _ _ _ _ _ _
    BaseStep _ Moved Final Now Clear eq_refl (Nat.lt_le_trans _ _ _ Low More)
    (proj1 (proj2 (builder_field i init es z s a Ready Ow Fit Earlier Life))) Nonempty).
  rewrite (length_app (pre ++ before) [_]). cbn [List.length]. lia.
Qed.

Lemma next_cache_edit : forall i init es z s a,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  forall value, fetch (memory s) (field a F_values_) = Some value ->
  forall pre x post rs, es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
  client_loss i init rs a x post z ->
  cache_transition i init es z a (fun old _ _ _ N =>
    old = rs /\ forall updated, fetch N (field a F_values_) = Some (map_value T_values updated) ->
    fetch (memory s) (field a F_values_) <> Some (map_value T_values updated) ->
    exists prefix t rest, es = prefix ++ rest /\ runs (NativeUnrTableRouting.initial i init) prefix t /\
      List.length rest < List.length post /\ client_loss i init updated a t rest z).
Proof. exact (next_field_edit F_values_ T_values ltac:(discriminate)). Qed.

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
  intros * Ready Check Ow Fit Earlier Prior Life value Read Nonempty pre x post rs Split Prefix Loss.
  destruct (next_cache_edit i init es z s a Ready Check Ow Fit Earlier Prior Life
    value Read pre x post rs Split Prefix Loss)
    as (start & y & out & rest & b & site & old & g & pi & G & tau & F & m & replace & dest & w & k & N &
        Cut & Head & One & RunOut & Here & Outside & Past & Led & Base & Map & Put & Root & Effect & Tag & -> & Next).
  assert (Edited : (NativeCxxValue.path dest = [PField F_values_] -> replace = true) ->
                   cache_edit i init es z a).
  { intro Done.
    exists start,y,out,rest,b,site,rs,g,pi,G,tau,F,m,replace,dest,w,k,N.
    exact (conj Cut (conj Head (conj One (conj RunOut (conj Here (conj Outside
      (conj Past (conj Led (conj Base (conj Map (conj Put (conj Root (conj Effect (conj Tag Done)))))))))))))). }
  destruct Effect as [(Full & After & Diff & [Replace|[Reset Init]])|
    (j & suffix & key & val & tag & first & lhs & second & rhs & updated & Row & _)].
  - left. exact (Edited (fun _ => proj1 Replace)).
  - right. assert (Empty : w = map_value T_values []).
    { destruct Init as [(base & _ & _ & Fresh)|Moved];[exact (Fresh T_values eq_refl)|exact Moved]. }
    split;[intro Old;rewrite Old in Diff;contradiction|].
    rewrite Empty in After. destruct (Next [] After Nonempty) as (prefix & t & tail & Eq & Start & _ & Lost).
    exists prefix,t,tail. exact (conj Eq (conj Start Lost)).
  - left. apply Edited. rewrite Row. discriminate.
Qed.

From CppL Require NativeCxxHeapLogic NativeCxxOperands.

Definition observed_rows (full : bool) s cmd (rs now : list (value * value)) :=
  if full then now = rs else match observed_receiver s cmd with
  | Some _ => List.length now = List.length rs
  | None => map fst now = map fst rs
  end.

Definition image_crossing (full : bool) f T s cmd (test : list (value * value) -> Prop) old (replace : bool) dest (w : value) N :=
  test old /\
  ((NativeCxxValue.path dest = [PField f] /\
    ((exists updated, w = map_value T updated /\ ~ test updated) \/
     ((forall updated, w <> map_value T updated) /\ NativeUnrBufferStack.table_field f = None))) \/
   exists j tail updated,
     NativeCxxValue.path dest = PField f :: PRow j :: tail /\
     (if full then True else
      ((exists child rest, tail = PField s_first :: child :: rest) \/
      ((tail = [] \/ tail = [PField s_first]) /\
       forall keys, map fst updated <> map NativeKernelLinearValues.enc_key keys)) /\
      observed_receiver s cmd = None) /\
     fetch N (field (root dest) f) = Some (map_value T updated) /\
     List.length updated = List.length old /\ ~ test updated).

Definition image_edits full f T i init es z s cmd a rs :=
  field_transition f T i init es z a (image_crossing full f T s cmd (observed_rows full s cmd rs)) /\
  (forall U, NativeUnrBufferStack.table_field f = Some U ->
    T = U /\ exists final, fetch (memory s) (field a f) = Some (map_value T final)) /\
  forall final, fetch (memory s) (field a f) = Some (map_value T final) ->
    ~ observed_rows full s cmd rs final /\
    field_transition f T i init es z a (image_crossing full f T s cmd (fun old => ~ observed_rows full s cmd final old)).

Definition query_rows := observed_rows false.
Definition crossing := image_crossing false.
Definition field_query_edit f T s cmd rs := crossing f T s cmd (query_rows s cmd rs).
Definition observed_edits := image_edits false.
Definition query_edit := field_query_edit F_values_ T_values.

Lemma decide_image : forall full s cmd rs now,
  observed_rows full s cmd rs now \/ ~ observed_rows full s cmd rs now.
Proof.
  intros. unfold observed_rows.
  assert (Dec : forall u v : NativeCxxValue.value, {u = v} + {u <> v}).
    { intros u v. destruct (NativeCxxOperands.value_same u v) eqn:Test.
      - left. now apply NativeCxxOperands.value_same_iff.
      - right. intros ->. rewrite (proj2 (NativeCxxOperands.value_same_iff v v) eq_refl) in Test. discriminate. }
  destruct full.
  { assert (Pair : forall x y : value * value, {x=y} + {x<>y}) by (decide equality).
    destruct (list_eq_dec Pair now rs);[now left|now right]. }
  destruct (observed_receiver s cmd);[apply Nat.eq_decidable|].
  destruct (list_eq_dec Dec (map fst now) (map fst rs));[now left|now right].
Qed.

Lemma decide_query : forall s cmd rs now,
  query_rows s cmd rs now \/ ~ query_rows s cmd rs now.
Proof. exact (decide_image false). Qed.

(* Cross the first change in the chosen observation. The same induction
   detects loss of the saved image and acquisition of the requested image. *)
Lemma image_change : forall full f T, f <> s_second -> forall i init es z s a cmd,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  forall value, fetch (memory s) (field a f) = Some value ->
  forall pre x post rs, es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
  field_loss f T i init rs a x post z ->
  forall test : list (NativeCxxValue.value * NativeCxxValue.value) -> Prop,
  test rs -> (forall now, test now \/ ~ test now) ->
  (forall old now, test old -> observed_rows full s cmd old now -> test now) ->
  (forall now, test now -> fetch (memory s) (field a f) <> Some (map_value T now)) ->
  field_transition f T i init es z a (image_crossing full f T s cmd test).
Proof.
  intros full f T Distinct. intros * Ready Check Ow Fit Earlier Prior Life value Read pre x post original
    Split Prefix Loss test Same Decide Respect Mismatch.
  enough (Follow : forall n pre x post rs,
    n = List.length post -> es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
    field_loss f T i init rs a x post z -> test rs ->
    field_transition f T i init es z a (image_crossing full f T s cmd test)).
  { exact (Follow _ _ _ _ _ eq_refl Split Prefix Loss Same). }
  clear pre x post Split Prefix Loss Same. intro n. induction n as [n IH] using lt_wf_ind.
  intros pre x post rs Bound Split Prefix Loss Same.
  destruct (next_field_edit f T Distinct i init es z s a Ready Check Ow Fit Earlier Prior Life
    value Read pre x post rs Split Prefix Loss)
    as (start & y & out & rest & b & site & old & g & pi & G & tau & F & m & replace & dest & w & k & N &
        Cut & Head & One & RunOut & Here & Outside & Past & Led & Base & Map & Put & Root & Effect & Tag & -> & Next).
  assert (Finish : image_crossing full f T s cmd test rs replace dest w N ->
                   field_transition f T i init es z a (image_crossing full f T s cmd test)).
  { intro Done.
    exists start,y,out,rest,b,site,rs,g,pi,G,tau,F,m,replace,dest,w,k,N.
    exact (conj Cut (conj Head (conj One (conj RunOut (conj Here (conj Outside
      (conj Past (conj Led (conj Base (conj Map (conj Put (conj Root (conj Effect (conj Tag Done)))))))))))))). }
  assert (Follow : forall updated,
    fetch N (field a f) = Some (map_value T updated) ->
    (~ test updated -> image_crossing full f T s cmd test rs replace dest w N) ->
    field_transition f T i init es z a (image_crossing full f T s cmd test)).
  { intros updated After Different.
    destruct (Decide updated) as [Agree|Lost];[|exact (Finish (Different Lost))].
    destruct (Next updated After (Mismatch updated Agree)) as (prefix & t & tail & Eq & Start & Short & Loss').
    exact (IH (List.length tail) ltac:(lia) prefix t tail updated eq_refl Eq Start Loss' Agree). }
  destruct Effect as [(Full & After & _ & Kind)|Row].
  - set (items := match w with VMap _ _ _ us => us | _ => [] end).
    destruct (NativeCxxOperands.value_same w (map_value T items)) eqn:Test.
    + apply NativeCxxOperands.value_same_iff in Test. rewrite Test in After.
      apply (Follow _ After). intro Diff.
      split;[exact Same|left]. split;[exact Full|left]. exists items. now split.
    + assert (Other : forall us, w <> map_value T us).
      { intros us Eq. unfold items in Test. rewrite Eq in Test.
        change (NativeCxxOperands.value_same (map_value T us) (map_value T us) = false) in Test.
        rewrite (proj2 (NativeCxxOperands.value_same_iff _ _) eq_refl) in Test. discriminate. }
      apply Finish. split;[exact Same|left]. split;[exact Full|right]. split;[exact Other|].
      destruct (NativeUnrBufferStack.table_field f) as [U|] eqn:Known;[|reflexivity].
      destruct (proj2 (proj2 Tag U eq_refl) Full) as [us [Present _]]. exact (False_rect _ (Other us Present)).
  - destruct Row as (j & suffix & key & val & tag & first & lhs & second & rhs & updated &
      Path & _ & Item & Write & Edit & _ & After).
    pose proof (NativeCxxHeapLogic.list_set_length _ _ _ _ _ Edit) as Size.
    apply (Follow _ After). intro Diff.
    split;[exact Same|right]. exists j,suffix,updated. split;[exact Path|].
    split;[|rewrite Root;exact (conj After (conj Size Diff))].
    destruct full;[exact I|].
    destruct (observed_receiver s cmd) as [q|] eqn:Seen.
    { exfalso. apply Diff. refine (Respect _ _ Same _). unfold observed_rows. now rewrite Seen. }
    split;[|reflexivity].
    assert (Direct := direct_key_write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (proj1 Tag) Path Item Write Edit).
    destruct suffix as [|st tail].
    { right. split;[now left|apply Direct;now left]. }
    destruct st as [name| | | | | | |];try discriminate Write.
    cbn [path_set step_get VPair field_get] in Write.
    destruct (Pos.eqb name s_first) eqn:First.
    + apply Pos.eqb_eq in First. subst name. destruct tail as [|child path'].
      * right. split;[now right|apply Direct;now right].
      * left. now exists child,path'.
    + destruct (Pos.eqb name s_second) eqn:Second;[|discriminate].
      destruct (path_set tail w val) as [v|];[|discriminate].
      apply Pos.eqb_eq in Second. subst name. injection Write as _ _ <- _ _.
      exfalso. apply Diff. refine (Respect _ _ Same _). unfold observed_rows. rewrite Seen.
      rewrite (list_set_at _ _ _ _ _ Item) in Edit. injection Edit as <-.
      pose proof (row_set_keys j rhs rs) as Keys. unfold row_set in Keys. now rewrite Item in Keys.
Qed.

Lemma changes_from_image : forall full f T, f <> s_second -> forall i init es z s a cmd,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  forall value, fetch (memory s) (field a f) = Some value ->
  forall pre x post rs, es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
  field_loss f T i init rs a x post z ->
  (forall now, observed_rows full s cmd rs now ->
    fetch (memory s) (field a f) <> Some (map_value T now)) ->
  image_edits full f T i init es z s cmd a rs.
Proof.
  intros full f T Distinct. intros * Ready Check Ow Fit Earlier Prior Life value Read pre x post rs Split Prefix Loss Mismatch.
  pose proof (image_change full _ _ Distinct _ _ _ _ _ _ cmd Ready Check Ow Fit Earlier Prior Life
    value Read pre x post rs Split Prefix Loss) as Trace.
  assert (Changed : field_transition f T i init es z a (image_crossing full f T s cmd (observed_rows full s cmd rs))).
  { refine (Trace (observed_rows full s cmd rs) _ (decide_image full _ _ _) _ Mismatch).
    - unfold observed_rows. destruct full, (observed_receiver s cmd);reflexivity.
    - unfold observed_rows. destruct full, (observed_receiver s cmd);intros;congruence. }
  split;[exact Changed|]. split.
  - intros U Known. split.
    { destruct Changed as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
        _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & [_ Image] & _).
      exact (proj1 (Image U Known)). }
    destruct (NativeUnrTableCacheTag.map_kind T value) eqn:Tag.
    { apply NativeUnrTableCacheTag.map_kind_is in Tag as [final ->]. now exists final. }
    exfalso.
    assert (Lost : forall now, True -> fetch (memory s) (field a f) <> Some (map_value T now)).
    { intros now _ Eq. rewrite Read in Eq. injection Eq as ->.
      apply Bool.diff_true_false. rewrite <- Tag. symmetry. apply NativeUnrTableCacheTag.map_kind_is. now exists now. }
    destruct (Trace (fun _ => True) I (fun _ => or_introl I) (fun _ _ _ _ => I) Lost)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
          _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
          [[_ [(updated & _ & Bad)|[_ Impossible]]]|(j & path & updated & _ & _ & _ & _ & Bad)]).
    + exact (Bad I).
    + congruence.
    + exact (Bad I).
  - intros final Now. split;[exact (fun Eq => Mismatch _ Eq Now)|].
    refine (Trace (fun old => ~ observed_rows full s cmd final old) _ _ _ _).
    + intro Eq. refine (Mismatch final _ Now). unfold observed_rows in *.
      destruct full, (observed_receiver s cmd);now symmetry.
    + intro old. destruct (decide_image full s cmd final old);[right;tauto|now left].
    + unfold observed_rows. destruct full, (observed_receiver s cmd);intros;congruence.
    + intros old Different Same. rewrite Now in Same. unfold map_value in Same. injection Same as ->.
      apply Different. unfold observed_rows. destruct full, (observed_receiver s cmd);reflexivity.
Qed.

Lemma observation_change : forall f T, f <> s_second -> forall i init es z s a cmd,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  forall value, fetch (memory s) (field a f) = Some value ->
  forall pre x post rs, es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
  field_loss f T i init rs a x post z ->
  forall test : list (NativeCxxValue.value * NativeCxxValue.value) -> Prop,
  test rs -> (forall now, test now \/ ~ test now) ->
  (forall old now, test old -> query_rows s cmd old now -> test now) ->
  (forall now, test now -> fetch (memory s) (field a f) <> Some (map_value T now)) ->
  field_transition f T i init es z a (crossing f T s cmd test).
Proof. exact (image_change false). Qed.

Lemma observed_changes : forall f T, f <> s_second -> forall i init es z s a cmd,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  forall value, fetch (memory s) (field a f) = Some value ->
  forall pre x post rs, es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
  field_loss f T i init rs a x post z ->
  (forall now, query_rows s cmd rs now ->
    fetch (memory s) (field a f) <> Some (map_value T now)) ->
  observed_edits f T i init es z s cmd a rs.
Proof. exact (changes_from_image false). Qed.

Lemma field_count_edit : forall f T, f <> s_second -> forall i init es z s a cmd,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  forall value, fetch (memory s) (field a f) = Some value ->
  forall pre x post rs, es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
  field_loss f T i init rs a x post z ->
  (forall now, query_rows s cmd rs now ->
    fetch (memory s) (field a f) <> Some (map_value T now)) ->
  field_transition f T i init es z a (field_query_edit f T s cmd rs).
Proof.
  intros * Different. intros * Ready Check Ow Fit Earlier Prior Life value Read pre x post rs Split Prefix Loss Mismatch.
  exact (proj1 (observed_changes _ _ Different _ _ _ _ _ _ cmd Ready Check Ow Fit Earlier Prior Life
    value Read pre x post rs Split Prefix Loss Mismatch)).
Qed.

Lemma count_edit : forall i init es z s a cmd,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> builder_lifetime i init es z s a ->
  forall value, fetch (memory s) (field a F_values_) = Some value ->
  forall pre x post rs, es = pre ++ post -> runs (NativeUnrTableRouting.initial i init) pre x ->
  client_loss i init rs a x post z ->
  (forall now, query_rows s cmd rs now ->
    fetch (memory s) (field a F_values_) <> Some (map_value T_values now)) ->
  cache_transition i init es z a (query_edit s cmd rs).
Proof. exact (field_count_edit F_values_ T_values ltac:(discriminate)). Qed.

From CppL Require NativeUnrTableInput NativeUnrTableSites NativeKernelLinearValues NativeUnrTableCacheRegions.

Definition cache_query s cmd a :=
  observed_receiver s cmd = Some (field a F_values_) \/
  exists idx w sign v k, cmd = Invoke 135 [RLoc (field a F_values_);RLoc (at_cell idx)] k /\
    NativeKernelLinearValues.key_fits (w,sign,v) /\
    fetch (memory s) (at_cell idx) = Some (enc_typed w sign v).

Definition changed_values full i init es (z : point) s cmd a :=
  exists slot tag t rs,
    addresses (fst (fst z)) (field a F_values_) = Some slot /\
    NativeUnrTableSites.table_in (memory (space (fst (fst z)))) slot tag t /\
    NativeUnrTableCompared.values_kept (memory (space (fst (fst z)))) t rs /\
    image_edits full F_values_ T_values i init es z s cmd a rs.

Definition replaced_cache := changed_values false.

Definition cache_demand (full : bool) s cmd a :=
  if full then exists value, fetch (memory s) (field a F_values_) = Some value
  else cache_query s cmd a.

(* A find compares only keys. Keep the original payload ownership and
   the actual pair at the same key in the current map. *)
Lemma projected_keys : forall same D t rs (now : list (value * value)),
  NativeUnrTableCompared.shown same D t rs ->
  map fst now = map fst rs ->
  NativeUnrTableCompared.shown (fun M physical current =>
    exists key old, In (key,old) rs /\ In (key,current) now /\
      same M physical old) D t now.
Proof.
  intros same D t rs now Held Same.
  unfold NativeUnrTableCompared.shown in *.
  assert (Build : forall xs ys : list (value * value), Forall2 (fun p q => fst p = fst q /\
     same D (snd p) (snd q)) xs ys ->
     forall zs : list (value * value), incl ys rs -> incl zs now -> map fst zs = map fst ys ->
     Forall2 (fun p q => fst p = fst q /\
       exists key old, In (key,old) rs /\ In (key,snd q) now /\
         same D (snd p) old) xs zs).
  { intros xs ys P. induction P as [|[key raw] [k old] xs ys [Eq Owner] _ IH];
      intros [|[q current] zs] Before After Order;try discriminate Order;[constructor|].
    cbn [map fst] in Order. injection Order as -> Tail. constructor.
    - split;[exact Eq|]. exists k,old. split;[apply Before;now left|].
      split;[apply After;now left|exact Owner].
    - apply IH;[intros r Hr;apply Before;now right|intros r Hr;apply After;now right|exact Tail]. }
  exact (Build _ _ Held now (incl_refl _) (incl_refl _) Same).
Qed.

Lemma shown_at_keys : forall D t rs (now : list (value * value)),
  NativeUnrTableCompared.shown NativeUnrTableCompared.expression_shown D t rs ->
  map fst now = map fst rs ->
  NativeUnrTableCompared.shown (fun M physical current =>
    exists key old, In (key,old) rs /\ In (key,current) now /\
      NativeUnrTableCompared.expression_shown M physical old) D t now.
Proof. exact (projected_keys NativeUnrTableCompared.expression_shown). Qed.

Lemma cache_demand_edit : forall full i init es z s a,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> runs (NativeUnrTableRouting.initial i init) es z ->
  (declaration_path i init es z s a \/ NativeUnrTableLastCache.builder_lifetime i init es z s a) ->
  forall pi tau K cmd,
  reaches drawing reply event count (stepping i) pi (begun i init) (tau,Running cmd K s) ->
  cache_demand full s cmd a ->
  ~ row_origin i init (List.length es) (fst (fst z)) cmd s ->
  (full = true /\ cache_history i init (List.length es) (fst (fst z)) s a) \/
  changed_values full i init es z s cmd a.
Proof.
  intros * Ready Check Ow Fit Earlier Prior Run Path pi tau K cmd Past Hit Missing.
  pose proof NativeUnrTableCacheTag.launched_cache as Empty.
  assert (Visible : exists value, fetch (memory s) (field a F_values_) = Some value).
  { destruct full;[exact Hit|]. destruct Hit as [Hit|(idx & w & sign & v0 & k & -> & _)].
    - exact (observed_visible _ _ _ _ _ _ _ _ Ready Past Hit).
    - destruct (NativeUnrTableInput.searched_map _ _ _ _ _ _ _ _ _ _ _ Ready Past (or_introl eq_refl) I)
        as (o & key & val & entries & Seen). eexists;exact Seen. }
  destruct Visible as (value & Read).
  assert (Life : builder_lifetime i init es z s a).
  { destruct Path as [Path|Life];[|exact Life].
    apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    unfold fetch in Read. change (root (field a F_values_)) with a in Read.
    destruct (lookup a (memory s)) as [cell|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct (cache_at_builder Empty i init Ready Ow Fit es z s a Run Earlier Prior Life)
    as [History|(pre & r & v & e & data & node & post & q & rows & Split & Prefix & Step &
      Tail & Addr & Event & Safe & Lost & Loss & _)].
  { destruct full;[left;now split|]. exfalso. apply Missing. left;right. exists a.
    split;[left;left;now left|]. destruct Hit;[now left|right;now left]. }
  right.
  pose proof Loss as (before & y & j & out & rest & _ & _ &
    (rho & d & fs & last & old & g & after & _ & _ & _ & _ & _ & _ & _ & Map & _) & _).
  assert (History : cache_history i init (List.length es) (fst (fst z)) old a).
  { apply (history_at_last i init es z a old). rewrite (map_fetch _ _ _ _ _ Map).
    exists pre,r,v,e,data,node,post,q.
    exact (conj Split (conj Prefix (conj Step (conj Tail (conj Addr (conj Event Safe)))))). }
  destruct (cached_table Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ History)
    as (slot & tag & t & rs & stamp & At & Table & Values & Keys & Previous).
  pose proof (map_fetch _ _ _ _ _ Previous) as Get. rewrite (map_fetch _ _ _ _ _ Map) in Get.
  unfold map_value in Get. injection Get as ->.
  exists slot,tag,t,rs. split;[exact At|]. split;[exact Table|]. split;[exact Values|].
  refine (changes_from_image full F_values_ T_values ltac:(discriminate) _ _ _ _ _ _ cmd Ready Check Ow Fit Earlier Prior Life value Read
    (pre ++ [e]) (data,node) post rs ltac:(rewrite Split,<-app_assoc;reflexivity)
    (one_more _ _ _ _ _ Prefix Step) Loss _).
  intros now Size Fetch. destruct full.
  { change (now = rs) in Size. subst now. exact (Lost Fetch). }
  apply Missing. left;left.
  destruct (NativeUnrTableInput.fetched_rows s _ _ _ _ now Fetch) as (gen & Current).
  unfold observed_rows in Size. destruct Hit as [Hit|(idx & w & sign & v0 & k & -> & Valid & Key)].
  - rewrite Hit in Size.
    assert (SizeAt : read_size (fst (fst z)) (memory s) (next s) (field a F_values_)).
    { exists T_values,now,gen,slot,tag,t.
      split;[exact At|]. split;[exact Current|]. split;[exact Table|].
      exact (eq_trans Size (NativeUnrTableCompared.shown_length _ _ _ _ (proj1 Values))). }
    pose proof (observed_link _ _ _ _ _ _ _ _ _ Ready Past Hit SizeAt) as Link.
    destruct cmd;try discriminate Hit. intros _ _ _ _. exact Link.
  - change (map fst now = map fst rs) in Size.
    unfold NativeUnrTableCacheRegions.cache_keys in Keys. rewrite <- Size in Keys.
    intros _ _ _ _. destruct s as [M c].
    exact (NativeUnrTableReceivers.AtTypedFind _ _ _ _ T_values _ now slot tag t w sign v0
      (field a F_values_) idx gen k At eq_refl eq_refl Table (shown_at_keys _ _ _ _ (proj1 Values) Size)
      Keys Valid Key Current).
Qed.

Lemma observed_cache_edit : forall i init es z s a,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> runs (NativeUnrTableRouting.initial i init) es z ->
  declaration_path i init es z s a ->
  forall pi tau K cmd,
  reaches drawing reply event count (stepping i) pi (begun i init) (tau,Running cmd K s) ->
  cache_query s cmd a ->
  ~ row_origin i init (List.length es) (fst (fst z)) cmd s -> replaced_cache i init es z s cmd a.
Proof.
  intros * Ready Check Ow Fit Earlier Prior Run Path pi tau K cmd Past Hit Missing.
  destruct (cache_demand_edit false _ _ _ _ _ _ Ready Check Ow Fit Earlier Prior Run (or_introl Path)
    _ _ _ _ Past Hit Missing) as [[Bad _]|Changed];[discriminate|exact Changed].
Qed.

From CppL Require NativeUnrTableWriteFrame NativeUnrTableFieldFrame NativeUnrTableChangedStep
  NativeUnrTableRegionUpdate.

Definition field_query s cmd a f :=
  observed_receiver s cmd = Some (field a f) \/
  exists addr w sign v k rs, cmd = Invoke 135 [RLoc (field a f);RLoc (at_cell addr)] k /\
    NativeKernelLinearValues.key_fits (w,sign,v) /\
    fetch (memory s) (at_cell addr) = Some (enc_typed w sign v) /\
    fetch (memory s) (field a f) = Some (map_value T_variables rs) /\
    NativeUnrTableCacheRegions.cache_keys rs.

Definition field_demand (full : bool) s cmd a f :=
  if full then exists T rs, fetch (memory s) (field a f) = Some (map_value T rs) /\
    (uses_index s cmd (field a f) T rs \/ uses_typed s cmd (field a f) T rs)
  else field_query s cmd a f.

Definition changed_image full i init es (z : point) s cmd a f :=
  exists slot tag t T,
    addresses (fst (fst z)) (field a f) = Some slot /\
    NativeUnrTableSites.table_in (memory (space (fst (fst z)))) slot tag t /\
    image_edits full f T i init es z s cmd a (rows t).

Definition replaced_field := changed_image false.

Lemma field_demand_edit : forall full i init es z s a f,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> declaration_path i init es z s a ->
  other_table f ->
  forall pi tau K cmd,
  reaches drawing reply event count (stepping i) pi (begun i init) (tau,Running cmd K s) ->
  field_demand full s cmd a f ->
  ~ row_origin i init (List.length es) (fst (fst z)) cmd s -> changed_image full i init es z s cmd a f.
Proof.
  intros * Ready Check Ow Fit Earlier Prior Path Field pi tau K cmd Past Hit Missing.
  pose proof NativeUnrTableCacheTag.launched_cache as Empty.
  assert (Visible : exists value, fetch (memory s) (field a f) = Some value).
  { destruct full.
    { destruct Hit as (U & rows & Get & _). eexists;exact Get. }
    destruct Hit as [Read|(_ & _ & _ & _ & _ & rs & _ & _ & _ & Get & _)].
    - exact (observed_visible _ _ _ _ _ _ _ _ Ready Past Read).
    - eexists;exact Get. }
  destruct Visible as (value & Read).
  assert (Life : builder_lifetime i init es z s a).
  { apply (lifetime_at_call _ _ _ _ _ _ Ready Ow Fit Earlier). split;[exact Path|].
    unfold fetch in Read. change (root (field a f)) with a in Read.
    destruct (lookup a (memory s)) as [cell|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct (proj1 (builder_image_at Empty _ _ Ready Ow Fit _ _ _ _ _ Earlier Prior Life Field))
    as (pre & x & post & Cut & Begin & Tail & site & back & q & T & rs & Here & Get & Window & Stored).
  assert (Source : exists old, fetch (memory old) (field a f) = Some (map_value T rs)).
  { destruct back as [E [picks [op frames own h|exc frames own h| |]]];try discriminate Get;
      exists (src own h);exact Get. }
  destruct Source as (old & Before).
  destruct (physical_rows Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _
    (match Stored old Before with or_introl H => or_introl H | or_intror H => or_intror (proj2 H) end))
    as (slot & tag & t & stamp & At & Table & _ & Eq). subst rs.
  assert (Mismatch : forall now, observed_rows full s cmd (rows t) now ->
      fetch (memory s) (field a f) <> Some (map_value T now)).
  { intros now Same Got. apply Missing. left;left.
    destruct full.
    { change (now = rows t) in Same. subst now.
      destruct Hit as (U & current & ReadNow & Use).
      rewrite Got in ReadNow. destruct T as [kt vt ord], U as [kt' vt' ord'].
      unfold map_value in ReadNow. cbn [i_order i_key i_value] in ReadNow.
      injection ReadNow as <- <- <- <-.
      specialize (Stored s Got). destruct Use as [Index|Typed].
      - destruct Stored as [Known|[Order _]].
        + exact (use_index Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ Known (or_introl Index)).
        + exfalso. apply Order. destruct Index as [[Eq _]|[Eq _]];[exact Eq|now rewrite Eq].
      - exact (use_typed_rows Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _
          (match Stored with or_introl H => or_introl H | or_intror H => or_intror (proj2 H) end) Typed). }
    destruct T as [kt vt ord].
    destruct (NativeUnrTableInput.fetched_rows s _ ord kt vt now Got) as (gen & Current).
    unfold observed_rows in Same.
    destruct Hit as [Hit|(addr & w & sign & v & k & rs & -> & Valid & Key & Saved & Keys)].
    - rewrite Hit in Same.
      assert (SizeAt : read_size (fst (fst z)) (memory s) (next s) (field a f)).
      { exists (Instance kt vt ord),now,gen,slot,tag,t. split;[exact At|]. split;[exact Current|].
        split;[exact Table|]. exact (eq_trans Same (eq_sym (cells_length t))). }
      pose proof (observed_link _ _ _ _ _ _ _ _ _ Ready Past Hit SizeAt) as Link.
      destruct cmd;try discriminate Hit. intros _ _ _ _. exact Link.
    - rewrite Got in Saved. unfold map_value,T_variables in Saved. cbn [i_order i_key i_value] in Saved.
      injection Saved as -> -> -> <-. change (map fst now = map fst (rows t)) in Same.
      intros _ _ _ _. destruct s as [M c].
      exact (NativeUnrTableReceivers.AtTypedFind _ _ _ _ T_variables _ now slot tag t w sign v
        (field a f) addr gen k At eq_refl eq_refl Table
        (projected_keys NativeUnrTableCompared.plain_shown _ _ _ _
          (proj2 (NativeUnrTableCompared.shown_plain _ _ _) eq_refl) Same) Keys Valid Key Current). }
  assert (Different : f <> s_second) by (destruct Field as [->|[->| ->]];discriminate).
  exists slot,tag,t,T. split;[exact At|]. split;[exact Table|].
  refine (changes_from_image full f T Different i init es z s a cmd Ready Check Ow Fit Earlier Prior
    Life value Read pre x post _ Cut Begin _ Mismatch).
  apply only_field_loss.
  - intros prefix y e out rest Split Head Step.
    pose proof (proj2 Window _ _ _ _ _ Split Head Step) as Kept.
    unfold NativeUnrTableFieldFrame.field_kept in Kept. unfold NativeUnrTableWriteFrame.preserves_map.
    destruct (snd (A.active (fst (snd y)))),(snd (A.active (fst (snd out))));try exact I.
    exact (Kept T).
  - exact (NativeUnrTableChangedStep.response_change Empty _ _ _ Ready Ow Fit Earlier Prior
      pre x post z site back (field a f) T (rows t) s Begin Tail ltac:(rewrite Cut,length_app;lia) Here eq_refl Get
      (proj1 (proj2 (builder_field i init es z s a Ready Ow Fit Earlier Life)))
      (Mismatch _ ltac:(unfold observed_rows;destruct full,(observed_receiver s cmd);reflexivity))).
Qed.

Lemma observed_field_edit : forall i init es z s a f,
  ready i -> checking i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) -> declaration_path i init es z s a ->
  other_table f ->
  forall pi tau K cmd,
  reaches drawing reply event count (stepping i) pi (begun i init) (tau,Running cmd K s) ->
  field_query s cmd a f ->
  ~ row_origin i init (List.length es) (fst (fst z)) cmd s -> replaced_field i init es z s cmd a f.
Proof. exact (field_demand_edit false). Qed.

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
