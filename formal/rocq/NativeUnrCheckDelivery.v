(* The last table operation before a copy demand has returned to the
   client. Retain the exact delivered site and the caller's saved heap. *)
From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableStorage NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin
  NativeUnrTableRevisit NativeUnrTableBufferFrame NativeUnrTableCopiedRows NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableSorted NativeUnrTableRequests NativeUnrTableRouting.
From CppL Require NativeUnrBufferSource NativeCxxLogic NativeUnrTableRangeSteps NativeUnrTableBuilder.
From CppL Require NativeUnrCheckResume NativeUnrTableBuildSystemCall NativeUnrTableBuildSystem
  NativeUnrTableSystemResume.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation is_sub := NativeUnrTableRangeSteps.subscript.
Local Abbreviation body := (walk segment event segment_step).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).

Module C := NativeUnrCheckResume.
Module T := NativeUnrTableBuildSystemCall.
Module S := NativeUnrTableSystemResume.

Lemma first_call_later : forall i init es z a,
  first_builder_call i init es z a ->
  forall suffix last, runs z suffix last ->
  first_builder_call i init (es ++ suffix) last a.
Proof.
  intros * (Q & pre & y & post & tau & own & h & K & k & pc & pl & ps & goal & facts & ret &
    q & f & count & M & ds & limits & G & Fs & P & places & refute & p & -> & Prefix & Body & Rest)
    suffix last Tail.
  exists Q,pre,y,(post ++ suffix),tau,own,h,K,k,pc,pl,ps,goal,facts,ret,
    q,f,count,M,ds,limits,G,Fs,P,places,refute,p.
  split;[now rewrite app_assoc|].
  exact (conj Prefix (conj (routed_join _ _ _ _ _ Body Tail) Rest)).
Qed.

Definition delivery i init es z prefix x post :=
  exists pre R b site policy pi tau own h K id args k t fs returned q y suffix num,
    let cmd := Invoke id args k in let s := src own h in
    let prev := at_host i tau own h cmd K in
    let before := (R,(A.Point (b,AtClient site prev) prev [] policy,0)) in
    let history := prefix ++ pre in
    post = pre ++ fs ++ suffix /\ es = history ++ fs ++ suffix /\
    List.length history < List.length es /\
    runs x pre before /\ runs (initial i init) history before /\
    past_to i init pi (tau,Running cmd K s) /\ B.observes i prev (tau,Running cmd K s) /\
    calling (snd before) = Some prev /\ locate (fst R) prev = Some t /\
    runs before fs y /\ runs y suffix z /\
    body (AtSite t prev) fs (AtClient returned q) /\ client_ending q /\
    snd y = (A.outside (delivered (is_sub prev) (AtClient returned q)) returned q,num) /\
    (P.compared_put prev = false -> num = 0) /\
    fst (fst y) = save (fst R) returned /\ snd (fst y) = (None,None) /\ before_dispatch y suffix /\
    builder_at_request i init history before own h cmd /\
    exists a, first_builder_call i init es z a.

Lemma last_delivery : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall prefix post R b site sigma own h k K pc pl goal ds limits G Fs P args,
  let c := Invoke T.system_variant args k in
  let first := at_host i sigma own h c K in
  let x := (R,(A.outside b site first,0)) in let M := memory (src own h) in
  es = prefix ++ post -> runs (initial i init) prefix x -> runs x post z ->
  C.system_data M (Invoke T.system_variant args) pc pl goal ds limits G Fs P ->
  forall current, at_client z current ->
  (forall fs mid suffix rho out d result,
    let final := response_point (actual i) rho own out k K result 0 in
    let source := (rho,NativeUnrTableSearch.ends k K (State M d) result) in
    post = fs ++ suffix -> runs x fs mid -> runs mid suffix z -> at_client mid final ->
    B.client_at i final source -> next (src own h) < d ->
    NativeUnrTableBuildSystem.emitted_result ds limits G Fs P result -> False) ->
  before_dispatch x post \/ delivery i init es z prefix x post.
Proof.
  intros * Ready Ow Fit Earlier. intros * Cut Start Rest Input current Here Unanswered.
  destruct (last_request _ _ _ Rest) as [Quiet|(pre & [r v] & p & e & w & tail & Parts & Begin & Call & Step & End & Quiet)].
  { now left. }
  right. set (history := prefix ++ pre).
  assert (Lt : List.length history < List.length es)
    by (unfold history;rewrite Cut,Parts,!length_app;cbn [List.length];lia).
  pose proof (routed_join _ _ _ _ _ Start Begin) as Path.
  assert (EarlierAt : earlier i init (List.length history)).
  { intros pi0 lead u w0 cfg Len. exact (Earlier pi0 lead u w0 cfg (Nat.lt_trans _ _ _ Len Lt)). }
  destruct (after_member_client _ _ _ _ _ _ _ Step End Quiet Call Here)
    as (t & fs & y & suffix & returned & back & num & Found & Split & Body & Tail & Text & At & Saved & Idle & Done & Time & Last).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Path [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  change (calling v = Some p) in Call.
  destruct (called _ _ Call) as (flag & old & next & notes & policy & Eq & Mark).
  assert (Base : B.observes i p d).
  { rewrite Eq in View. change (B.observes i next d /\ next = p /\ notes = []) in View.
    now destruct View as [Base [-> _]]. }
  destruct p as [E [tau code]]. pose proof (proj1 Base) as Pick. cbn [fst] in Pick. subst E.
  destruct code as [op J held mem| | |];try discriminate Mark. destruct op;try discriminate Mark.
  set (cmd := Invoke i0 args0 k0) in *.
  set (prev := at_host i tau held mem cmd J) in *.
  assert (Shape : v = (A.Point (flag,AtClient old prev) prev [] policy,0)).
  { rewrite Eq in View. change (B.observes i next d /\ next = prev /\ notes = []) in View.
    now destruct View as [_ [-> ->]]. }
  clear Eq. subst v.
  pose proof (NativeUnrTableReceivers.running_source i tau held mem cmd J d Base) as D. subst d.
  assert (All : es = history ++ fs ++ suffix) by (unfold history;now rewrite Cut,Parts,Split,app_assoc).
  destruct Input as (a & f & sp & before & rest & value & ty & Form & Context & Limits & Locals & Typed & Window & Goal & Valid & Size & Facts).
  pose proof (f_equal (fun invoke => invoke k) Form) as E. unfold T.system_call in E. injection E as ->.
  destruct (S.system_read_since i init history (r,(A.Point (flag,AtClient old prev) prev [] policy,0))
    Ready Ow Fit EarlierAt prefix pre R b site (turn (actual i)) sigma own h k K pc pl goal ds limits G Fs P
    a f sp before rest value ty r flag old policy tau cmd J held mem eq_refl Start Begin eq_refl Mark
    Context Limits Locals Typed Window Goal Valid Size Facts) as [Return|[Builder _]].
  { destruct Return as (lead & mid & remain & picks & out & clock & result & Link & Head & Run & Present & Live & Late & Good).
    exfalso. refine (Unanswered lead mid (remain ++ fs ++ suffix) picks out clock result _
      Head _ Present Live Late Good).
    - rewrite Parts,Split,Link,<- app_assoc. reflexivity.
    - exact (routed_join _ _ _ _ _ Run (routed_join _ _ _ _ _ Body Tail)). }
  exists pre,r,flag,old,policy,pi,tau,held,mem,J,i0,args0,k0,t,fs,returned,back,y,suffix,num.
  split;[now rewrite Parts,Split|].
  refine (conj All (conj Lt (conj Begin (conj Path (conj Past (conj Base (conj Call (conj Found
    (conj Body (conj Tail (conj Text (conj Done (conj At (conj Time (conj Saved (conj Idle
    (conj Last (conj Builder _)))))))))))))))))).
  destruct Builder as (addr & _ & First & _). exists addr.
  rewrite All. exact (first_call_later _ _ _ _ _ First _ _ (routed_join _ _ _ _ _ Body Tail)).
Qed.

From CppL Require NativeUnrCheckSystem.
Module G := NativeUnrCheckSystem.

Definition classified i init es z prefix x post sigma held mem j args k K :=
  let c := Invoke j args k in let first := at_host i sigma held mem c K in
  let start := (sigma,Running c K (src held mem)) in
  let M := memory (src held mem) in let n := next (src held mem) in
  (before_dispatch x post /\ G.guard_copy i first start k K n post z) \/
  (delivery i init es z prefix x post /\ G.until_member i first x post z held n /\
    exists pc rows goal pl locals, j = T.system_variant /\
      args = [RLoc pc; RVal rows; RLoc goal; RLoc pl; RVal locals] /\
      G.reached_declaration i first x post z held k K M n rows locals).

Lemma classify_copy : forall i init es z prefix x post sigma held mem j args k K,
  let c := Invoke j args k in let first := at_host i sigma held mem c K in
  forall b site, snd x = (A.outside b site first,0) -> runs x post z ->
  forall current, at_client z current -> at_table current = false ->
  G.active_read i x post z sigma held mem j args k K ->
  before_dispatch x post \/ delivery i init es z prefix x post ->
  classified i init es z prefix x post sigma held mem j args k K.
Proof.
  intros * Here Run current End Off [Guard|[Probe Decl]] Last.
  - left. split;[|exact Guard].
    destruct Guard as (rho & own & h & q & f & J & pi & fs & _ & Walk & _).
    exact (proj1 (client_gap _ _ _ Walk _ _ _ _ Here Run)).
  - right. split;[|now split].
    destruct Last as [Quiet|Done];[|exact Done]. exfalso.
    destruct Probe as (front & y & tail & rho & h & cmd & J & M & d &
      Cut & Before & After & At & Walk & Table & _).
    destruct (client_gap _ _ _ Walk _ _ _ _ Here Before) as [_ (flag & old & Shape)].
    destruct tail as [|e tail].
    + inversion After;subst. destruct End as [s Seen], At as [t Reached].
      rewrite Seen in Reached. injection Reached as _ Eq. rewrite <- Eq in Table. congruence.
    + pose proof (Quiet front y e tail Cut Before) as NoneAt.
      rewrite Shape in NoneAt. cbn [calling A.outside] in NoneAt.
      rewrite Table in NoneAt. discriminate.
Qed.
