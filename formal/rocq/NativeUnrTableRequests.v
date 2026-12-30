From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableStorage NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin
  NativeUnrTableRevisit NativeUnrTableBufferFrame NativeUnrTableCopiedRows NativeUnrTableRowAccess
  NativeUnrTableSumRequest NativeUnrTableSorted NativeUnrTableRouting.
From CppL Require NativeUnrBufferSource NativeCxxLogic NativeUnrTableRangeSteps NativeUnrTableBuilder.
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

Definition client_ending (back : B.point) :=
  match snd (snd back) with H.PRunning _ _ _ _ | H.PUnwound _ _ _ _ => True | _ => False end.

Lemma text_ending : forall E wait ctx st e s back,
  segment_step (AtText E wait ctx st) = Some (e,AtClient s back) ->
  client_ending back.
Proof.
  intros * Step. cbn [segment_step] in Step.
  destruct (table_step E ctx st) as [[j final]|];[|discriminate].
  unfold deliver in Step. destruct (receive E wait final) as [[t p]|] eqn:Received;[|discriminate].
  injection Step as -> -> ->.
  destruct final as [m tau code|];[|discriminate]. destruct code as [| |result];try discriminate.
  destruct result;try discriminate.
  all: cbn [receive receive_site] in Received;unfold resume_site in Received;
    destruct (read_end _ _ _) as [[[saved r] digits]|];[|discriminate];
    injection Received as _ <-;destruct r;exact I.
Qed.

(* Stop at the first return to the client. A later request cannot
   overtake an executing member, including on an exceptional exit. *)
Definition at_client (z : point) (p : B.point) :=
  exists site, snd (A.active (fst (snd z))) = AtClient site p.

Lemma calling_client : forall v p, calling (snd (v : point)) = Some p -> at_client v p.
Proof.
  intros * Call. destruct (called _ _ Call) as (flag & site & c & notes & u & Eq & _).
  exists site. now rewrite Eq.
Qed.

Lemma text_until_client : forall x es z, runs x es z ->
  forall entry R flag E wait ctx st dest,
  let seg := AtText E wait ctx st in
  A.active (fst (snd x)) = (flag,seg) -> A.client_point (fst (snd x)) = entry ->
  fst (fst x) = R -> snd (snd x) = 0 -> at_client z dest ->
  exists fs y post site back num,
    es = fs ++ post /\ runs x fs y /\ runs y post z /\
    body seg fs (AtClient site back) /\
    snd y = (A.outside (delivered flag (AtClient site back)) site back,num) /\
    fst (fst y) = save R site /\ snd (fst y) = (None,None) /\
    client_ending back /\ (P.compared_put entry = false -> num = 0).
Proof.
  intros * Run. induction Run as [x|[r [[ [b seg] c rs u] m]] e [t w] es z One Tail IH];
    intros entry R flag E wait ctx st dest current At Caller Saved NoDigits Last.
  - destruct x as [r [[[b a] c rs u] m]]. cbn [fst snd A.active] in At.
    injection At as -> ->. destruct Last as [site Last]. discriminate Last.
  - cbn [fst snd A.active A.client_point] in At,Caller,Saved,NoDigits. subst c R.
    injection At as -> ->. unfold current in *.
    pose proof One as Actual. unfold stepP in One.
    set (v := (A.Point (flag,AtText E wait ctx st) entry rs u,m)) in *.
    assert (Select : select (fst r) v = Some v) by (destruct m;reflexivity).
    assert (Prepare : prepare r v = Some (fst r)).
    { destruct r as [R [[[l value]|] mark]];reflexivity. }
    rewrite Select,Prepare in One.
    destruct (P.stepP v) as [[j a]|] eqn:Step;[|discriminate].
    injection One as -> <- <-.
    unfold v,P.stepP,A.stepP in Step. cbn [fst A.active loan_step] in Step.
    destruct (segment_step (AtText E wait ctx st)) as [[j next]|] eqn:Move;[|discriminate].
    injection Step as -> <-.
    destruct next as [s p|env pending context cursor|s p].
    + cbn [segment_step] in Move. destruct (table_step E ctx st) as [[j' final]|];[|discriminate].
      unfold deliver in Move. destruct (receive E wait final) as [[t' p']|];discriminate.
    + destruct (IH entry (fst r) flag env pending context cursor dest eq_refl eq_refl
        ltac:(cbn [fst];erewrite finish_text by reflexivity;reflexivity) ltac:(now subst m) Last)
        as (fs & y & post & site & back & num & Cut & Prefix & Rest & Text & AtY & Keep & Time).
      exists (e::fs),y,post,site,back,num. split;[now rewrite Cut|]. split.
      * econstructor;[|exact Prefix]. exact Actual.
      * split;[exact Rest|]. split;[econstructor;eassumption|]. exact (conj AtY (conj Keep Time)).
    + eexists [e],_,es,s,p,_. split;[reflexivity|]. split.
      * econstructor;[exact Actual|constructor].
      * split;[exact Tail|]. split;[econstructor;[exact Move|constructor]|].
        split;[reflexivity|]. split;[cbn [fst];erewrite finish_text by reflexivity;reflexivity|].
        split;[reflexivity|]. split;[exact (text_ending _ _ _ _ _ _ _ Move)|]. intro No.
        subst m. cbn [P.advance P.duration A.active A.advance A.outside A.client_point fst snd]. now rewrite No.
Qed.

Lemma text_until : forall x es z, runs x es z ->
  forall entry R flag E wait ctx st dest,
  let seg := AtText E wait ctx st in
  A.active (fst (snd x)) = (flag,seg) -> A.client_point (fst (snd x)) = entry ->
  fst (fst x) = R -> snd (snd x) = 0 -> calling (snd z) = Some dest ->
  exists fs y post site back num,
    es = fs ++ post /\ runs x fs y /\ runs y post z /\
    body seg fs (AtClient site back) /\
    snd y = (A.outside (delivered flag (AtClient site back)) site back,num) /\
    fst (fst y) = save R site /\
    client_ending back /\ (P.compared_put entry = false -> num = 0).
Proof.
  intros * Run. intros * At Caller Saved Time Last.
  destruct (text_until_client _ _ _ Run entry R flag E wait ctx st dest At Caller Saved Time
    (calling_client _ _ Last)) as (fs & y & post & site & back & num & Cut & Head & Tail & Path & End & Keep & _ & Done).
  exists fs,y,post,site,back,num. exact (conj Cut (conj Head (conj Tail (conj Path (conj End (conj Keep Done)))))).
Qed.

Lemma member_until_client : forall x e es z start dest,
  runs x (e::es) z -> calling (snd x) = Some start -> at_client z dest ->
  exists s fs y post site back num,
    locate (fst (fst x)) start = Some s /\
    e::es = fs ++ post /\ runs x fs y /\ runs y post z /\
    body (AtSite s start) fs (AtClient site back) /\
    snd y = (A.outside (delivered (is_sub start) (AtClient site back)) site back,num) /\
    fst (fst y) = save (fst (fst x)) site /\ snd (fst y) = (None,None) /\
    client_ending back /\ (P.compared_put start = false -> num = 0).
Proof.
  intros [r v] e es z start dest Run Call Last.
  inversion Run as [|? j mid fs ? Step Tail];subst.
  destruct mid as [t w]. pose proof Step as Actual. unfold stepP,select in Step.
  cbn [snd] in Call. rewrite Call,(no_copy_at_call _ _ _ Call) in Step.
  destruct (locate (fst r) start) as [s|] eqn:Found;cbn [option_map] in Step;[|discriminate].
  destruct (P.stepP (launch s start)) as [[j a]|] eqn:One;[|discriminate].
  injection Step as -> <- <-.
  destruct (called _ _ Call) as (b & old & c & rs & policy & Eq & Table).
  unfold P.stepP,A.stepP,launch in One. cbn [A.active A.outside loan_step] in One.
  rewrite Table in One.
  destruct (segment_step (AtSite s start)) as [[j seg]|] eqn:Inner;[|discriminate].
  assert (Text : forward (is_sub start) (segment_step (AtSite s start)) =
      Some (j,(delivered (is_sub start) seg,seg))) by now rewrite Inner.
  destruct (A.launch_text _ _ _ _ _ _ Text) as [_ (E & wait & ctx & st & ->)].
  injection One as -> <-.
  destruct (text_until_client _ _ _ Tail start (fst r) (is_sub start) E wait ctx st dest
    eq_refl eq_refl ltac:(cbn [fst];rewrite (finish_launch _ _ _ _ _ _ Table);reflexivity) eq_refl Last)
    as (events & y & post & site & back & num & Cut & Prefix & Rest & Member & At & Saved & Time).
  exists s,(e::events),y,post,site,back,num. split;[exact Found|]. split;[now rewrite Cut|].
  split;[econstructor;eassumption|]. split;[exact Rest|].
  split;[econstructor;eassumption|]. exact (conj At (conj Saved Time)).
Qed.

Lemma member_until : forall x e es z start dest,
  runs x (e::es) z -> calling (snd x) = Some start -> calling (snd z) = Some dest ->
  exists s fs y post site back num,
    locate (fst (fst x)) start = Some s /\
    e::es = fs ++ post /\ runs x fs y /\ runs y post z /\
    body (AtSite s start) fs (AtClient site back) /\
    snd y = (A.outside (delivered (is_sub start) (AtClient site back)) site back,num) /\
    fst (fst y) = save (fst (fst x)) site /\
    client_ending back /\ (P.compared_put start = false -> num = 0).
Proof.
  intros * Run Call Last.
  destruct (member_until_client _ _ _ _ _ _ Run Call (calling_client _ _ Last))
    as (s & fs & y & post & site & back & num & Found & Cut & Head & Tail & Path & At & Saved & _ & Done).
  exists s,fs,y,post,site,back,num.
  exact (conj Found (conj Cut (conj Head (conj Tail (conj Path (conj At (conj Saved Done))))))).
Qed.

Lemma before_suffix : forall x pre y es, runs x pre y ->
  before_dispatch x (pre ++ es) -> before_dispatch y es.
Proof.
  intros * Run First fs w j post Parts Prefix.
  apply (First (pre ++ fs) w j post);[now rewrite Parts,app_assoc|].
  exact (routed_join _ _ _ _ _ Run Prefix).
Qed.

Lemma last_request : forall x es z, runs x es z ->
  before_dispatch x es \/
  exists pre y p e w tail, es = pre ++ e :: tail /\ runs x pre y /\ calling (snd y) = Some p /\
    stepP y = Some (e,w) /\ runs w tail z /\ before_dispatch w tail.
Proof.
  intros x es z Run. induction Run as [x|x j a fs z Step Rest IH].
  - left. intros [|] * Eq;discriminate.
  - destruct IH as [Quiet|(pre & y & p & e & w & tail & Cut & Prefix & Call & Next & Run & Quiet)].
    + destruct (calling (snd x)) as [p|] eqn:Call.
      * right. exists [],x,p,j,a,fs. split;[reflexivity|]. split;[constructor|].
        exact (conj Call (conj Step (conj Rest Quiet))).
      * left. intros [|b pre] y e post Parts Head.
        -- inversion Head;subst. exact Call.
        -- injection Parts as <- Cut. inversion Head as [|? ? t ? ? Move Tail];subst.
           rewrite Step in Move. injection Move as <-. exact (Quiet pre y e post eq_refl Tail).
    + right. exists (j::pre),y,p,e,w,tail. split;[now rewrite Cut|].
      split;[econstructor;eassumption|]. exact (conj Call (conj Next (conj Run Quiet))).
Qed.

Lemma after_member_client : forall x e w es z p q,
  stepP x = Some (e,w) -> runs w es z -> before_dispatch w es ->
  calling (snd x) = Some p -> at_client z q ->
  exists s fs y post site back num,
    locate (fst (fst x)) p = Some s /\
    e::es = fs ++ post /\ runs x fs y /\ runs y post z /\
    body (AtSite s p) fs (AtClient site back) /\
    snd y = (A.outside (delivered (is_sub p) (AtClient site back)) site back,num) /\
    fst (fst y) = save (fst (fst x)) site /\ snd (fst y) = (None,None) /\
    client_ending back /\ (P.compared_put p = false -> num = 0) /\
    before_dispatch y post.
Proof.
  intros * Step Run Quiet Call Last.
  destruct (member_until_client _ _ _ _ _ _ (Move _ _ _ _ _ _ _ _ Step Run) Call Last)
    as (s & fs & y & post & site & back & num & Found & Cut & Head & Tail & Path & At & Saved & Idle & Live & Time).
  exists s,fs,y,post,site,back,num. split;[exact Found|]. split;[exact Cut|].
  split;[exact Head|]. split;[exact Tail|]. split;[exact Path|].
  split;[exact At|]. split;[exact Saved|]. split;[exact Idle|]. split;[exact Live|]. split;[exact Time|].
  destruct fs as [|j fs];[inversion Path|].
  injection Cut as <- Eq. inversion Head as [|? ? a ? ? One More];subst.
  rewrite Step in One. injection One as <-. exact (before_suffix _ _ _ _ More Quiet).
Qed.

Lemma after_member : forall x e w es z p q,
  stepP x = Some (e,w) -> runs w es z -> before_dispatch w es ->
  calling (snd x) = Some p -> calling (snd z) = Some q ->
  exists s fs y post site back num,
    locate (fst (fst x)) p = Some s /\
    e::es = fs ++ post /\ runs x fs y /\ runs y post z /\
    body (AtSite s p) fs (AtClient site back) /\
    snd y = (A.outside (delivered (is_sub p) (AtClient site back)) site back,num) /\
    fst (fst y) = save (fst (fst x)) site /\
    client_ending back /\ (P.compared_put p = false -> num = 0) /\
    before_dispatch y post.
Proof.
  intros * Step Run Quiet Call Last.
  destruct (after_member_client _ _ _ _ _ _ _ Step Run Quiet Call (calling_client _ _ Last))
    as (s & fs & y & post & site & back & num & Found & Cut & Head & Tail & Text & At & Saved & _ & Done).
  exists s,fs,y,post,site,back,num.
  exact (conj Found (conj Cut (conj Head (conj Tail (conj Text (conj At (conj Saved Done))))))).
Qed.

(* The read filter is on the intervening client events only. Internal
   table cells and posted replies belong to the member's own walk. *)
Definition reads_again (M : NativeCxxLogic.heap) id args post cmd s :=
  match observed_receiver s cmd,target M id args with
  | Some p,Some raw =>
    match NativeCxxValue.path p with
    | PIdx _ :: _ => false
    | _ => same_place raw p && negb (existsb (NativeUnrTableBuilder.affects p) post)
    end
  | _,_ => false
  end.

Lemma read_flags : forall i tau own h K id args k,
  let c := Invoke id args k in let p := at_host i tau own h c K in
  mutates c = false -> is_sub p = false /\ P.compared_put p = false.
Proof.
  intros * Off.
  assert (Ne : id <> 136%positive /\ id <> 137%positive /\ id <> 138%positive).
  { unfold c in Off. repeat split;intros ->;discriminate. }
  destruct Ne as [Left [Right Sub]]. unfold p,c.
  split.
  - cbn [NativeUnrTableRangeSteps.subscript snd].
    repeat match goal with |- context [match ?j with _ => _ end] => destruct j;try reflexivity end.
    contradiction.
  - destruct args as [|[| |] rest];try reflexivity.
    cbn [P.compared_put fst snd].
    rewrite (proj2 (Pos.eqb_neq _ _) Left),(proj2 (Pos.eqb_neq _ _) Right). reflexivity.
Qed.

Lemma same_reader : forall i init pre u v tau own h K id args k s fs returned q
  x post z b active policy now held mem cmd stack n,
  let prev := at_host i tau own h (Invoke id args k) K in
  let next := at_host i now held mem cmd stack in
  List.length pre < n -> runs (initial i init) pre (u,v) -> calling v = Some prev ->
  locate (fst u) prev = Some s -> body (AtSite s prev) fs (AtClient returned q) ->
  client_ending q ->
  snd x = (A.outside (delivered (is_sub prev) (AtClient returned q)) returned q,0) ->
  fst (fst x) = save (fst u) returned ->
  runs (u,v) fs x -> runs x post z -> before_dispatch x post ->
  List.length (pre ++ fs) + List.length post <= n ->
  snd z = (A.Point (b,AtClient active next) next [] policy,0) ->
  mutates (Invoke id args k) = false ->
  reads_again (memory (src own h)) id args post cmd (src held mem) = true ->
  row_origin i init n (fst (fst z)) cmd (src held mem).
Proof.
  intros * Lt Run Call Found Text Back At Saved Prefix Tail Quiet Len End Read Hit.
  unfold reads_again in Hit.
  destruct (observed_receiver _ _) as [p|] eqn:Here;[|discriminate].
  destruct (target _ _ _) as [raw|] eqn:Receiver;[|discriminate].
  assert (Outside : outside_vector p).
  { unfold outside_vector. destruct (NativeCxxValue.path p) as [|[] rest];try discriminate;exact I. }
  assert (Ok : same_place raw p && negb (existsb (NativeUnrTableBuilder.affects p) post) = true).
  { destruct (NativeCxxValue.path p) as [|[] rest];try discriminate;exact Hit. }
  apply andb_true_iff in Ok. destruct Ok as [Same Keep]. apply negb_true_iff in Keep.
  pose proof (proj1 (read_flags i tau own h K id args k Read)) as Off.
  change (is_sub prev = false) in Off. rewrite Off in At.
  assert (Free : delivered false (AtClient returned q) = false)
    by (unfold delivered;destruct (snd (snd q));reflexivity).
  rewrite Free in At.
  right;right;right;right;right;right. exists p. split;[exact Here|]. left.
  split;[exact Outside|]. exists pre,u,v,tau,own,h,K,id,args,k,s,fs,returned,q,raw,
    (pre ++ fs),x,post,z,b,active,policy,now,held,mem,cmd,stack.
  split;[exact Lt|]. split;[exact Run|]. split;[exact Call|]. split;[exact Receiver|].
  split;[exact Same|]. split;[exact Read|]. split;[exact Found|]. split;[exact Text|].
  split;[exact Back|]. split;[exact Len|]. split;[exact (routed_join _ _ _ _ _ Run Prefix)|].
  split;[exact Tail|]. split;[exact Saved|]. split;[exact At|]. split.
  - destruct (unarmed_prefix _ _ _ Tail _ _ At Quiet) as (last & Walk & _).
    exists returned,q,last. exact (conj At (conj Walk Keep)).
  - exact (conj eq_refl (conj eq_refl End)).
Qed.

(* Exactly two kinds of prefixes still need a caller proof. Either this
   is the initial request, or the preceding return did not preserve a
   read of the present receiver. *)
Definition needs_caller i init es z cmd s :=
  before_dispatch (initial i init) es \/
  exists pre u v tau own h K id args k t fs returned q x post num,
    let prev := at_host i tau own h (Invoke id args k) K in
    List.length pre < List.length es /\ es = pre ++ fs ++ post /\
    runs (initial i init) pre (u,v) /\ calling v = Some prev /\
    locate (fst u) prev = Some t /\ body (AtSite t prev) fs (AtClient returned q) /\
    client_ending q /\
    snd x = (A.outside (delivered (is_sub prev) (AtClient returned q)) returned q,num) /\
    (P.compared_put prev = false -> num = 0) /\ fst (fst x) = save (fst u) returned /\
    runs (u,v) fs x /\ runs x post z /\ before_dispatch x post /\
    (mutates (Invoke id args k) = true \/ reads_again (memory (src own h)) id args post cmd s = false).

Theorem classify_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall r b site u tau cmd K own h,
  let current := at_host i tau own h cmd K in
  runs (initial i init) es z -> z = (r,(A.Point (b,AtClient site current) current [] u,0)) ->
  at_table current = true ->
  row_origin i init (List.length es) (fst r) cmd (src own h) \/ needs_caller i init es z cmd (src own h).
Proof.
  intros * Ready Ow Fit Earlier. intros * Run End Table.
  destruct (last_request _ _ _ Run) as [First|(pre & [a v] & p & e & w & tail & Parts & Start & Call & Step & Rest & Quiet)].
  { right;now left. }
  assert (Lt : List.length pre < List.length es)
    by (rewrite Parts,length_app;cbn [List.length];lia).
  assert (Last : calling (snd z) = Some current).
  { rewrite End. change ((if at_table current then Some current else None) = Some current). now rewrite Table. }
  destruct (after_member _ _ _ _ _ _ _ Step Rest Quiet Call Last)
    as (t & fs & x & post & out & q & num & Found & Cut & Head & Tail & Path & At & Saved & Back & Time & Private).
  assert (All : es = pre ++ fs ++ post) by now rewrite Parts,Cut.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  change (calling v = Some p) in Call.
  assert (Base : B.observes i p d).
  { destruct (called _ _ Call) as (flag & old & c & rs & policy & Eq & _). subst v.
    change (B.observes i c d /\ c = p /\ rs = []) in View. now destruct View as [Base [-> _]]. }
  destruct p as [E [rho code]]. pose proof (proj1 Base) as Pick. cbn [fst] in Pick. subst E.
  destruct (called _ _ Call) as (prevFlag & prevSite & c & notes & reply & _ & Mark).
  destruct code as [op J held mem| | |];try discriminate Mark. destruct op;try discriminate Mark.
  set (old := Invoke i0 args k) in *.
  destruct (mutates old || negb (reads_again (memory (src held mem)) i0 args post cmd (src own h))) eqn:Decide.
  - right;right. exists pre,a,v,rho,held,mem,J,i0,args,k,t,fs,out,q,x,post,num.
    split;[exact Lt|]. split;[exact All|]. split;[exact Start|]. split;[exact Call|].
    split;[exact Found|]. split;[exact Path|]. split;[exact Back|]. split;[exact At|].
    split;[exact Time|]. split;[exact Saved|]. split;[exact Head|]. split;[exact Tail|].
    split;[exact Private|]. now rewrite orb_true_iff,negb_true_iff in Decide.
  - rewrite orb_false_iff,negb_false_iff in Decide. destruct Decide as [Read Hit].
    specialize (Time (proj2 (read_flags i rho held mem J i0 args k Read))). subst num.
    left. replace r with (fst z) by now rewrite End.
    exact (same_reader i init pre a v rho held mem J i0 args k t fs out q x post z b site u tau own h cmd K
      (List.length es) Lt Start Call Found Path Back At Saved Head Tail Private
      ltac:(rewrite All,!length_app;lia) ltac:(now rewrite End) Read Hit).
Qed.
From CppL Require Import NativeUnrTableLoanGuard NativeUnrTableBuilderFrame NativeUnrTableSubtractCalls
  NativeUnrTableSecured NativeUnrTableStored NativeUnrTableAgreement NativeUnrTableAllocation.
From CppL Require NativeUnrTableCacheTag.

(* A pending reference must be consumed by the indicated source write
   before another table can be called. Keep the actual client state. *)
Definition paid_before i x post z returned :=
  exists gap r tau own h K k g j value w rest,
  let dest := referenced_term (receiver returned) g j in
  let before := at_host i tau own h (Write false dest value k) K in
  let y := (r,(A.outside true returned before,0)) in
  post = gap ++ ChangeCell false dest value :: rest /\
  runs x gap y /\ Forall passive gap /\ stepP y = Some (ChangeCell false dest value,w) /\
  runs w rest z /\ before_dispatch w rest.

Lemma payment_at_next : forall i x post z returned q dest,
  runs x post z -> before_dispatch x post -> calling (snd z) = Some dest ->
  snd x = (A.outside true returned q,0) -> guarded q -> payment_due i returned q ->
  paid_before i x post z returned.
Proof.
  intros * Run Quiet End At Guard
    (gap & tau & own & h & K & k & g & j & value & last & Path & Idle & Move).
  assert (Here : exists site, snd (A.active (fst (snd x))) = AtClient site q)
    by (rewrite At; exists returned;reflexivity).
  destruct (to_next_call _ _ _ Path _ _ _ _ Run Here End)
    as ([r v] & tail & -> & Prefix & Suffix & site & Active).
  destruct (pending_loan _ _ _ Prefix _ _ At Guard)
    as (back & Where & _).
  { intros l val InGap. rewrite Forall_forall in Idle. exact (Idle _ InGap). }
  cbn [snd] in Where. subst v. cbn [fst snd A.active A.outside] in Active.
  injection Active as <- ->.
  destruct (non_table_step_exact _ _ _ Move) as [Off Step].
  destruct (client_match _ _ _ Suffix _ (ex_intro _ returned eq_refl) Off _ End)
    as (e & w & mid & rest & -> & Take & Rest & _ & Actual).
  rewrite Step in Actual. injection Actual as <- <-.
  exists gap,r,tau,own,h,K,k,g,j,value,w,rest.
  split;[reflexivity|]. split;[exact Prefix|]. split;[exact Idle|].
  split;[exact Take|]. split;[exact Rest|].
  refine (before_suffix _ _ _ _ (one_more _ _ _ _ _ Prefix Take) _).
  rewrite <- app_assoc. exact Quiet.
Qed.

Lemma loan_due : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall R p returned q, launched_by i init n R p (AtClient returned q) ->
  is_sub p = true -> delivered true (AtClient returned q) = true ->
  guarded q /\ payment_due i returned q.
Proof.
  intros * Ready Ow Fit Earlier Prior R p returned q
    (pre & u & v & t & fs & Lt & Run & <- & Call & Found & Text) Sub Flag.
  pose proof NativeUnrTableCacheTag.launched_cache as Empty.
  destruct (prior_call (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ Lt Run Call) as (pi & rho & held & mem & stack & id & args & cont & Point & Past & View & Owned & Link).
  subst p.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (src held mem) as [M c] eqn:Source.
  destruct (space (fst u)) as [D m] eqn:Space.
  destruct (subscript_due i (fst u) rho held mem stack M c D m
    (Invoke id args cont) t fs returned q View Space Small Link Sub Found Text Flag)
    as [[[Addr [Object [Guard _]]] _] Due].
  exact (conj Guard Due).
Qed.

Lemma due_walk : forall i returned p fs q,
  walk B.point event non_table_step p fs q ->
  payment_due i returned p ->
  (forall l v, ~ In (ChangeCell false l v) fs) -> payment_due i returned q.
Proof.
  intros * Path. induction Path as [p|p e y fs z Step Tail IH];intros Due No.
  - exact Due.
  - refine (IH _ (fun l v InTail => No l v (or_intror InTail))).
    destruct Due as ([|j gap] & tau & own & h & K & k & g & ix & value & last & Run & Idle & MoveAt).
    + inversion Run;subst. rewrite MoveAt in Step. injection Step as <- _.
      exfalso. apply (No (referenced_term (receiver returned) g ix) value). now left.
    + inversion Run as [|? ? mid ? ? One Rest];subst.
      rewrite One in Step. injection Step as <- <-.
      inversion Idle;subst. exists gap,tau,own,h,K,k,g,ix,value,last.
      split;[exact Rest|]. now split.
Qed.

Theorem payment_in_run : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  forall pre r returned q post z dest,
  let x := (r,(A.outside true returned q,0)) in
  List.length pre <= n -> runs (initial i init) pre x ->
  runs x post z -> before_dispatch x post -> calling (snd z) = Some dest ->
  paid_before i x post z returned.
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Len Start Tail Quiet End.
  destruct (loan_prefix i init n Ready Ow Fit Earlier pre x Len Start)
    as (R & entry & back & recorded & previous & gap & By & Sub & Flag & Cut & Prefix & At & Saved & Walk & No).
  destruct (loan_due _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ By Sub Flag) as [Guard Due].
  destruct (pending_prefix _ _ _ Walk _ _ At Guard No) as (p & Back & Safe & _ & Route).
  change ((A.outside true returned q,0) = (A.outside true returned p,0)) in Back.
  injection Back as Eq. subst p.
  exact (payment_at_next i _ _ _ _ _ _ Tail Quiet End eq_refl Safe (due_walk _ _ _ _ _ Route Due No)).
Qed.

(* The caller can start at any point with the returned reference,
   including the instant it receives that reference. The runtime supplies
   the actual destination, generation, value and intervening client steps. *)
Definition after_subscript i init n R cmd s :=
  exists pre r returned q post z b site u tau own h K rs,
  let p := receiver returned in let x := (r,(A.outside true returned q,0)) in
  let current := at_host i tau own h cmd K in
  List.length pre + List.length post <= n /\ runs (initial i init) pre x /\
  runs x post z /\ before_dispatch x post /\
  (forall gap l v rest, post = gap ++ ChangeCell false l v :: rest ->
    Forall passive gap -> existsb (NativeUnrTableBuilder.affects p) rest = false) /\
  R = fst (fst z) /\ s = src own h /\ snd z = (A.Point (b,AtClient site current) current [] u,0) /\
  at_table current = true /\ fetch (memory s) p = Some (map_value T_terms rs) /\
  (observed_receiver s cmd = Some p \/ adjusting s cmd p T_terms rs).

Theorem from_subscript : forall i init n R cmd s,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  after_subscript i init n R cmd s -> after_payment i init n R cmd s.
Proof.
  intros * Ready Ow Fit Earlier Prior
    (pre & r & returned & q & post & z & b & site & u & tau & own & h & K & rs &
      Len & Run & Tail & Quiet & Clear & -> & -> & End & Table & Got & Use).
  set (current := at_host i tau own h cmd K) in *.
  assert (Call : calling (snd z) = Some current).
  { rewrite End. change ((if at_table current then Some current else None) = Some current). now rewrite Table. }
  destruct (payment_in_run _ _ _ Ready Ow Fit Earlier Prior pre r returned q post z current ltac:(lia) Run Tail Quiet Call)
    as (gap & t & rho & held & mem & J & k & g & j & value & w & rest &
      Parts & Head & Idle & Step & Rest & Private).
  exists (pre ++ gap),t,returned,rho,held,mem,J,k,g,j,value,w,rest,z,b,site,u,tau,own,h,K,rs.
  split;[rewrite Parts,length_app in Len;rewrite length_app;cbn [List.length] in Len;lia|].
  split;[exact (routed_join _ _ _ _ _ Run Head)|]. split;[exact Step|].
  split;[exact Rest|]. split;[exact Private|]. split;[exact (Clear _ _ _ _ Parts Idle)|].
  exact (conj eq_refl (conj eq_refl (conj End (conj Got Use)))).
Qed.

Theorem first_or_unpaid_induction :
  (forall i init, ready i ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> receivers_before i init n ->
   (at_table p = true -> needs_caller i init es z cmd s) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
     after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply source_table_induction.
  intros i init Ready pi es r b site u tau cmd K own h p d Run Past View Earlier Owned First Request.
  intro Prior.
  pose proof (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Prior) as Left.
  assert (Use : (at_table p = true -> needs_caller i init es (r,(A.Point (b,AtClient site p) p [] u,0)) cmd (src own h)) ->
    row_origin i init (List.length es) (fst r) cmd (src own h) \/ sum_caller i init (List.length es) (fst r) cmd (src own h) \/
    after_payment i init (List.length es) (fst r) cmd (src own h)).
  { intro More. destruct (Left More) as [Known|[Active|[Paid|Due]]].
    - now left.
    - right;now left.
    - right;right;assumption.
    - right;right. exact (from_subscript _ _ _ _ _ _ Ready (proj1 (proj2 View))
        (proj1 (proj2 (proj2 View))) Earlier Prior Due). }
  destruct (at_table p) eqn:Call.
  - destruct (classify_request _ _ _ _ Ready (proj1 (proj2 View)) (proj1 (proj2 (proj2 View))) Earlier
      r b site u tau cmd K own h Run eq_refl Call) as [Read|Remaining].
    + now left.
    + exact (Use (fun _ => Remaining)).
  - apply Use. intro Hit. discriminate Hit.
Qed.

Theorem first_or_unpaid_table :
  (forall i init, ready i ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> (at_table p = true -> needs_caller i init es z cmd s) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/
     after_payment i init n (fst r) cmd s \/ after_subscript i init n (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply first_or_unpaid_induction.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Prior.
  exact (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request).
Qed.

Theorem first_or_changed_table :
  (forall i init, ready i ->
   forall pi es r b site u tau cmd K own h,
   let p := at_host i tau own h cmd K in let s := src own h in
   let d := (tau,Running cmd K s) in let z := (r,(A.Point (b,AtClient site p) p [] u,0)) in
   let n := List.length es in
   runs (initial i init) es z -> past_to i init pi d -> B.observes i p d ->
   earlier i init n -> owned_heap (fst r) ->
   (forall l, observed_receiver s cmd = Some l -> ~ known_read i init n (fst r) s l) ->
   requests_rows i init n (fst r) cmd s -> (at_table p = true -> needs_caller i init es z cmd s) ->
   row_origin i init n (fst r) cmd s \/ sum_caller i init n (fst r) cmd s \/ after_payment i init n (fst r) cmd s) ->
  m7 sorted_table.
Proof.
  intro Other. apply first_or_unpaid_table.
  intros i init Ready pi es r b site u tau cmd K own h p s d z n Run Past View Earlier Owned First Request Remaining.
  destruct (Other i init Ready pi es r b site u tau cmd K own h Run Past View Earlier Owned First Request Remaining)
    as [Known|[Active|Paid]].
  - now left.
  - right;now left.
  - right;right;now left.
Qed.
