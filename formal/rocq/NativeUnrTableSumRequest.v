From Stdlib Require Import List Arith Bool Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxSemantics NativeKernelProgram
  NativeKernelEncoding NativeKernelLinearState NativeKernelObjects NativeKernelOrderedTable
  NativeCxxValue NativeCxxMachine NativeCxxPlatform NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrAnswering NativeUnrBufferJoin NativeUnrBufferMachine
  NativeUnrTableMachine NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableProjection
  NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableChecking NativeUnrTableAllocation
  NativeUnrTableDonors NativeUnrTableReceivers NativeUnrTableInput NativeUnrTableCopyReceipt NativeUnrTableAddressPath.
From CppL Require NativeUnrTableBuilder NativeUnrTableStable NativeUnrBufferSource
  NativeUnrBufferSteps NativeUnrBufferClosed.
From CppL Require Import NativeUnrTableAgreement NativeUnrTableAlive NativeUnrTableOrigin NativeUnrTableBuilderFrame
  NativeUnrTableRevisit NativeUnrTableCopiedRows NativeUnrTableRowAccess.
From CppL Require NativeUnrTableLastCache.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation actual i := (allocator (environment i)).
Local Abbreviation runs := (walk point event stepP).
Local Abbreviation at_host i tau own h cmd K :=
  ((actual i,(tau,H.PRunning cmd K own h)) : B.point).
Local Abbreviation src own h := (NativeUnrBufferMachine.view NativeUnrBufferSource.kernel_anatomy own h).
Local Abbreviation host_walk := (walk B.point event non_table_step).
Local Abbreviation past_to i sigma pi d :=
  (reaches drawing reply event count (stepping i) pi (begun i sigma) d).

(* A private buffer action cannot retire a client's automatic object. *)
Lemma buffer_not_end : forall E text x a y,
  bstep E text x <> Some (EndCell a,y).
Proof.
  intros E text [c K h|e K h|o] a y Step; cbn [bstep] in Step;[| |discriminate].
  - destruct c; cbn [NativeUnrBufferMachine.perform] in Step;
      repeat match type of Step with context [match ?r with _ => _ end] => destruct r end;
      unfold NativeUnrBufferMachine.wrong in Step;try discriminate.
    injection Step as Eq _.
    assert (Apart : forall b l v, NativeUnrBufferMachine.written b l v <> EndCell a).
    { clear -a. intros b l v. induction l;cbn [NativeUnrBufferMachine.written];try discriminate. exact IHl. }
    exact (Apart _ _ _ Eq).
  - unfold NativeUnrBufferMachine.unwind in Step.
    repeat match type of Step with context [match ?r with _ => _ end] => destruct r end;discriminate.
Qed.

Lemma end_outside : forall p a q,
  B.stepP p = Some (EndCell a,q) -> H.outside join (snd (snd p)) = true.
Proof.
  intros [E [tau [c K own h|e K own h|m st|o]]] a q Step;try reflexivity.
  - destruct c;try reflexivity. cbn [snd H.outside].
    unfold B.stepP,B.advance,H.ppace in Step. cbn [fst snd H.pstep H.pperform] in Step.
    destruct (join own i args);try reflexivity;discriminate.
  - unfold B.stepP,B.advance,H.ppace in Step. cbn [fst snd H.pstep] in Step.
    destruct st as [c L u|err L u|[u v|u err| |]];unfold H.pleave in Step;try discriminate.
    all: try solve [match type of Step with context[bstep ?F ?f ?x] =>
      destruct (bstep F f x) as [[j t]|] eqn:One;[|discriminate];
      injection Step as Eq _;subst j;exfalso;exact (buffer_not_end _ _ _ _ _ One) end].
    match type of Step with context[H.j_back ?F ?h ?v] => destruct (H.j_back F h v) as [[[v' own'] h']|];discriminate end.
  - discriminate.
Qed.

(* A move vacates an Expression's terms field. It cannot remove a
   standalone map header. Liveness at the request rules out EndCell. *)
Lemma standalone_frame : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall x es z, runs x es z ->
  forall pre pi d a slot site p last, runs (initial i init) pre x ->
  List.length pre + List.length es <= n ->
  past_to i init pi d -> P.observes i (snd x) d -> a < count d ->
  (forall target, P.observes i (snd z) target -> ~ S.retired a (snd target)) ->
  snd x = (A.outside false site p,0) -> host_walk p es last ->
  passes_table (at_cell a) slot x es.
Proof.
  intros i init n Ready Ow Fit Earlier x es z Path.
  induction Path as [x|[r cur] e [u next] es z One Tail IH];
    intros pre pi d a slot site p last Prefix Len Past View Old Live Here Walk.
  { intros [|] * Eq;discriminate. }
  cbn [snd] in Here. subst cur.
  inversion Walk as [|? j mid fs ? Step More];subst.
  pose proof (unarmed_step _ _ _ _ _ _ _ Step One) as Eq. subst next.
  cbn [List.length] in Len.
  pose proof (Earlier pi pre _ _ _ ltac:(lia) Prefix Past View) as Can.
  destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View One Can) as (events & d' & Way & Next & Quiet).
  destruct (continued _ _ _ _ _ _ _ Ready Past Way) as [Le [theta Moved]].
  pose proof (one_more _ _ _ _ _ Prefix One) as Through.
  assert (Bound : List.length (pre ++ [e]) + List.length es <= n)
    by (rewrite length_app;cbn [List.length];lia).
  pose proof (Nat.lt_le_trans _ _ _ Old Le) as Later.
  intros [|h before] y j w post Cut Front Tick.
  - inversion Front;subst y. injection Cut as <- <-. rewrite One in Tick. injection Tick as <-.
    split;[left|intros s (q & _ & Bad);contradiction].
    unfold leaves_entry. cbn [fst snd A.active A.outside root at_cell].
    destruct e;try exact I.
    + rewrite (B.on_time _ _ _ (proj1 View)) in Old. exact Old.
    + intro Same. subst a.
      destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Tail _ _ _ Through Bound Moved Next)
        as (rho & target & _ & See & Keep).
      apply (proj1 (Keep _ Later (Live _ See))).
      pose proof (proj2 (non_table_step_exact _ _ _ Step)) as End.
      pose proof (end_outside _ _ _ End) as Out.
      eapply (end_event _ _ _ _ _ _ _ _ _ Ready Past (proj1 View) Out End Way).
      intros Nil. destruct (proj2 (Quiet Nil)) as (E & body & after & Inner & _).
      destruct p as [E' [tau q]]. destruct q;try discriminate Inner;discriminate Out.
    + destruct b;[exact I|]. intros _ trail Bad.
      symmetry in Bad. apply app_eq_nil in Bad as [_ Bad]. apply app_eq_nil in Bad as [_ Bad]. discriminate.
  - inversion Front as [|? ev dest rest ? NextStep Follow];subst.
    rewrite One in NextStep. injection NextStep as <- <-. injection Cut as Cut.
    exact (IH _ _ _ _ slot site mid last Through Bound Moved Next Later Live eq_refl More
      before y j w post Cut Follow Tick).
Qed.

Definition before_dispatch x (es : list event) :=
  forall pre y j post, es = pre ++ j :: post -> runs x pre y -> calling (snd y) = None.

Lemma unarmed_prefix : forall x es z, runs x es z ->
  forall s p, snd x = (A.outside false s p,0) -> before_dispatch x es ->
  exists q, host_walk p es q /\ snd z = (A.outside false s q,0).
Proof.
  intros x es z Run. induction Run as [x|[u v] e [r w] tail z Step Run IH];
    intros s p Start Before.
  - exists p. split;[constructor|exact Start].
  - cbn [snd] in Start. subst v.
    pose proof (Before [] _ e tail eq_refl (Stay _ _ _ _)) as No.
    cbn [snd calling A.outside] in No. destruct (at_table p) eqn:Off;[discriminate|].
    destruct (picked _ _ _ _ _ Step) as (v & Chosen & Next).
    unfold select in Chosen. cbn [calling A.outside] in Chosen. rewrite Off in Chosen.
    injection Chosen as <-. unfold P.stepP,A.stepP,loan_step in Next.
    cbn [A.active A.outside] in Next. rewrite Off in Next.
    destruct (B.stepP p) as [[j q]|] eqn:Move;[|discriminate].
    injection Next as <- <-.
    destruct (IH s q eq_refl) as (last & Walk & End).
    { intros pre y ev post Cut Prefix. apply (Before (j::pre) y ev post).
      - now rewrite Cut.
      - econstructor;eassumption. }
    exists last. split;[|exact End]. econstructor;[|exact Walk].
    unfold non_table_step. now rewrite Off.
Qed.

Lemma installed_map : forall i init n,
  ready i -> owed i -> fit (environment i) -> earlier i init n ->
  forall pre r site tau own h val k K e x post z b s u rho cmd J held mem T,
  let a := next (client h) in
  let p := at_host i tau own h (Begin val k) K in
  let y := (r,(A.outside false site p,0)) in
  let dest := at_host i rho held mem cmd J in
  List.length pre + S (List.length post) <= n ->
  runs (initial i init) pre y -> stepP y = Some (e,x) -> runs x post z ->
  before_dispatch x post ->
  z = (fst z,(A.Point (b,AtClient s dest) dest [] u,0)) ->
  installed_count (fst r) a val (at_cell a) 0 ->
  fetch (memory (src held mem)) (at_cell a) = Some (map_value T []) ->
  known_read i init n (fst (fst z)) (src held mem) (at_cell a).
Proof.
  intros * Ready Ow Fit Earlier. intros * Len Prefix Step Tail Quiet Final Count Get.
  pose proof (one_more _ _ _ _ _ Prefix Step) as Run.
  assert (Bound : List.length (pre ++ [e]) + List.length post <= n)
    by (rewrite length_app;cbn [List.length];lia).
  exists (pre ++ [e]),x,post,z. split;[exact Bound|]. split;[exact Run|]. split;[exact Tail|].
  split;[reflexivity|]. split.
  2: { right. exists pre,r,false,site,(actual i),tau,val,k,K,own,h,p,[],(turn (actual i)),0,e,
       (i_order T),(i_key T),(i_value T),[].
       split;[lia|]. exact (conj Prefix (conj Step (conj Get Count))). }
  right. intros q _.
  assert (Live : forall d, P.observes i (snd z) d -> ~ S.retired a (snd d)).
  { intros d Seen. rewrite Final in Seen.
    rewrite (running_source i rho held mem cmd J d (proj1 Seen)).
    intros [_ Gone]. apply Gone. unfold fetch in Get. cbn [root at_cell] in Get.
    destruct (lookup a (memory (src held mem))) as [c|] eqn:Here;[|discriminate].
    exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)). }
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  destruct x as [t w].
  assert (Old : a < count d).
  { rewrite (P.on_time _ _ _ View). destruct r as [R old].
    exact (declaration_time R old false site p [] (turn (actual i)) 0 (actual i)
      tau val k K own h e t w Step). }
  assert (Begun : exists p', snd (t,w) = (A.outside false site p',0)).
  { unfold y,p in Step. destruct (picked _ _ _ _ _ Step) as (v & Chosen & Next).
    change (Some (A.outside false site p,0) = Some v) in Chosen. injection Chosen as <-.
    unfold p,P.stepP,A.stepP,loan_step in Next.
    cbn [A.active A.outside at_table calls_table snd] in Next.
    injection Next as <- <-. eexists. reflexivity. }
  destruct Begun as (p' & Start).
  destruct (unarmed_prefix _ _ _ Tail _ _ Start Quiet) as (last & Walk & _).
  exact (standalone_frame _ _ _ Ready Ow Fit Earlier _ _ _ Tail _ _ _ _ q site _ last Run
    Bound Past View Old Live Start Walk).
Qed.

From CppL Require Import NativeUnrTableBufferFrame NativeUnrTableLogic NativeUnrTableStored NativeUnrTablePathStep NativeUnrTableSumLoop.

Lemma client_gap : forall p es q, host_walk p es q ->
  forall x b s z, snd x = (A.outside b s p,0) -> runs x es z ->
  before_dispatch x es /\ exists flag site, snd z = (A.outside flag site q,0).
Proof.
  intros * Walk. induction Walk as [p|p e y fs q One More IH];intros x b s z At Path.
  - inversion Path;subst. split;[intros [|] * Eq;discriminate|now exists b,s].
  - destruct x as [r v]. cbn [snd] in At. subst v.
    inversion Path as [|? j [t w] ? ? Step Rest];subst.
    destruct (non_table_step_exact _ _ _ One) as [Off Move].
    assert (No : calling (A.outside b s p,0) = None).
    { cbn [calling A.outside]. now rewrite Off. }
    assert (Mid : exists flag site, w = (A.outside flag site y,0)).
    { destruct (picked _ _ _ _ _ Step) as (a & Selected & Next).
      unfold select in Selected. rewrite No in Selected. injection Selected as <-.
      unfold P.stepP,A.stepP,loan_step in Next. cbn [A.active A.outside] in Next.
      rewrite Off,Move in Next. destruct b.
      - destruct e;try (injection Next as <-; do 2 eexists;reflexivity).
        destruct b;[injection Next as <-;do 2 eexists;reflexivity|].
        destruct (write_through _ _ _);[|discriminate]. injection Next as <-. do 2 eexists;reflexivity.
      - injection Next as <-. do 2 eexists;reflexivity. }
    destruct Mid as (flag & site & ->).
    destruct (IH (t,(A.outside flag site y,0)) flag site z eq_refl Rest) as [Quiet End]. split;[|exact End].
    intros [|j pre] m ev post Cut Prefix.
    + inversion Prefix;subst. exact No.
    + inversion Prefix as [|? h a ? ? Tick Lead];subst.
      rewrite Step in Tick. injection Tick as <- <-. injection Cut as Cut.
      exact (Quiet pre m ev post Cut Lead).
Qed.

Lemma client_prefix : forall first events prior, host_walk first events prior ->
  forall r site post z dest,
  let x := (r,(A.outside false site first,0)) in
  runs x post z -> calling (snd z) = Some dest ->
  exists data rest,
    let y := (data,(A.outside false site prior,0)) in
    post = events ++ rest /\ runs x events y /\ runs y rest z.
Proof.
  intros * Walk r site post z dest x Tail Call.
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail (ex_intro _ site eq_refl) Call)
    as (y & rest & Parts & Head & Rest & entry & AtY).
  destruct (unarmed_prefix _ _ _ Head site first eq_refl (proj1 (client_gap _ _ _ Walk x false site y eq_refl Head)))
    as (p & _ & Y).
  rewrite Y in AtY. injection AtY as _ Same. subst p.
  destruct y as [data active]. cbn [snd] in Y. subst active.
  exists data,rest. exact (conj Parts (conj Head Rest)).
Qed.

Lemma before_invocation : forall first events prior, host_walk first events prior ->
  forall r site post z dest,
  let x := (r,(A.outside false site first,0)) in
  runs x post z -> calling (snd z) = Some dest -> before_dispatch x post ->
  exists nextPoint rest,
    let y := (nextPoint,(A.outside false site prior,0)) in
    post = events ++ rest /\ runs x events y /\ runs y rest z /\ before_dispatch y rest.
Proof.
  intros * Walk r site post z dest x Tail Call First.
  destruct (client_prefix _ _ _ Walk _ _ _ _ _ Tail Call)
    as (data & rest & Parts & Head & Rest).
  exists data,rest. split;[exact Parts|]. split;[exact Head|]. split;[exact Rest|].
  intros prefix w j suffix Cut Run. apply (First (events ++ prefix) w j suffix).
  - now rewrite Parts,Cut,app_assoc.
  - exact (routed_join _ _ _ _ _ Head Run).
Qed.

Lemma coefficient_origin : forall i init n R cmd s p rs,
  indexed_history i init n R s p T_terms rs ->
  (observed_receiver s cmd = Some p \/ adjusting s cmd p T_terms rs) ->
  row_origin i init n R cmd s.
Proof.
  intros * Rows [Read|Add].
  - right;right;right;right;right;right. exists p. split;[exact Read|].
    right. exists p,T_terms,rs. split;[|now left].
    exact (NativeCxxFrames.same_place_paths _ _ eq_refl eq_refl).
  - right;left. exists p,T_terms,rs. split;[exact Rows|now right].
Qed.

(* Locate the actual declaration in #317, even if the remaining
   prefix contains arbitrary client allocations or writes. *)
Theorem first_sum_table : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall pre post r site tau own h pc q k K m ms r' b s u rho cmd J held mem,
  let c := check_call pc q k in
  let first := at_host i tau own h c K in
  let x := (r,(A.outside false site first,0)) in
  let a := next (src own h) in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  fetch (memory (src own h)) q = Some (sum_input (m::ms)) ->
  before_dispatch x post ->
  fetch (memory (src held mem)) (at_cell a) = Some (map_value T_terms []) ->
  (observed_receiver (src held mem) cmd = Some (at_cell a) \/
   adjusting (src held mem) cmd (at_cell a) T_terms []) ->
  row_origin i init (List.length es) (fst r') cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start Tail End Table Sum First Empty Use.
  enough (Known : known_read i init (List.length es) (fst r') (src held mem) (at_cell a)).
  { refine (coefficient_origin _ _ _ _ _ _ _ _ _ Use).
    split;[exact Empty|]. apply IndexedHere. left. split;[reflexivity|now left]. }
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Split,length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  assert (See : B.observes i first d) by exact (proj1 View).
  pose proof (running_source i tau own h c K d See) as Same. subst d.
  set (M := memory (src own h)) in *.
  set (origin := (tau,Running c K (State M a))).
  assert (Here : B.client_at i first origin).
  { destruct See as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  assert (Nil : through_call i origin (table_reply i (turn (actual i))) [] origin)
    by (apply keep_course;[constructor|intros [Bad|Bad];discriminate]).
  destruct (start_sum_split (actual i) M a K pc q m ms k Sum) as (live & F & Before & _).
  set (v := map_value T_terms []).
  destruct (client_progress i origin [] (turn (actual i)) tau own h c K M a
    (fun _ => Begin v live) F (State M a) (Normal (RVal VUnit)) [] Nil Here Before)
    as (fs & events & saved & _ & _ & Walk & _ & At).
  set (prior := at_host i tau own saved (Begin v live) F).
  change (host_walk first events prior) in Walk.
  assert (Addr : a = next (client saved)).
  { destruct At as ([_ Base] & _). cbn [snd response_point] in Base.
    inversion Base. reflexivity. }
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  destruct (before_invocation _ _ _ Walk _ _ _ _ _ Tail Call First)
    as (store & rest & Parts & Head & Rest & Quiet).
  destruct (client_match _ _ _ Rest prior (ex_intro _ site eq_refl) eq_refl _ Call)
    as (e & nextPoint & back & after & More & Move & Suffix & _).
  pose proof (routed_join _ _ _ _ _ Start Head) as Prefix.
  rewrite Addr. rewrite Addr in Empty.
  replace r' with (fst z) by now rewrite End.
  refine (installed_map _ _ _ Ready Ow Fit Earlier _ store site tau own saved v live F e nextPoint
    after z b s u rho cmd J held mem T_terms _ Prefix Move Suffix _ _ _ Empty).
  - rewrite Split,Parts,More,!length_app. cbn [List.length]. lia.
  - intros prefix w j suffix Cut Run. apply (Quiet (e::prefix) w j suffix).
    + now rewrite More,Cut.
    + econstructor;eassumption.
  - now rewrite End.
  - split; reflexivity.
Qed.

From Stdlib Require Import String.
Local Open Scope string_scope.
Local Open Scope list_scope.
From CppL Require Import NativeKernelInterface NativeUnrTableIndexGuard NativeUnrTableIteration
  NativeUnrTableCombination NativeUnrTableContradiction NativeUnrTableSumExit
  NativeUnrTableCoefficients NativeKernelCertificate NativeArithmeticCertificate Certificate.
From CppL Require NativeUnrTableRegistrationRange NativeUnrTableSearch.
Local Abbreviation F_active_ := ltac:(kernel_symbol "active_") (only parsing).

Lemma first_call_unique : forall x es y, host_walk x es y -> at_table y = true ->
  forall fs z, host_walk x fs z -> at_table z = true -> y = z.
Proof.
  intros x es y Run. induction Run as [x|x e y es t Step _ IH];intros Stop fs z Rest End.
  - inversion Rest as [|p j q tail u One More];subst;[reflexivity|].
    destruct (non_table_step_exact _ _ _ One). congruence.
  - inversion Rest as [|p j q tail u One More];subst.
    + destruct (non_table_step_exact _ _ _ Step). congruence.
    + rewrite Step in One. injection One as <- <-. exact (IH Stop _ _ More End).
Qed.

Lemma coefficient_call : forall a p,
  coefficient_access a p -> at_table p = true.
Proof.
  intros a [E [sigma [cmd K own h| | |]]] Read;try contradiction.
  destruct Read as [_ [(k & ->)|(env & q & scale & kind & cur & ret & v & y & -> & _)]]; reflexivity.
Qed.

(* Follow the actual first table request from #317. If no coefficient
   access is reached, the entire invocation returns or unwinds before
   the request. The source walk selects the branch, key and continuation. *)
Theorem contradiction_at_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall pre post r site tau own h pc q k K act ms r' b s u rho cmd J held mem,
  let c := check_call pc q k in
  let first := at_host i tau own h c K in
  let x := (r,(A.outside false site first,0)) in
  let a := next (src own h) in let M := memory (src own h) in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  fetch M (NativeCxxValue.member pc F_active_) = Some (act_vector act) ->
  fetch M q = Some (sum_input ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  fits_size (List.length ms) -> fitting_positions ms ->
  before_dispatch x post ->
  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M f) answer) /\
     contradiction_answer act ms answer) \/
  row_origin i init (List.length es) (fst r') cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier.
  intros pre post r site tau own h pc q k K act ms r' b s u rho cmd J held mem
    c first x a M dest Split Start Tail End Table Act Sum Valid Size Len Positions First.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Split,length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & d & Past & View & _).
  assert (See : B.observes i first d) by exact (proj1 View).
  pose proof (running_source i tau own h c K d See) as Same. subst d.
  set (origin := (tau,Running c K (State M a))).
  assert (Here : B.client_at i first origin).
  { destruct See as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }
  lazymatch goal with |- ?answer \/ _ =>
    assert (Finish : forall fs out f result,
      let final := response_point (actual i) tau own out k K result 0 in
      host_walk first fs final ->
      B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M f) result) ->
      contradiction_answer act ms result -> answer)
  end.
  { intros fs out f result final Trace Done Good.
    destruct (to_next_call _ _ _ Trace _ _ _ _ Tail (ex_intro _ site eq_refl) Call)
      as (mid & suffix & Cut & Prefix & Rest & Last).
    exists fs,mid,suffix,out,f,result. exact (conj Cut (conj Prefix (conj Rest
      (conj Last (conj Done Good))))). }
  destruct ms as [|m ms].
  { left. assert (Nil : through_call i origin (table_reply i (turn (actual i))) [] origin)
      by (apply keep_course;[constructor|intros [Bad|Bad];discriminate]).
    destruct (client_progress i origin [] (turn (actual i)) tau own h c K M a k K
      (State M (S a)) (empty_outcome (actual i) a) _ Nil Here
      (reject_empty (actual i) M a pc q k K Sum)) as (fs & events & last & _ & _ & Walk & _ & Done).
    refine (Finish events last (S a) (empty_outcome (actual i) a) Walk Done _).
    unfold empty_outcome. destruct (serve _ _ _ _);[exact I|right;exists empty_diagnostic;reflexivity]. }
  set (R := fst r).
  set (D := HStore (client h) (autos h) (space R) (calls R) (claims R)).
  pose proof (proj2 (numbered_run _ _ _ _ _ Start)) as Low.
  destruct (coefficient_run i tau own h M a pc q act (m::ms) k K D Act Sum Valid Size Len
    Positions Here Low) as (fs & events & out & f & result & full & Good & _ & [[_ Access] _] &
    _ & _ & _ & _ & Done).
  pose proof (NativeUnrTableRegistrationRange.empty_terms D Low) as LeafAt.
  destruct (Access (read_table_exact _ _ _ _ (proj1 (proj2 (proj2 LeafAt)))))
    as [[Trace _]|(steps & atCall & Trace & Use)].
  - left. exact (Finish events out f result Trace Done Good).
  - destruct (unarmed_prefix _ _ _ Tail site first eq_refl First) as (p & Walk & Seen).
    rewrite End in Seen. injection Seen as _ _ Eq _ _. subst p.
    pose proof (first_call_unique _ _ _ Trace (coefficient_call _ _ Use) _ _ Walk Table) as Eq.
    subst atCall. right.
    destruct Use as [Empty [(key & Eq)|Add]].
    + refine (first_sum_table _ _ _ _ Ready Ow Fit Earlier pre post r site tau own h pc q k K
        m ms r' b s u rho cmd J held mem Split Start Tail End Table Sum First Empty _).
      left. rewrite Eq. reflexivity.
    + refine (first_sum_table _ _ _ _ Ready Ow Fit Earlier pre post r site tau own h pc q k K
        m ms r' b s u rho cmd J held mem Split Start Tail End Table Sum First Empty _).
      right. split;[reflexivity|]. exists []. split;[reflexivity|]. left.
      destruct Add as (env & key & scale & kind & cur & ret & v & y & Facts).
      exists a,env,key,scale,kind,cur,ret,v,y. exact (conj eq_refl Facts).
Qed.

From Stdlib Require Import ZArith.
From CppL Require Import NativeKernelContradiction NativeUnrTableCheckSum.
From CppL Require NativeKernelRefutes.
Local Open Scope nat_scope.

(* The caller observes a concrete returned value. Carry its successful
   payload through the same certificate induction. At the semantic
   interface only the refutation is observed. *)
Definition accepted_result (concrete : bool) (w : NativeCxxValue.value) (proven : Prop) :=
  if concrete then proven /\ w = VUnit else proven.

Definition checker_response concrete s act proof v :=
  (exists w, v = RVal (VExp RUnit RStr true w) /\
     accepted_result concrete w (Certificate.refutes s act proof = true)) \/
  (exists text, v = RVal (VExp RUnit RStr false (VStr text))).

Lemma returned_by_right : forall concrete w x (P Q R : Prop),
  (P -> Q -> R) -> accepted_result concrete w P -> accepted_result concrete x Q ->
  accepted_result concrete x R.
Proof.
  intros [] w x P Q R Join A B; [exact (conj (Join (proj1 A) (proj1 B)) (proj2 B)) | exact (Join A B)].
Qed.

(* At a #315 Farkas branch obtain the receiver from the routed call, or
   return to the parent after rejection, completion or unwinding. *)
Theorem farkas_from_sum_with_result (concrete : bool) : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall pre post r site tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem,
  let c := depth_call a q kind d k in
  let first := at_host i tau own h c K in
  let x := (r,(A.outside false site first,0)) in
  let n := next (src own h) in let M := memory (src own h) in
  let N := counted_store M a g ps pl act nodes in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  let memory_after := if nodes <? max_certificate_nodes L then N else M in
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate (FarkasSum ms)) -> fits_certificate (FarkasSum ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  forall result : Prop,
  (forall events data rest p ret live,
    let F := checker_frame n k K in
    let prior := at_host i tau own live (check_call (at_cell a) p ret) F in
    let y := (data,(A.outside false site prior,0)) in
    let A := memory (src own live) in
    post = events ++ rest -> runs x events y ->
    es = (pre ++ events) ++ rest -> runs (initial i init) (pre ++ events) y -> runs y rest z ->
    next (src own live) = S (S n) ->
    fetch A (NativeCxxValue.member (at_cell a) F_active_) = Some (act_vector act) ->
    fetch A p = Some (sum_input ms) ->
    (exists fs mid suffix out f answer,
      let final := response_point (actual i) tau own out ret F answer 0 in
      rest = fs ++ suffix /\ runs y fs mid /\ runs mid suffix z /\
      (exists flag st, snd mid = (A.outside flag st final,0)) /\
      B.client_at i final (tau,NativeUnrTableSearch.ends ret F (State A f) answer) /\
      contradiction_answer act ms answer) \/ result) ->
  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists flag st, snd mid = (A.outside flag st final,0)) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State memory_after f) answer) /\
     n < f /\ (forall s v, answer = Normal v -> checker_response concrete s act (FarkasSum ms) v)) \/
  result.
Proof.
  intros * Ready Ow Fit Earlier.
  intros pre post r site tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem
    c first x n M N dest Split Start Tail End Table memory_after Ext Below Obj Limits Fits Cert
    [Size All] Valid Len Count Safe outcome Continue.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) ltac:(rewrite Split,length_app;cbn [List.length];lia)
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit)) as (pi & source & Past & View & _).
  assert (See : B.observes i first source) by exact (proj1 View).
  pose proof (running_source i tau own h c K source See) as Same. subst source.
  set (origin := (tau,Running c K (State M n))).
  assert (Here : B.client_at i first origin).
  { destruct See as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  assert (Call : calling (snd z) = Some dest).
  { rewrite End. change ((if at_table dest then Some dest else None) = Some dest). now rewrite Table. }

  destruct (enter_farkas i tau own h k K M0 M n a q g ps pl act nodes L kind d ms
    Here Ext Below Obj Limits Fits Cert Count Safe)
    as [[Blocked Fail]|[Stored (p & ret & events & live & Reply & Pc & Sum & _ & Move & _ & Seen)]].
  { left. destruct (rejected_walk _ _ _ _ _ _ _ _ _ _ _ Here Fail)
      as (full & out & f & result & fs & Bad & _ & _ & _ & _ & At & Walk & Grew).
    destruct (to_next_call _ _ _ Walk _ _ _ _ Tail (ex_intro _ site eq_refl) Call)
      as (mid & suffix & Cut & Prefix & Rest & Last).
    exists fs,mid,suffix,out,f,result. refine (conj Cut (conj Prefix (conj Rest
      (conj (proj2 (client_gap _ _ _ Walk x false site mid eq_refl Prefix)) (conj At (conj Grew _)))))). intros st v Eq. right. exact (Bad v Eq). }
  set (F := checker_frame n k K).
  set (store := sum_store N n d p).
  set (op := check_call (at_cell a) p ret).
  set (prior := at_host i tau own live op F).
  change (host_walk first events prior) in Move.
  destruct (client_prefix _ _ _ Move _ _ _ _ _ Tail Call)
    as (data & rest & Parts & Head & Rest).
  pose proof (routed_join _ _ _ _ _ Start Head) as Prefix.
  assert (ViewAt : src own live = State store (S (S n))).
  { assert (Recover : forall operator, B.client_at i (at_host i tau own live operator F)
        (tau,Running operator F (State store (S (S n)))) -> src own live = State store (S (S n))).
    { intros operator ([_ Base] & _). cbn [snd] in Base. inversion Base. reflexivity. }
    exact (Recover op Seen). }
  assert (Total : es = (pre ++ events) ++ rest) by now rewrite Split,Parts,app_assoc.
  pose proof (Continue events data rest p ret live Parts Head Total Prefix Rest) as Route.
  rewrite ViewAt in Route. cbn [memory next] in Route.
  specialize (Route eq_refl (NativeCxxLogic.fetch_member _ _ F_active_ _ (act_vector act) Pc eq_refl) Sum).
  destruct Route as [(fs & mid & suffix & out & f & answer & Cut & Body & Later & (flag & st & Last) & At & Good)|Done].
  2: { right. exact Done. }
  left.
  set (endSum := (tau,NativeUnrTableSearch.ends ret F (State store f) answer)).
  assert (Nil : through_call i endSum (table_reply i (turn (actual i))) [] endSum).
  { apply keep_course;[constructor|]. unfold endSum. destruct answer;intros [Lost|Lost];discriminate. }
  destruct (response_progress i endSum [] (turn (actual i)) tau own out ret F store f answer
    k K (State N f) answer [] Nil At (leave_branch _ _ _ _ _ _ _ _ _ _ _ _ Reply Good))
    as (post0 & finish & last & _ & _ & Walk & _ & AtEnd).
  assert (There : exists t, snd (A.active (fst (snd mid))) =
      AtClient t (response_point (actual i) tau own out ret F answer 0))
    by (rewrite Last;exists st;reflexivity).
  destruct (to_next_call _ _ _ Walk _ _ _ _ Later There Call)
    as (final & more & Back & Frame & Suffix & Arrived).
  exists ((events ++ fs) ++ finish),final,more,last,f,answer.
  split;[now rewrite Parts,Cut,Back,!app_assoc|].
  split;[exact (routed_join _ _ _ _ _ (routed_join _ _ _ _ _ Head Body) Frame)|].
  split;[exact Suffix|]. split;[exact (proj2 (client_gap _ _ _ Walk _ _ _ _ Last Frame))|].
  change (memory_after = N) in Stored. rewrite Stored. split;[exact AtEnd|].
  split.
  { pose proof (response_below i tau own out ret F store f answer At) as Low.
    exact (Low n (Cell 0 (V_index d))
      ltac:(unfold store,sum_store,depth_store;cbn [lookup];rewrite (proj2 (Nat.eqb_neq _ _) (Nat.neq_succ_diag_r n));now rewrite Nat.eqb_refl)). }
  intros world v Eq. subst answer. destruct Good as [[Ok ->]|[text ->]].
  - left. exists VUnit. split;[reflexivity|destruct concrete; [exact (conj (native_farkas_refines _ _ Ok) eq_refl) | exact (native_farkas_refines _ _ Ok)]].
  - right. now exists text.
Qed.

Theorem farkas_from_sum : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall pre post r site tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem,
  let c := depth_call a q kind d k in
  let first := at_host i tau own h c K in
  let x := (r,(A.outside false site first,0)) in
  let n := next (src own h) in let M := memory (src own h) in
  let N := counted_store M a g ps pl act nodes in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  let memory_after := if nodes <? max_certificate_nodes L then N else M in
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate (FarkasSum ms)) -> fits_certificate (FarkasSum ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  forall result : Prop,
  (forall events data rest p ret live,
    let F := checker_frame n k K in
    let prior := at_host i tau own live (check_call (at_cell a) p ret) F in
    let y := (data,(A.outside false site prior,0)) in
    let A := memory (src own live) in
    post = events ++ rest -> runs x events y ->
    es = (pre ++ events) ++ rest -> runs (initial i init) (pre ++ events) y -> runs y rest z ->
    next (src own live) = S (S n) ->
    fetch A (NativeCxxValue.member (at_cell a) F_active_) = Some (act_vector act) ->
    fetch A p = Some (sum_input ms) ->
    (exists fs mid suffix out f answer,
      let final := response_point (actual i) tau own out ret F answer 0 in
      rest = fs ++ suffix /\ runs y fs mid /\ runs mid suffix z /\
      (exists flag st, snd mid = (A.outside flag st final,0)) /\
      B.client_at i final (tau,NativeUnrTableSearch.ends ret F (State A f) answer) /\
      contradiction_answer act ms answer) \/ result) ->
  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists flag st, snd mid = (A.outside flag st final,0)) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State memory_after f) answer) /\
     n < f /\ (forall s v, answer = Normal v -> NativeKernelRefutes.answers s act (FarkasSum ms) v)) \/
  result.
Proof. exact (farkas_from_sum_with_result false). Qed.

Theorem farkas_at_request : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall pre post r site tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem,
  let c := depth_call a q kind d k in
  let first := at_host i tau own h c K in
  let x := (r,(A.outside false site first,0)) in
  let n := next (src own h) in let M := memory (src own h) in
  let N := counted_store M a g ps pl act nodes in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  let memory_after := if nodes <? max_certificate_nodes L then N else M in
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate (FarkasSum ms)) -> fits_certificate (FarkasSum ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  before_dispatch x post ->
  (exists fs mid suffix out f answer,
     let final := response_point (actual i) tau own out k K answer 0 in
     post = fs ++ suffix /\ runs x fs mid /\ runs mid suffix z /\
     (exists st, snd (A.active (fst (snd mid))) = AtClient st final) /\
     B.client_at i final (tau,NativeUnrTableSearch.ends k K (State memory_after f) answer) /\
     n < f /\ (forall s v, answer = Normal v -> NativeKernelRefutes.answers s act (FarkasSum ms) v)) \/
  row_origin i init (List.length es) (fst r') cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier.
  intros pre post r site tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem
    c first x n M N dest Split Start Tail End Table memory_after Ext Below Obj Limits Fits Cert
    Size Valid Len Count Safe First.
  pose proof (farkas_from_sum _ _ _ _ Ready Ow Fit Earlier pre post r site tau own h k K M0
    a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem Split Start Tail End Table
    Ext Below Obj Limits Fits Cert Size Valid Len Count Safe
    (row_origin i init (List.length es) (fst r') cmd (src held mem))) as Branch.
  lazymatch type of Branch with ?P -> _ => assert (Go : P) end.
  { intros events data rest p ret live F prior y A Parts Head Total Prefix Rest _ Pc Sum.
    assert (NoCall : before_dispatch y rest).
    { intros fs w e suffix Cut Run. apply (First (events ++ fs) w e suffix).
      - now rewrite Parts,Cut,app_assoc.
      - exact (routed_join _ _ _ _ _ Head Run). }
    destruct Size as [Extent All].
    destruct (contradiction_at_request _ _ _ _ Ready Ow Fit Earlier _ _ data site tau own live
      (at_cell a) p ret F act ms r' b s u rho cmd J held mem Total Prefix Rest End Table
      Pc Sum Valid Len Extent All NoCall)
      as [(fs & mid & suffix & out & f & answer & Cut & Body & Later & [st Last] & At & Good)|Done].
    2: { now right. }
    destruct (unarmed_prefix _ _ _ Body site prior eq_refl) as (p0 & _ & Actual).
    { intros before w j after Split' Run. apply (NoCall before w j (after ++ suffix)).
      - rewrite Cut,Split',<-app_assoc. reflexivity.
      - exact Run. }
    rewrite Actual in Last. injection Last as _ Eq. subst p0.
    left. exists fs,mid,suffix,out,f,answer.
    split;[exact Cut|]. split;[exact Body|]. split;[exact Later|]. split;[now exists false,site|now split]. }
  destruct (Branch Go)
    as [(fs & mid & suffix & out & f & answer & Cut & Head & Rest & (flag & st & At) & Done)|Done].
  - left. exists fs,mid,suffix,out,f,answer.
    split;[exact Cut|]. split;[exact Head|]. split;[exact Rest|].
    split;[exists st; now rewrite At|exact Done].
  - now right.
Qed.

From CppL Require Import NativeUnrTableClientPath NativeUnrTableRegistrationConstrain
  NativeUnrTableLoanGuard NativeUnrTableSecured NativeUnrTableCacheTag NativeUnrTableSource.
From CppL Require NativeUnrTablePathSingleton NativeUnrTableCopyRun NativeUnrTableBirth.
Import BodySteps.

(* The depth parameter is initialized before any possible loan repayment. *)
Lemma depth_parameter : forall E M n a q k K kind d ms,
  fetch M q = Some (enc_certificate (FarkasSum ms)) ->
  (Z.of_nat d < 4294967296)%Z ->
  before_store E (Running (depth_call a q kind d k) K (State M n)) (BeginCell (V_index d)).
Proof.
  intros * Cert Safe. unfold depth_call.
  apply call_step;[vm_compute;reflexivity|source_body]. expose_source.
  eapply (passive_step _ _ (Action Access));[exact I| | |].
  - split;[reflexivity|]. intros own Mark. split;[exact I|].
    eapply NativeUnrTableBirth.reads_value;[exact Mark|exact Cert|intros c xs Bad;discriminate].
  - intros. cbn [step NativeUnrMachine.perform memory]. now rewrite Cert.
  - expose_source.
    rewrite NativeCxxInteger.convert_in_kind by
      (change ((0 <=? Z.of_nat d) && (Z.of_nat d <? 4294967296) = true)%Z;
       apply Bool.andb_true_iff;split;[apply Z.leb_le;lia|exact (proj2 (Z.ltb_lt _ _) Safe)]).
    eexists [],_. split.
    + refine (More _ _ _ _ _ _ _ _ (Hold _ _)).
      * split;[reflexivity|intros;exact (conj I eq_refl)].
      * intros. reflexivity.
    + split;[constructor|exact I].
Qed.

Lemma loan_before_object : forall i tau own h cmd K M n v,
  B.client_at i (at_host i tau own h cmd K) (tau,Running cmd K (State M n)) ->
  before_store (actual i) (Running cmd K (State M n)) (BeginCell v) ->
  (forall z, v <> V_wide z) -> ~ guarded (at_host i tau own h cmd K).
Proof.
  intros * Here (events & last & Steps & Quiet & Live) NotWide Armed.
  destruct (NativeUnrTablePathSingleton.trace_client i tau own h _ _ _ Steps Live Here)
    as (after & Run & _).
  enough (Block : forall p q, guarded p -> host_walk p (events ++ [BeginCell v]) q -> False)
    by exact (Block _ _ Armed Run).
  clear Run Armed Steps.
  induction Quiet as [|e es Idle Rest IH];intros p final Active Run;
    inversion Run as [|? j q tail ? One More];subst.
  - destruct (guard_move _ _ _ Active (proj2 (non_table_step_exact _ _ _ One)))
      as [(l & x & Bad)|[(z & Bad) _]];[discriminate|exact (NotWide z Bad)].
  - destruct (guard_move _ _ _ Active (proj2 (non_table_step_exact _ _ _ One)))
      as [(l & x & Eq)|[_ Next]].
    + subst e. exact Idle.
    + exact (IH q _ Next More).
Qed.

Local Abbreviation on_client y p :=
  (exists site, snd (A.active (fst (snd y))) = AtClient site p).

Lemma client_state : forall i init pre x, runs (initial i init) pre x ->
  forall p, on_client x p ->
  exists b site n, snd x = (A.outside b site p,n).
Proof.
  intros * Run.
  assert (Preserve : forall y es z, runs y es z ->
      (forall p, on_client y p -> exists b site n, snd y = (A.outside b site p,n)) ->
      forall p, on_client z p -> exists b site n, snd z = (A.outside b site p,n)).
  { intros * Path. induction Path as [y|[r v] e [t w] fs z Step Tail IH];intro Start.
    - exact Start.
    - apply IH. clear Start Tail IH. intros p (site & At).
      destruct (picked _ _ _ _ _ Step) as ([a m] & _ & Next).
      unfold P.stepP,A.stepP in Next.
      destruct (loan_step (A.active a)) as [[j [b seg]]|];[|discriminate].
      injection Next as <- <-. destruct seg;cbn [A.advance A.active A.outside fst snd] in At;
        try discriminate. injection At as -> ->. do 3 eexists. reflexivity. }
  refine (Preserve _ _ _ Run _). intros p (s & Eq).
  cbn [initial launch A.outside A.active fst snd] in Eq.
  injection Eq as <- <-. do 3 eexists. reflexivity.
Qed.

Lemma depth_entry : forall i init pre x,
  ready i -> owed i -> fit (NativeUnrTarget.environment i) ->
  earlier i init (List.length pre) -> receivers_before i init (List.length pre) ->
  forall tau own h K a q kind d k ms,
  let c := depth_call a q kind d k in let first := at_host i tau own h c K in
  runs (initial i init) pre x -> on_client x first ->
  fetch (memory (src own h)) q = Some (enc_certificate (FarkasSum ms)) ->
  (Z.of_nat d < 4294967296)%Z ->
  exists site, snd x = (A.outside false site first,0).
Proof.
  intros * Ready Ow Fit Earlier Prior. intros * Run Here Cert Safe.
  destruct (client_state _ _ _ _ Run _ Here) as (arm & site & count' & Shape).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) (le_n _) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & source & Past & View & _).
  rewrite Shape in View. destruct count' as [|m].
  2: { destruct View as [_ (E & z & held & mem & op & frames & bits & Eq & _)]. discriminate. }
  exists site. rewrite Shape. destruct arm;[|reflexivity].
  assert (See : B.observes i first source) by exact (proj1 View).
  pose proof (running_source i tau own h c K source See) as Same. subst source.
  assert (Client : B.client_at i first (tau,Running c K (src own h))).
  { destruct See as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  destruct x as [r v]. cbn [snd] in Shape. subst v.
  pose proof (proj2 (secured_before (storage_at_launch launched_cache) _ _ Ready Ow Fit _ _ _ Prior Earlier Run))
    as Secured.
  destruct (Secured eq_refl) as [[_ [_ [Guard _]]] _].
  exfalso. refine (loan_before_object i tau own h c K (memory (src own h)) (next (src own h))
    (V_index d) Client (depth_parameter _ _ _ _ _ _ _ _ _ _ Cert Safe) _ Guard).
  intros z Eq. discriminate.
Qed.

Lemma retired_response : forall i tau own h k K M f answer d a,
  let final := response_point (actual i) tau own h k K answer 0 in
  B.client_at i final (tau,NativeUnrTableSearch.ends k K (State M f) answer) ->
  B.observes i final d -> NativeCxxLogic.below a M -> a < f ->
  a < count d /\ NativeUnrTableStable.retired a (snd d).
Proof.
  intros * ([_ At] & _) (_ & _ & _ & [_ Seen] & _) Low Later.
  assert (Gone : ~ In a (map fst M)).
  { intros InA. apply in_map_iff in InA. destruct InA as (pair & Same & InA).
    pose proof (proj1 (NativeUnrTableCopyRun.names_below M a) Low) as All.
    pose proof (proj1 (Forall_forall _ _) All pair InA) as Lt. change (fst pair < a) in Lt. rewrite Same in Lt. now apply (Nat.lt_irrefl a). }
  destruct answer;cbn [response_point NativeUnrTableSearch.ends snd] in At,Seen;
    destruct d;cbn [snd] in Seen;inversion At;inversion Seen;subst;repeat split;assumption.
Qed.

(* A live depth cell excludes a request made later by the parent.
   The directory and operand order at entry come from this same run. *)
Lemma live_depth : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  forall pre post r site tau own h c K a g ps pl act nodes L k r' b s u rho cmd J held mem
    fs mid suffix out f answer flag st,
  let first := at_host i tau own h c K in
  let x := (r,(A.outside false site first,0)) in
  let n := next (src own h) in let M := memory (src own h) in
  let memory_after := if nodes <? max_certificate_nodes L then counted_store M a g ps pl act nodes else M in
  let final := response_point (actual i) tau own out k K answer 0 in
  es = pre ++ post -> runs (initial i init) pre x ->
  z = (r',(A.Point (b,AtClient s (at_host i rho held mem cmd J)) (at_host i rho held mem cmd J) [] u,0)) ->
  In n (map fst (memory (src held mem))) ->
  post = fs ++ suffix -> runs x fs mid -> runs mid suffix z ->
  snd mid = (A.outside flag st final,0) ->
  B.client_at i final (tau,NativeUnrTableSearch.ends k K (State memory_after f) answer) ->
  n < f -> False.
Proof.
  intros * Ready Ow Fit Earlier. intros * Split Start End Live Cut Head Rest Final Done Grew.
  assert (Bound : List.length pre <= List.length es) by (rewrite Split,length_app;lia).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Start [] (reply_at (actual i))
    (begun i init) (Stay _ _ _ _) Bound (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & source & Past & View & _).
  assert (See : B.observes i first source) by exact (proj1 View).
  pose proof (running_source i tau own h c K source See) as Same. subst source.
  assert (Base : NativeCxxLogic.below n M).
  { destruct See as (_ & _ & _ & Raw & Track).
    exact (NativeUnrTableBirth.running_below i tau own h c K M n (conj Raw (conj Track I))). }
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Head _ _ _ Start
    ltac:(rewrite Split,Cut,!length_app;lia) Past View) as (theta & here & Then & Seen & _).
  assert (Retired : n < count here /\ NativeUnrTableStable.retired n (snd here)).
  { rewrite Final in Seen.
    refine (retired_response _ _ _ _ _ _ _ _ _ here n Done (proj1 Seen) _ Grew).
    destruct (nodes <? max_certificate_nodes L);[apply NativeCxxHeapLogic.below_update|];exact Base. }
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Rest _ _ _
    (routed_join _ _ _ _ _ Start Head) ltac:(rewrite Split,Cut,!length_app;lia)
    Then Seen) as (pi' & endState & _ & ViewEnd & Kept).
  destruct Retired as [Old Gone].
  exfalso. enough (Active : ~ NativeUnrTableStable.retired n (snd endState)) by exact (proj1 (Kept n Old Active) Gone).
  rewrite End in ViewEnd. rewrite (running_source i rho held mem cmd J endState (proj1 ViewEnd)).
  intros [_ Lost]. exact (Lost Live).
Qed.

Theorem active_farkas : forall i init es z,
  ready i -> owed i -> fit (environment i) -> earlier i init (List.length es) ->
  receivers_before i init (List.length es) ->
  forall pre post x tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem,
  let c := depth_call a q kind d k in
  let first := at_host i tau own h c K in
  let n := next (src own h) in let M := memory (src own h) in
  let dest := at_host i rho held mem cmd J in
  es = pre ++ post -> runs (initial i init) pre x -> on_client x first -> runs x post z ->
  z = (r',(A.Point (b,AtClient s dest) dest [] u,0)) -> at_table dest = true ->
  NativeCxxLogic.extends M0 M -> NativeCxxLogic.below a M0 ->
  lookup a M = Some (Cell g (checker_object ps pl act nodes)) ->
  fetch M0 pl = Some (enc_limits L) -> limits_fit L ->
  fetch M0 q = Some (enc_certificate (FarkasSum ms)) -> fits_certificate (FarkasSum ms) ->
  every constraint_fits act -> fits_size (List.length act) ->
  nodes <= max_certificate_nodes L -> (Z.of_nat d < 4294967296)%Z ->
  before_dispatch x post -> In n (map fst (memory (src held mem))) ->
  row_origin i init (List.length es) (fst r') cmd (src held mem).
Proof.
  intros * Ready Ow Fit Earlier Prior.
  intros pre post x tau own h k K M0 a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem
    c first n M dest Split Start Here Tail End Table Ext Below Obj Limits Fits Cert Size
    Valid Len Count Safe First Live.
  assert (Bound : List.length pre <= List.length es) by (rewrite Split,length_app;lia).
  destruct (depth_entry _ _ _ _ Ready Ow Fit (prior_dispatch _ _ _ _ Earlier Bound)
    (fun fs Lt => Prior fs (Nat.lt_le_trans _ _ _ Lt Bound)) tau own h K a q kind d k ms
    Start Here (NativeCxxLogic.fetch_extends _ _ _ _ Cert Ext) Safe) as (site & Frame).
  destruct x as [r v]. cbn [snd] in Frame. subst v.
  destruct (farkas_at_request _ _ _ _ Ready Ow Fit Earlier pre post r site tau own h k K M0
    a q g ps pl act nodes L kind d ms r' b s u rho cmd J held mem
    Split Start Tail End Table Ext Below Obj Limits Fits Cert Size Valid Len Count Safe First)
    as [(fs & mid & suffix & out & f & answer & Cut & Head & Rest & [ret At] & Done & Grew & _)|Origin].
  2: { exact Origin. }
  destruct (unarmed_prefix _ _ _ Head site first eq_refl) as (p & _ & Final).
  { intros before w j after Parts Run. apply (First before w j (after ++ suffix)).
    - rewrite Cut,Parts,<-app_assoc. reflexivity.
    - exact Run. }
  rewrite Final in At. injection At as _ Eq. subst p.
  exfalso. exact (live_depth i init es z Ready Ow Fit Earlier pre post r site tau own h c K a g ps pl
    act nodes L k r' b s u rho cmd J held mem fs mid suffix out f answer _ _
    Split Start End Live Cut Head Rest Final Done Grew).
Qed.

From CppL Require Import NativeUnrTableRegionUpdate NativeUnrTableSubtractCalls.
From CppL Require NativeUnrBufferClient.
Local Abbreviation store R := (memory (space R)).

Lemma disarmed_write : forall i r returned tau own h K k p value x,
  let before := at_host i tau own h (Write false p value k) K in
  stepP (r,(A.outside true returned before,0)) = Some (ChangeCell false p value,x) ->
  exists out after, snd x = (A.outside false out after,0) /\ client_memory after = response_memory after.
Proof.
  intros * Step. destruct x as [t w].
  destruct (picked _ _ _ _ _ Step) as (choice & Which & Next).
  change (Some (A.outside true returned before,0) = Some choice) in Which. injection Which as <-.
  unfold P.stepP,A.stepP,loan_step in Next.
  cbn [A.active A.outside] in Next.
  assert (Off : at_table before = false) by reflexivity. rewrite Off in Next.
  destruct (B.stepP before) as [[e after]|] eqn:Move;[|discriminate].
  destruct e;try discriminate. destruct b;[discriminate|].
  destruct (write_through _ _ _) as [out|];[|discriminate].
  injection Next as <- <- <-. exists out,after. split;[reflexivity|].
  unfold before,B.stepP,B.advance,H.ppace in Move.
  cbn [fst snd H.pstep H.pperform] in Move.
  destruct (NativeUnrBufferClient.assigned own false h p0 v) as [h'|];[|discriminate].
  injection Move as <-. reflexivity.
Qed.

Lemma paid_rows : empty_at_launch ->
  forall i init n, ready i -> owed i -> fit (environment i) ->
  earlier i init n -> receivers_before i init n ->
  forall pre r returned tau own h K k g j value x out after post z s T rs,
  let p := receiver returned in let dest := referenced_term p g j in
  let before := at_host i tau own h (Write false dest value k) K in
  let y := (r,(A.outside true returned before,0)) in
  List.length pre + S (List.length post) <= n ->
  runs (initial i init) pre y -> stepP y = Some (ChangeCell false dest value,x) ->
  snd x = (A.outside false out after,0) -> runs x post z ->
  NativeUnrTableCopiedRows.client_return i x post z s p (client_memory after) ->
  direct_rows i init n (fst (fst z)) s p T rs.
Proof.
  intros Empty i init n Ready Ow Fit Earlier Prior. intros * Len Start Step End Rest Client.
  destruct (loan_prefix i init n Ready Ow Fit Earlier pre y ltac:(lia) Start)
    as (R & entry & back & recorded & previous & gap & By & Sub & Flag & Cut & Prefix & At & Saved & Walk & Quiet).
  destruct By as (prefix & u & v & site & fs & Lt & Run & Eq & Call & Located & Body).
  subst R.
  destruct (prior_call (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Prior
    _ _ _ _ Lt Run Call) as (pi & rho & held & mem & stack & id & args & cont & Point & Past & View & Owned & Link).
  subst entry.
  set (cmd := Invoke id args cont).
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (src held mem) as [M c] eqn:Source.
  unfold store in Link. destruct (space (fst u)) as [D m] eqn:Space.
  pose proof (NativeUnrTableLoanGuard.subscript_origin i (fst u) rho held mem stack
    M c D m
    cmd site fs returned back View Space Small Link Sub Located Body Flag)
    as [_ (key & ix & k0 & Shape & Read)].
  unfold cmd in Shape. injection Shape as -> -> ->.
  right;right.
  exists prefix,u,v,rho,held,mem,stack,138%positive,key,ix,[],k0,site,fs,returned,back,
    out,(client_memory after),(pre ++ [ChangeCell false dest value]),x,post,z.
  split;[exact Lt|]. split;[exact Run|]. split;[exact Call|].
  split;[reflexivity|]. split;[rewrite Source;exact Read|]. split;[exact Located|]. split;[exact Body|]. split.
  - right. split;[reflexivity|].
    exists recorded,previous,gap,r,g,j,value,tau,own,h,K,k,after.
    split;[rewrite Cut,length_app in Len;lia|]. split;[exact Prefix|]. split;[exact Saved|].
    split;[exact At|]. split;[exact Walk|]. split;[exact Quiet|].
    exact (conj Step (conj End eq_refl)).
  - split;[rewrite length_app;cbn [List.length];lia|].
    split;[exact (one_more _ _ _ _ _ Start Step)|]. split;[exact Rest|].
    split;[reflexivity|]. now right.
Qed.

(* The next subscript or read needs only the actual repayment event
   and the intervening client steps. Its issuing call is recovered from
   the run even when the caller uses a field of an expression. *)
Definition after_payment i init n R cmd s :=
  exists pre r returned tau own h K k g j value x post z b site u rho held mem J rs,
  let p := receiver returned in let dest := referenced_term p g j in
  let before := at_host i tau own h (Write false dest value k) K in
  let y := (r,(A.outside true returned before,0)) in
  let current := at_host i rho held mem cmd J in
  List.length pre + S (List.length post) <= n /\
  runs (initial i init) pre y /\ stepP y = Some (ChangeCell false dest value,x) /\
  runs x post z /\ before_dispatch x post /\ existsb (NativeUnrTableBuilder.affects p) post = false /\
  R = fst (fst z) /\ s = src held mem /\ snd z = (A.Point (b,AtClient site current) current [] u,0) /\
  fetch (memory s) p = Some (map_value T_terms rs) /\
  (observed_receiver s cmd = Some p \/ adjusting s cmd p T_terms rs).

Theorem payment_origin : forall i init n R cmd s,
  ready i -> owed i -> fit (environment i) -> earlier i init n -> receivers_before i init n ->
  after_payment i init n R cmd s -> row_origin i init n R cmd s.
Proof.
  intros * Ready Ow Fit Earlier Prior
    (pre & r & returned & tau & own & h & K & k & g & j & value & x & post & z & b & site & u & rho & held &
     mem & J & rs & Len & Start & Step & Rest & Quiet & Clear & -> & -> & End & Fetch & Use).
  pose proof NativeUnrTableCacheTag.launched_cache as Empty.
  refine (coefficient_origin _ _ _ _ _ _ _ _ _ Use).
  split;[exact Fetch|]. apply IndexedHere.
  destruct (disarmed_write i _ _ _ _ _ _ _ _ _ _ Step) as (out & after & Place & Same).
  refine (paid_rows Empty _ _ _ Ready Ow Fit Earlier Prior _ _ _ _ _ _ _ _ g j _ _ _ _ _ _ _ _ _
    Len Start Step Place Rest _).
  split.
  { assert (Smaller : List.length pre <= n) by lia.
    pose proof (proj2 (secured_before (storage_at_launch Empty) _ _ Ready Ow Fit pre r _
      (fun es Lt => Prior es (Nat.lt_le_trans _ _ _ Lt Smaller)) (prior_dispatch _ _ _ _ Earlier Smaller) Start)) as Guard.
    destruct (Guard eq_refl) as [[_ [_ [_ Home]]] _].
    unfold NativeUnrTableLoanGuard.term_place in Home.
    unfold outside_vector. destruct Home as [Eq|Eq];now rewrite Eq. }
  split.
  { destruct (unarmed_prefix _ _ _ Rest _ _ Place Quiet) as (last & Walk & _).
    exists out,after,last. exact (conj Place (conj Walk Clear)). }
  split.
  { exists out,after. split;[|exact Same]. exact (f_equal (fun v => snd (A.active (fst v))) Place). }
  exists b,site,u,rho,held,mem,cmd,J. exact (conj eq_refl End).
Qed.
