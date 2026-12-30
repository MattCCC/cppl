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
  { assert (Rows : indexed_history i init (List.length es) (fst r') (src held mem) (at_cell a) T_terms []).
    { split;[exact Empty|]. apply IndexedHere. left. split;[reflexivity|now left]. }
    destruct Use as [Read|Add].
    - right;right;right;right;right;right. exists (at_cell a). split;[exact Read|].
      right. exists (at_cell a),T_terms,[]. split;[|now left].
      exact (NativeCxxFrames.same_place_paths _ _ eq_refl eq_refl).
    - right;left. exists (at_cell a),T_terms,[]. split;[exact Rows|now right]. }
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
  destruct (to_next_call _ _ _ Walk _ _ _ _ Tail (ex_intro _ site eq_refl) Call)
    as (y & rest & Parts & Head & Rest & entry & AtY).
  destruct (unarmed_prefix _ _ _ Head site first eq_refl) as (p & _ & Y).
  { intros prefix w j suffix Cut Run. apply (First prefix w j (suffix ++ rest)).
    - rewrite Parts,Cut,<-app_assoc. reflexivity.
    - exact Run. }
  rewrite Y in AtY. injection AtY as _ Same. subst p.
  destruct y as [store active]. cbn [snd] in Y. subst active.
  destruct (client_match _ _ _ Rest prior (ex_intro _ site eq_refl) eq_refl _ Call)
    as (e & nextPoint & back & after & More & Move & Suffix & _).
  pose proof (routed_join _ _ _ _ _ Start Head) as Prefix.
  rewrite Addr. rewrite Addr in Empty.
  replace r' with (fst z) by now rewrite End.
  refine (installed_map _ _ _ Ready Ow Fit Earlier _ store site tau own saved v live F e nextPoint
    after z b s u rho cmd J held mem T_terms _ Prefix Move Suffix _ _ _ Empty).
  - rewrite Split,Parts,More,!length_app. cbn [List.length]. lia.
  - intros prefix w j suffix Cut Run.
    apply (First (events ++ e::prefix) w j suffix).
    + rewrite Parts,More,Cut,<-app_assoc. reflexivity.
    + eapply routed_join;[exact Head|]. econstructor;eassumption.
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
    Positions Here Low) as (fs & events & out & f & result & full & Good & _ & [_ Access] &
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
