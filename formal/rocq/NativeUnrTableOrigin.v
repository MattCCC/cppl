From Stdlib Require Import List Arith Bool ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting NativeUnrTableChecking
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeCxxLogic NativeUnrBufferSource NativeUnrTableQueries NativeUnrTableNatural
  NativeUnrTableRecorded NativeUnrTableBirth NativeUnrBufferDefinitions.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership.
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
Local Abbreviation actual_client i tau own h cmd K b site u :=
  (A.Point (b,AtClient site (at_host i tau own h cmd K)) (at_host i tau own h cmd K) [] u,0).

Definition launched i sigma n R x :=
  exists pre u v p s es,
    List.length pre < n /\ runs (initial i sigma) pre (u,v) /\
    fst u = R /\ calling v = Some p /\ locate R p = Some s /\ body (AtSite s p) es x.

Definition launched_by i sigma n R p x :=
  exists pre u v s es,
    List.length pre < n /\ runs (initial i sigma) pre (u,v) /\
    fst u = R /\ calling v = Some p /\ locate R p = Some s /\ body (AtSite s p) es x.

Lemma launched_site : forall i sigma n R p x,
  launched_by i sigma n R p x -> launched i sigma n R x.
Proof.
  intros * (pre & u & v & s & es & Run). exists pre,u,v,p,s,es. exact Run.
Qed.

Lemma append_by : forall i sigma n R p x e y, launched_by i sigma n R p x ->
  segment_step x = Some (e,y) -> launched_by i sigma n R p y.
Proof.
  intros * (pre & u & v & s & es & Lt & Run & Eq & Call & Site & Path) One.
  exists pre,u,v,s,(es ++ [e]). repeat split;try assumption.
  clear -Path One. induction Path as [z|z j w fs x Step Rest IH].
  - econstructor;[exact One|constructor].
  - econstructor;[exact Step|exact (IH One)].
Qed.

Lemma append_segment : forall i sigma n R x e y, launched i sigma n R x ->
  segment_step x = Some (e,y) -> launched i sigma n R y.
Proof.
  intros * (pre & u & v & p & s & es & Facts) One.
  apply (launched_site _ _ _ _ p). refine (append_by _ _ _ _ _ _ _ _ _ One).
  exists pre,u,v,s,es. exact Facts.
Qed.

Lemma text_caller : forall v e w b E wait ctx st,
  P.stepP v = Some (e,w) -> A.active (fst w) = (b,AtText E wait ctx st) ->
  A.client_point (fst w) = A.client_point (fst v).
Proof.
  intros [y n] e w b E wait ctx st Step After. unfold P.stepP,A.stepP in Step.
  destruct (loan_step _) as [[j [b' seg]]|];[|discriminate]. injection Step as -> <-.
  destruct seg;try discriminate After;reflexivity.
Qed.

Lemma no_pending_call : forall i b s p a rs u n d,
  P.observes i (A.Point (b,AtClient s p) a rs u,n) d ->
  calling (A.Point (b,AtClient s p) a rs u,n) = None ->
  at_table p = false.
Proof.
  intros * View No. destruct n.
  - cbn [calling] in No. destruct (at_table p);[discriminate|reflexivity].
  - destruct (P.pending_tick _ _ _ _ (proj2 View)) as (h & Tick & _).
    exact (proj1 (non_table_step_exact _ _ _ Tick)).
Qed.

Lemma no_copy_at_call : forall u v p, calling v = Some p -> prepare u v = Some (fst u).
Proof.
  intros [R old] v p Call. destruct (called _ _ Call) as (b & s & c & rs & t & -> & Table).
  destruct old as [[[l y]|] mark];[|reflexivity].
  destruct p as [E [tau [cmd K own h| | |]]];try discriminate Table.
  destruct cmd;try discriminate Table;reflexivity.
Qed.

Definition in_text i sigma n r (v : P.point) :=
  match snd (A.active (fst v)) with
  | AtSite _ _ => False
  | AtClient _ _ => True
  | x => launched_by i sigma n (fst (r : store)) (A.client_point (fst v)) x
  end.

Lemma finish_launch : forall R mark s p e w,
  at_table p = true -> finish_event R mark (launch s p) e w = commit R (launch s p) e w.
Proof.
  intros * Table. unfold finish_event.
  destruct p as [E [tau [cmd K own h| | |]]];try discriminate.
  destruct cmd;try discriminate;destruct e;destruct mark;reflexivity.
Qed.

Lemma finish_text : forall R mark v e w E wait ctx st,
  snd (A.active (fst v)) = AtText E wait ctx st ->
  finish_event R mark v e w = commit R v e w.
Proof.
  intros * At. unfold finish_event. destruct e;try reflexivity.
  unfold returning_local. rewrite At. destruct mark;reflexivity.
Qed.

Lemma text_step : forall i sigma n pre r v d e t w,
  List.length pre < n -> runs (initial i sigma) pre (r,v) ->
  in_text i sigma n r v -> P.observes i v d ->
  stepP (r,v) = Some (e,(t,w)) ->
  in_text i sigma n t w.
Proof.
  intros * Lt Run Origin View Step. unfold stepP in Step.
  destruct (select _ _) as [x|] eqn:Pick;[|discriminate].
  destruct (P.stepP _) as [[j y]|] eqn:One;[|discriminate].
  destruct (prepare _ _) as [R|] eqn:Do;[|discriminate].
  injection Step as <- <- <-. pose proof (loan_transition _ _ _ One) as Loan.
  unfold select in Pick. destruct (calling v) as [p|] eqn:Call.
  - destruct (locate _ _) as [s|] eqn:Found;[|discriminate]. injection Pick as <-.
    rewrite (no_copy_at_call r v p Call) in Do. injection Do as <-.
    destruct (called _ _ Call) as (b & old & c & rs & u & Eq & Table).
    cbn [launch A.outside fst A.active loan_step] in Loan. rewrite Table in Loan.
    destruct y as [[[b' seg] z notes replies] m].
    destruct (A.launch_text _ _ _ _ _ _ Loan) as [_ (E & wait & ctx & st & Eq')].
    subst seg. cbn [fst]. rewrite (finish_launch _ _ _ _ _ _ Table).
    cbn [in_text fst snd A.active commit launch A.outside].
    pose proof (text_caller _ _ _ b' E wait ctx st One eq_refl) as Caller.
    change (z = p) in Caller. subst z. exists pre,r,v,s,[j]. split;[exact Lt|]. split;[exact Run|]. split;[reflexivity|].
    split;[exact Call|]. split;[exact Found|].
    destruct (segment_step _) as [[ev segment']|] eqn:First;[|discriminate].
    injection Loan as -> _ ->. econstructor;[exact First|constructor].
  - injection Pick as <-.
    destruct v as [[[b [s p|E wait ctx st|s p]] c rs u] m];[contradiction| |].
    + assert (Keep : R = fst r).
      { destruct r as [R0 [[[l val]|] mark]];change (Some R0 = Some R) in Do;now injection Do. }
      subst R. cbn [fst A.active loan_step] in Loan.
      cbn [fst]. erewrite finish_text by reflexivity.
      destruct (segment_step _) as [[ev segment']|] eqn:Inner;[|discriminate].
      destruct y as [[[b' target] z notes replies] ticks]. injection Loan as -> _ ->.
      destruct target as [s p|E' wait' ctx' st'|s p];[| |exact I].
      2: { pose proof (text_caller _ _ _ b' E' wait' ctx' st' One eq_refl) as Caller.
           change (z = c) in Caller. subst z. exact (append_by _ _ _ _ _ _ _ _ Origin Inner). }
      cbn [segment_step] in Inner. destruct (table_step E ctx st) as [[j' final]|];[|discriminate].
      unfold deliver in Inner. destruct (receive E wait final) as [[t' p']|];discriminate.
    + pose proof (no_pending_call _ _ _ _ _ _ _ _ _ View Call) as Off.
      destruct y as [[[b' target] z notes replies] ticks].
      destruct (A.outside_move _ _ _ _ _ _ Off Loan) as (site & q & -> & _). exact I.
Qed.

Lemma routed_induction : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> forall I : NativeUnrTableRouting.store -> P.point -> Prop,
  I (fst (initial i sigma)) (snd (initial i sigma)) ->
  (forall pre pi r v d e t w,
    List.length pre < n -> runs (initial i sigma) pre (r,v) ->
    past_to i sigma pi d -> P.observes i v d -> I r v ->
    stepP (r,v) = Some (e,(t,w)) -> I t w) ->
  forall es r v, List.length es <= n ->
  runs (initial i sigma) es (r,v) -> I r v.
Proof.
  intros i sigma n Ready Ow Fit Earlier I First Advance es r v Len Run.
  assert (Kept : forall x fs y, runs x fs y -> forall pre pi d,
    runs (initial i sigma) pre x -> List.length pre + List.length fs <= n ->
    past_to i sigma pi d -> P.observes i (snd x) d ->
    I (fst x) (snd x) -> I (fst y) (snd y)).
  { intros * Path. induction Path as [x|[u a] e [t w] fs y One Tail IH];
      intros pre pi d Prefix Bound Past View Orig;[exact Orig|].
    cbn [List.length] in Bound.
    destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View One
      (Earlier pi pre u a d ltac:(lia) Prefix Past View)) as (events & d' & Body & Seen & _).
    destruct (continued _ _ _ _ _ _ _ Ready Past Body) as [_ [rho Next]].
    exact (IH _ _ _ (one_more _ _ _ _ _ Prefix One)
      ltac:(rewrite length_app;cbn [List.length];lia) Next Seen
      (Advance pre pi u a d e t w ltac:(lia) Prefix Past View Orig One)). }
  exact (Kept _ _ _ Run [] (reply_at (actual i)) (begun i sigma) (Stay _ _ _ _) Len
    (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit) First).
Qed.

Lemma text_origin : forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> forall es r v, List.length es <= n ->
  runs (initial i sigma) es (r,v) -> in_text i sigma n r v.
Proof.
  intros * Ready Ow Fit Earlier.
  refine (routed_induction i sigma n Ready Ow Fit Earlier (in_text i sigma n) I _).
  intros pre pi r v d e t w Lt Run _ View Orig Step.
  exact (text_step _ _ n pre _ _ _ _ _ _ Lt Run Orig View Step).
Qed.

Lemma saved_from : forall i sigma n r v e w t,
  in_text i sigma n r v -> writes_site v e w t ->
  (exists q, launched i sigma n (fst r) (AtClient t q)) \/
  (exists old p q l x, A.active (fst v) = (true,AtClient old p) /\
    e = ChangeCell false l x /\ at_table p = false /\ B.stepP p = Some (e,q) /\
    write_through old l x = Some t).
Proof.
  intros * Text (q & _ & How).
  unfold in_text in Text.
  destruct (A.active (fst v)) as [b [s p|E waiting ctx st|s p]];[contradiction| |].
  - left. exists q. assert (End : exists final, table_step E ctx st = Some (e,final) /\
        receive E waiting final = Some (t,q)) by (destruct b;exact How).
    destruct End as (final & One & Back). eapply append_segment;[exact (launched_site _ _ _ _ _ _ Text)|].
    cbn [snd segment_step]. rewrite One. unfold deliver. now rewrite Back.
  - destruct b;[|contradiction]. right. destruct How as (l & x & More).
    exists s,p,q,l,x. exact (conj eq_refl More).
Qed.

Definition mutates cmd :=
  match cmd with
  | Invoke 136%positive _ _ | Invoke 137%positive _ _ | Invoke 138%positive _ _
  | Invoke 139%positive _ _ => true
  | _ => false end.

Lemma located_at : forall R E tau own h id args k K p slot s,
  target (memory (src own h)) id args = Some p ->
  addresses R p = Some slot ->
  locate R (E,(tau,H.PRunning (Invoke id args k) K own h)) = Some s ->
  s = Site p slot (local_store s) (space R) (calls R) (claims R).
Proof.
  intros * Target Addr Found. cbn [locate snd] in Found.
  rewrite Target,Addr in Found. destruct (locals _ _ _ _);[|discriminate].
  now injection Found as <-.
Qed.

Lemma same_blocks : forall x es s p, body x es (AtClient s p) ->
  forall fs t q, body x fs (AtClient t q) -> memory (node_store s) = memory (node_store t).
Proof.
  intros * One fs t q Next.
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ One eq_refl _ _ Next eq_refl) as [_ Eq].
  now injection Eq as -> _.
Qed.

Definition client_memory (p : B.point) :=
  match snd (snd p) with
  | H.PInside m _ => memory (src (H.p_held m) (H.p_store m))
  | H.PStopped (Returned s _) | H.PStopped (Raised s _) => memory s
  | H.PRunning _ _ own h | H.PUnwound _ _ own h => memory (src own h)
  | _ => []
  end.

Lemma response_view : forall x es s p, body x es (AtClient s p) ->
  forall fs t E sigma own h c k K r digits,
  body x fs (AtClient t (response_point E sigma own (NativeUnrTableCallbacks.at_clock h c) k K r digits)) ->
  client_memory p = memory (src own h).
Proof.
  intros * Run. intros * Move.
  destruct (NativeUnrTableRecorded.one_receipt _ _ _ Run eq_refl _ _ Move eq_refl) as [_ Eq].
  injection Eq as _ ->. destruct r;reflexivity.
Qed.

Theorem read_return_memory : forall i R sigma own h K M c D m cmd s es t q,
  let start := (sigma,Running cmd K (State M c)) in
  let here := at_host i sigma own h cmd K in
  B.observes i here start -> space R = State D m -> NativeCxxLogic.below m D ->
  linked R M c D cmd -> mutates cmd = false -> locate R here = Some s ->
  body (AtSite s here) es (AtClient t q) -> memory (node_store t) = D /\ client_memory q = M.
Proof.
  intros i R sigma own h K M c D m cmd s es after back start here View Mem Small Link Read Found Run.
  assert (Client : B.client_at i here start).
  { destruct View as (_ & _ & _ & Raw & Track). exact (conj Raw (conj Track I)). }
  pose proof (NativeUnrTableBirth.running_below _ _ _ _ _ _ _ _ Client) as Low.
  assert (Same : src own h = State M c).
  { destruct Client as [[_ See] _]. cbn [here start snd] in See. inversion See. reflexivity. }
  unfold here,start in *. clear here start.
  destruct Link as
    [T rs g p id t slot tag k Addr Id Size Map Table
    |T rs g p id t slot tag k x index Addr Id Plain Size Map Table Valid It
    |T g p key v t keys slot tag k Addr Order Key Table Keys Map Got Fit
    |T same rs slot tag t w sign v p n g k Addr Order Key Table Shown Keys Fit Got Map
    |T slot tag t keys g p key ix id args raw x k Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    | | | | | | ];try discriminate Read.
  - assert (Target : target (memory (src own h)) id [RLoc p] = Some p)
      by (destruct Id as [-> | [-> | ->]];reflexivity).
    rewrite (located_at _ _ _ _ _ _ _ _ _ _ _ _ Target Addr Found),Mem in Run.
    destruct (NativeUnrTableQueries.query_segment i sigma sigma T rs g p M c id t slot tag
      (local_store s) D m (calls R) (claims R) k K own h Id Size Map Table Client) as (fs & _ & Move & _).
    split;[exact (same_blocks _ _ _ _ Run _ _ _ Move)|].
    rewrite (response_view _ _ _ _ Run _ _ _ _ _ _ _ _ _ _ _ Move). exact (f_equal memory Same).
  - assert (Unstamp : Place (root p) None (NativeCxxValue.path p) = p).
    { destruct p;cbn in Plain;now subst. }
    assert (Target : target (memory (src own h)) id [iterator_arg id x (stamped g p) index] = Some p).
    { destruct Id as [-> | [-> | ->]];cbn [target iterator_arg Pos.eqb];
        try rewrite Same;cbn [memory];try rewrite (It eq_refl).
      all: cbn [owner_at stamped root NativeCxxValue.path];now rewrite Unstamp. }
    rewrite (located_at _ _ _ _ _ _ _ _ _ _ _ _ Target Addr Found),Mem in Run.
    rewrite Size in Valid. apply (proj2 (nth_error_Some _ _)) in Valid.
    destruct (nth_error (cells t) index) as [node|] eqn:Nth;[|contradiction].
    destruct (iterator_segment i sigma sigma T rs g p M c id t slot tag
      (local_store s) D m (calls R) (claims R) k K own h x index node Id Size Map Small Table Nth It Client)
      as (fs & _ & Move & _).
    split;[exact (same_blocks _ _ _ _ Run _ _ _ Move)|].
    rewrite (response_view _ _ _ _ Run _ _ _ _ _ _ _ _ _ _ _ Move). exact (f_equal memory Same).
  - rewrite (located_at R (actual i) sigma own h 135 [RLoc p;RLoc key] k K p slot s eq_refl Addr Found),Mem in Run.
    destruct (NativeUnrTableNatural.natural_segment i sigma sigma T g p M c key v t keys slot tag
      (local_store s) D m (calls R) (claims R) k K own h Order Key Table Keys Small Low Map Got Fit Client)
      as (z & hit & fs & _ & _ & Move & _).
    split;[exact (same_blocks _ _ _ _ Run _ _ _ Move)|].
    rewrite (response_view _ _ _ _ Run _ _ _ _ _ _ _ _ _ _ _ Move). exact (f_equal memory Same).
  - rewrite (located_at R (actual i) sigma own h 135 [RLoc p;RLoc (at_cell n)] k K p slot s eq_refl Addr Found),Mem in Run.
    destruct (NativeUnrTableRecorded.recorded_find i T same rs (local_store s) M c D m (calls R) (claims R)
      slot tag t w sign v p n g sigma own h k K Order Key Table Shown Keys Fit Got Map Client)
      as (full & res & events & fs & tau & Move & _ & _ & _ & Blocks & _).
    split;[rewrite (same_blocks _ _ _ _ Run _ _ _ Move);cbn [node_store];now rewrite Blocks|].
    rewrite (response_view _ _ _ _ Run _ _ _ _ _ _ _ _ _ _ _ Move). exact (f_equal memory Same).
  - destruct Args;discriminate Read.
Qed.

Theorem read_return : forall i R sigma own h K M c D m cmd s es t q,
  let start := (sigma,Running cmd K (State M c)) in
  let here := at_host i sigma own h cmd K in
  B.observes i here start -> space R = State D m -> NativeCxxLogic.below m D ->
  linked R M c D cmd -> mutates cmd = false -> locate R here = Some s ->
  body (AtSite s here) es (AtClient t q) -> memory (node_store t) = D.
Proof.
  intros * View Mem Low Link Read Found Run.
  exact (proj1 (read_return_memory _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ View Mem Low Link Read Found Run)).
Qed.

Definition owned_receivers := forall i sigma, ready i ->
  forall pi es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (src own h)) in
  runs (initial i sigma) es (r,actual_client i tau own h cmd K b site u) ->
  past_to i sigma pi d -> B.observes i p d ->
  earlier i sigma (List.length es) -> owned_heap (fst r) ->
  local_attachment i (fst r) cmd (src own h).

Definition changed_returns := forall i sigma, ready i ->
  forall pi pre u v tau own h K cmd s es t q,
  let R := fst u in let p := at_host i tau own h cmd K in
  let state := src own h in let d := (tau,Running cmd K state) in
  runs (initial i sigma) pre (u,v) -> calling v = Some p ->
  past_to i sigma pi d -> B.observes i p d ->
  linked R (memory state) (next state) (memory (space R)) cmd ->
  mutates cmd = true -> locate R p = Some s ->
  body (AtSite s p) es (AtClient t q) ->
  owned_heap R -> owned_heap (save R t).

Definition written_refs := forall i sigma, ready i -> owed i -> fit (environment i) ->
  forall pre u v old p l x q t w s, runs (initial i sigma) pre (u,v) ->
  A.active (fst v) = (true,AtClient old p) ->
  at_table p = false -> B.stepP p = Some (ChangeCell false l x,q) ->
  write_through old l x = Some s ->
  stepP (u,v) = Some (ChangeCell false l x,(t,w)) ->
  earlier i sigma (List.length pre) ->
  owned_heap (fst u) -> owned_heap (save (fst u) s).

Lemma prior_dispatch : forall i sigma n m, earlier i sigma n -> m <= n -> earlier i sigma m.
Proof.
  intros * Past Le pi pre r v d Lt. exact (Past pi pre r v d (Nat.lt_le_trans _ _ _ Lt Le)).
Qed.

Definition prior_effect (Q : heap -> site -> Prop) := forall i sigma, ready i ->
  forall pi pre u v tau own h K cmd s es t q,
  let R := fst u in let p := at_host i tau own h cmd K in
  let state := src own h in let d := (tau,Running cmd K state) in
  runs (initial i sigma) pre (u,v) -> calling v = Some p ->
  past_to i sigma pi d -> B.observes i p d ->
  earlier i sigma (List.length pre) ->
  linked R (memory state) (next state) (memory (space R)) cmd ->
  mutates cmd = true -> locate R p = Some s ->
  body (AtSite s p) es (AtClient t q) ->
  owned_heap R -> Q R t.

Definition prior_change := prior_effect (fun R t => owned_heap (save R t)).

Lemma before_change : changed_returns -> prior_change.
Proof.
  intros Changed i sigma Ready pi pre u v tau own h K cmd s es t q R p state d Run Call Past View _.
  exact (Changed _ _ Ready _ _ _ _ _ _ _ _ _ _ _ _ _ Run Call Past View).
Qed.

(* A completed member can only have started on a strict prefix. *)
Definition receivers_before i sigma n :=
  forall es, List.length es < n -> forall pi r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (src own h)) in
  runs (initial i sigma) es (r,actual_client i tau own h cmd K b site u) ->
  past_to i sigma pi d -> B.observes i p d ->
  earlier i sigma (List.length es) -> owned_heap (fst r) ->
  local_attachment i (fst r) cmd (src own h).

Lemma prior_receivers : owned_receivers -> forall i sigma, ready i ->
  forall n, receivers_before i sigma n.
Proof. intros Inputs i sigma Ready n es _ pi. exact (Inputs i sigma Ready pi es). Qed.

Lemma linked_before : forall i sigma n, ready i ->
  receivers_before i sigma n -> forall pi pre u v d p,
  List.length pre < n -> runs (initial i sigma) pre (u,v) ->
  past_to i sigma pi d -> P.observes i v d ->
  earlier i sigma (List.length pre) -> owned_heap (fst u) -> calling v = Some p ->
  exists tau own h K id args k,
    let cmd := Invoke id args k in let s := src own h in
    p = at_host i tau own h cmd K /\ d = (tau,Running cmd K s) /\ B.observes i p d /\
    linked (fst u) (memory s) (next s) (memory (space (fst u))) cmd.
Proof.
  intros i sigma n Ready Inputs pi pre u v d p Lt Run Past View Earlier Owned Call.
  destruct (called _ _ Call) as (b & old & a & rs & replies & -> & Table).
  change (B.observes i a d /\ a = p /\ rs = []) in View. destruct View as [Base [-> ->]].
  pose proof (calls_on_checks i p d Base Table) as Check.
  destruct p as [E [tau raw]]. destruct raw as [c K own h| | |];try discriminate.
  destruct c;try discriminate.
  pose proof (proj1 Base) as Eq. cbn [fst] in Eq. subst E.
  pose proof (running_source i tau own h (Invoke i0 args k) K _ Base) as Eq. subst d.
  destruct (receiver_input _ _ _ _ _ _ _ _ _ _ Ready Past Base Table Check) as [Form Search].
  pose proof (Inputs pre Lt pi u b old replies tau (Invoke i0 args k) K own h
    Run Past Base Earlier Owned Table Check Form Search) as Link.
  exists tau,own,h,K,i0,args,k. exact (conj eq_refl (conj eq_refl (conj Base Link))).
Qed.

Lemma returned_with : forall Q, prior_effect Q ->
  (forall R t, owned_heap R -> memory (node_store t) = memory (space R) -> Q R t) ->
  forall i sigma n R t q, ready i -> owed i -> fit (environment i) ->
  receivers_before i sigma n -> earlier i sigma n -> launched i sigma n R (AtClient t q) ->
  owned_heap R -> Q R t.
Proof.
  intros Q Changed Hold i sigma n R t q Ready Ow Fit Inputs Earlier
    (pre & u & v & p & s & es & Lt & Run & <- & Call & Site & Path) Owned.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & d & Past & View & _).
  destruct (linked_before _ _ _ Ready Inputs _ _ _ _ _ _ Lt Run Past View
    (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Owned Call)
    as (tau & own & h & K & i0 & args & k & -> & -> & Base & Link).
  destruct (mutates (Invoke i0 args k)) eqn:Change.
  - exact (Changed _ _ Ready _ _ _ _ _ _ _ _ _ _ _ _ _ Run Call Past Base
      (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Link Change Site Path Owned).
  - destruct (src own h) as [M c] eqn:Client.
    pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
    destruct (space (fst u)) as [D m] eqn:Heap.
    cbn [memory next] in Link.
    pose proof (read_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Base Heap Small Link Change Site Path) as Eq.
    apply Hold;[exact Owned|]. now rewrite Heap.
Qed.

Lemma returned_before : prior_change ->
  forall i sigma n R t q, ready i -> owed i -> fit (environment i) ->
  receivers_before i sigma n -> earlier i sigma n -> launched i sigma n R (AtClient t q) ->
  owned_heap R -> owned_heap (save R t).
Proof.
  intro Changed. refine (returned_with _ Changed _).
  intros R t Owned Eq. unfold owned_heap,detached. cbn [save headers outgoing space].
  now rewrite Eq.
Qed.

Lemma return_from_origin : owned_receivers -> prior_change ->
  forall i sigma n R t q, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> launched i sigma n R (AtClient t q) ->
  owned_heap R -> owned_heap (save R t).
Proof.
  intros Inputs Changed i sigma n R t q Ready Ow Fit.
  exact (returned_before Changed _ _ _ _ _ _ Ready Ow Fit (prior_receivers Inputs _ _ Ready n)).
Qed.

Lemma ownership_return : owned_receivers -> changed_returns ->
  forall i sigma n R t q, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> launched i sigma n R (AtClient t q) ->
  owned_heap R -> owned_heap (save R t).
Proof. intros Inputs Changed. exact (return_from_origin Inputs (before_change Changed)). Qed.

Theorem from_updates : owned_receivers -> changed_returns -> written_refs -> m7 host.
Proof.
  intros Inputs Changed Written. apply from_receivers,receiver_induction.
  intros i sigma Ready pi es r b site u tau cmd K own h p d Run Past View Earlier.
  apply (Inputs _ _ Ready _ _ _ _ _ _ _ _ _ _ _ Run Past View Earlier).
  destruct View as (_ & Ow & Fit & _).
  refine (proj1 (ownership_run _ _ _ _ _ Run _)).
  intros pre before v e after w s Lt Prefix Step Save Eq Owned.
  pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Prefix) as Text.
  destruct (saved_from _ _ _ _ _ _ _ _ Text Save)
    as [[q Origin]|(old & client & q & l & x & Armed & -> & Off & Move & Store)].
  - exact (ownership_return Inputs Changed _ _ _ _ _ _ Ready Ow Fit Earlier Origin Owned).
  - exact (Written _ _ Ready Ow Fit _ _ _ _ _ _ _ _ _ _ _ Prefix Armed Off Move Store Step
      (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Owned).
Qed.
