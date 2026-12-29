From Stdlib Require Import List Arith Bool ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxSemantics NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelEncoding NativeKernelObjects NativeKernelOrderedTable NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform NativeUnrKernelMembers
  NativeUnrPlatforms NativeUnrScope NativeUnrBufferMachine NativeUnrTableMachine
  NativeUnrTableLoan NativeUnrTablePickedHost NativeUnrTablePicks NativeUnrTableTree NativeUnrTableSites
  NativeUnrTableProjection NativeUnrTableStorage NativeUnrTableRouting
  NativeUnrTableAllocation NativeUnrTableInput NativeUnrTableReceivers NativeUnrTableIterators NativeUnrTableAgreement.
From CppL Require NativeCxxLogic NativeUnrBufferSource NativeUnrLibrary NativeUnrTableLogic.
From CppL Require Import NativeUnrTableAlive NativeUnrTableOwnership NativeUnrTableOrigin.
From CppL Require Import NativeUnrTableCompared NativeUnrTableSecured.
From CppL Require NativeUnrTableCacheTag.
From CppL Require NativeKernelObjectMatch NativeUnrTableReclamation NativeUnrRun NativeUnrMarks
  NativeUnrTableDonors NativeUnrSource.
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

Definition read_size R (M : NativeCxxLogic.heap) c p :=
  exists T rs g slot tag t, addresses R p = Some slot /\
    map_at T rs g (State M c) p /\ table_in (memory (space R)) slot tag t /\
    List.length rs = List.length (cells t).

(* Derive the bound at the actual receiver, including the stamped
   owning place carried by a cursor argument. *)
Lemma member_size : forall R M c id args k l,
  linked R M c (memory (space R)) (Invoke id args k) ->
  mutates (Invoke id args k) = false ->
  target M id args = Some l -> read_size R M c l.
Proof.
  intros * Link Read Found.
  remember (Invoke id args k) as cmd eqn:Form in Link,Read.
  destruct Link as
    [T rs g p j t slot tag h Addr Id Size Map Table
    |T rs g p j t slot tag h x index Addr Id Plain Size Map Table Valid It
    |T g p key v t keys slot tag h Addr Order Key Table Keys Map Got Fit
    |T same rs slot tag t w sign v p n g h Addr Order Key Table Shown Keys Fit Got Map
    |T slot tag t keys g p key ix j rest raw x h Addr Order Key Tabled Keys Map Object Got Fit Args Coerce
    | | | | | | ];try discriminate Read.
  - injection Form as <- <- <-. destruct Id as [-> | [-> | ->]];injection Found as <-.
    all: exists T,rs,g,slot,tag,t;exact (conj Addr (conj Map (conj Table Size))).
  - injection Form as <- <- <-.
    assert (Unstamp : Place (root p) None (NativeCxxValue.path p) = p).
    { destruct p;cbn in Plain;now subst. }
    destruct Id as [-> | [-> | ->]];cbn [target iterator_arg Pos.eqb] in Found;
      try rewrite (It eq_refl) in Found.
    all: cbn [owner_at stamped root NativeCxxValue.path] in Found;
      rewrite Unstamp in Found;injection Found as <-.
    all: exists T,rs,g,slot,tag,t;exact (conj Addr (conj Map (conj Table Size))).
  - injection Form as <- <- <-. injection Found as <-.
    exists T,(rows t),g,slot,tag,t. exact (conj Addr (conj Map (conj Table (eq_sym (cells_length t))))).
  - injection Form as <- <- <-. injection Found as <-.
    exists T,rs,g,slot,tag,t. exact (conj Addr (conj Map (conj Table (shown_length _ _ _ _ Shown)))).
  - destruct Args;discriminate Read.
Qed.

Lemma size_cases : forall R s p, owned_heap R ->
  read_size R (memory s) (next s) p \/ ~ read_size R (memory s) (next s) p.
Proof.
  intros R [M c] p Owned. cbn [memory next].
  destruct (addresses R p) as [q|] eqn:Slot.
  2: { right. intros (T & rs & g & slot & tag & t & A & _). congruence. }
  destruct (NativeUnrTableReclamation.receiver_table _ _ _ (directory_owned _ Owned) Slot)
    as (tag & t & Table).
  assert (Check : read_size R M c p ->
    exists T rs, fetch M p = Some (map_value T rs) /\ List.length rs = List.length (cells t)).
  { intros (T & rs & g & u & z & w & Addr & Map & There & Size).
    rewrite Slot in Addr. injection Addr as <-.
    pose proof (read_table_exact _ _ _ _ There) as Eq.
    rewrite (read_table_exact _ _ _ _ Table) in Eq. injection Eq as <-.
    exists T,rs. exact (conj (map_fetch _ _ _ _ _ Map) Size). }
  destruct (fetch M p) as [v|] eqn:Read.
  2: { right. intros Had. destruct (Check Had) as (? & ? & Bad & _). discriminate. }
  destruct v;try solve [right;intros Had;destruct (Check Had) as (? & ? & Bad & _);discriminate].
  match type of Read with
  | fetch _ _ = Some (VMap ?o ?k ?w ?rows) =>
      destruct (Nat.eq_dec (List.length rows) (List.length (cells t))) as [Eq|Bad];
      [destruct (fetched_rows (State M c) p o k w rows Read) as (g & Map);
       left;exists (Instance k w o),rows,g,q,tag,t;exact (conj Slot (conj Map (conj Table Eq)))
      |right;intros Had;destruct (Check Had) as (? & ? & Same & Len);
       injection Same as _ _ _ Rows;congruence]
  end.
Qed.

(* The body is a walk of the member selected at the earlier call.
   Other members of the enclosing object may change. The iterator
   generation is checked in the current state. *)
Definition read_again i sigma n R s p :=
  exists pre u v tau own h K id args k site fs returned q,
    let start := at_host i tau own h (Invoke id args k) K in
    List.length pre < n /\ runs (initial i sigma) pre (u,v) /\ calling v = Some start /\
    target (memory (src own h)) id args = Some p /\ mutates (Invoke id args k) = false /\
    locate (fst u) start = Some site /\ body (AtSite site start) fs (AtClient returned q) /\
    (forall slot g t, addresses (fst u) p = Some slot ->
      table_in (memory (node_store returned)) slot g t ->
      addresses R p = Some slot /\ table_in (memory (space R)) slot g t) /\
    fetch (memory s) p = fetch (memory (src own h)) p.

Lemma repeat_size : prior_change -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p, read_again i sigma n R s p -> read_size R (memory s) (next s) p.
Proof.
  intros Changed i sigma n Ready Ow Fit Earlier Inputs R s p
    (pre & u & v & tau & own & h & K & id & args & k & site & fs & ret & q &
     Lt & Run & Call & Receiver & Read & Site & Path & Blocks & Object).
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & d & Past & View & _).
  pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) as Short.
  assert (Previous : receivers_before i sigma (List.length pre)).
  { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
  destruct (secured_before Changed i sigma Ready Ow Fit pre u v Previous Short Run) as [Owned _].
  destruct (linked_before _ _ _ Ready Inputs _ _ _ _ _ _ Lt Run Past View Short Owned Call)
    as (tau' & own' & h' & K' & id' & args' & k' & Eq & -> & Base & Link).
  injection Eq as <- <- <- <- <- <- <-.
  destruct (member_size _ _ _ _ _ _ _ Link Read Receiver)
    as (T & rs & g & slot & tag & t & At & AtMap & Table & Size).
  destruct (src own h) as [M c] eqn:Client.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (space (fst u)) as [D m] eqn:Heap.
  cbn [memory next] in Link.
  pose proof (read_return _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Base Heap Small Link Read Site Path) as Keep.
  rewrite Keep in Blocks. destruct (Blocks _ _ _ At Table) as [Addr Held].
  destruct s as [N d]. destruct T as [key val ord].
  destruct (fetched_rows (State N d) p ord key val rs (eq_trans Object (map_fetch _ _ _ _ _ AtMap)))
    as (gen & Got).
  exists (Instance key val ord),rs,gen,slot,tag,t. exact (conj Addr (conj Got (conj Held Size))).
Qed.

Lemma arrow_stamp : forall i sigma pi tau K s x p g j k T rs g',
  ready i -> past_to i sigma pi (tau,Running (Invoke 124 [RLoc x] k) K s) ->
  fetch (memory s) x = Some (VIter (stamped g p) j) ->
  map_at T rs g' s p -> g = g'.
Proof.
  intros * Ready Past It (v & Here & _).
  pose proof (admitted_entry _ _ _ _ _ _ _ _ _ Past) as Entry.
  assert (Mark : NativeUnrMarks.table_at NativeUnrRun.kernel_marks 124 =
    Some NativeUnrMarks.Follows) by reflexivity.
  rewrite (NativeUnrRun.kernel_tabled _ _ _ Mark) in Entry.
  change (past_to i sigma pi (tau,Running (NativeUnrSource.arrow (arrows kernel_tables) (RLoc x) Return)
    (Caller k :: K) s)) in Entry.
  cbn [NativeUnrSource.arrow pointee read load NativeUnrLibrary.sequel] in Entry.
  destruct (reached_read _ _ _ _ _ _ _ _ Ready Entry) as (z & Get & After).
  rewrite It in Get. injection Get as <-.
  cbn [load NativeUnrLibrary.sequel] in After.
  destruct (reached_read _ _ _ _ _ _ _ _ Ready After) as (v' & Again & Pointee).
  rewrite It in Again. injection Again as <-.
  destruct (reached_read _ _ _ _ _ _ _ _ Ready Pointee) as (w & Fetch & _).
  unfold fetch,current in Fetch. cbn [root stamped version] in Fetch. rewrite Here in Fetch.
  cbn [generation] in Fetch. destruct (Nat.eqb g g') eqn:Now;[now apply Nat.eqb_eq|discriminate].
Qed.

Lemma arrow_link : forall i sigma pi tau K s R x p g j k,
  ready i -> past_to i sigma pi (tau,Running (Invoke 124 [RLoc x] k) K s) ->
  read_size R (memory s) (next s) p -> version p = None ->
  fetch (memory s) x = Some (VIter (stamped g p) j) ->
  (exists f, k (RLoc (NativeUnrSource.row_at (stamped g p) j)) =
    Load (NativeCxxValue.member (NativeUnrSource.row_at (stamped g p) j) s_second) f) ->
  linked R (memory s) (next s) (memory (space R)) (Invoke 124 [RLoc x] k).
Proof.
  intros i sigma pi tau K [M c] R x p g j k Ready Past
    (T & rs & g' & slot & tag & t & At & Map & Table & Size) Plain It (f & Next).
  pose proof (arrow_stamp _ _ _ _ _ _ _ _ _ _ _ _ _ _ Ready Past It Map) as Stamp. subst g'.
  destruct (scheduled_iterator i tau tau T rs g p M c 124 x j (or_intror (or_introl eq_refl)) Map
    (fun _ => It)) as (es & Steps & _).
  destruct (scheduled_invocation _ _ _ _ _ _ _ _ (State M c)
    (NativeUnrTableLogic.Normal (iterator_reply 124 (stamped g p) j)) Steps k K) as [Through _].
  destruct (continued _ _ _ _ _ _ _ Ready Past (proj1 Through)) as [_ [rho More]].
  change (past_to i sigma rho (tau,Running (k (RLoc (NativeUnrSource.row_at (stamped g p) j))) K (State M c))) in More.
  rewrite Next in More.
  destruct (reached_read _ _ _ _ _ _ _ _ Ready More) as (w & Got & _).
  exact (AtCursor _ _ _ _ T rs g p 124 t slot tag k x j At (or_intror (or_introl eq_refl))
    Plain Size Map Table (NativeUnrTableDonors.mapped_index _ _ _ _ _ _ _ Map Got) (fun _ => It)).
Qed.

Lemma live_index : forall T rs g s p gen j v,
  map_at T rs g s p ->
  fetch (memory s) (NativeUnrSource.row_at (stamped gen p) j) = Some v ->
  gen = g /\ j < List.length rs.
Proof.
  intros * (obj & Read & _ & Map) Hit.
  unfold fetch,NativeUnrSource.row_at,stamped,current in Hit.
  cbn [root version NativeCxxValue.path] in Hit. rewrite Read in Hit.
  cbn [generation contents] in Hit.
  destruct (Nat.eqb gen g) eqn:Now;[|discriminate].
  split;[now apply Nat.eqb_eq|].
  rewrite NativeCxxLogic.path_get_app,Map in Hit.
  cbn [path_get step_get map_value] in Hit.
  apply (proj1 (nth_error_Some _ _)). intro Bad. rewrite Bad in Hit. discriminate.
Qed.

Definition indexed_receiver s v :=
  match v with
  | VIter (Place a (Some g) path) j =>
      let p := Place a None path in
      match fetch (memory s) (NativeUnrSource.row_at (stamped g p) j) with
      | Some _ => Some p | None => None end
  | _ => None end.

Definition arrow_receiver s x (k : rv -> command) :=
  match fetch (memory s) x with
  | Some (VIter (Place a (Some g) path) j) =>
      let p := Place a None path in
      let row := NativeUnrSource.row_at (stamped g p) j in
      match k (RLoc row) with
      | Load l _ => if NativeKernelObjectMatch.place_dec l (NativeCxxValue.member row s_second)
                    then Some p else None
      | _ => None end
  | _ => None end.

Definition observed_receiver s cmd :=
  match cmd with
  | Invoke id [RLoc x] k =>
      if Pos.eqb id 124 then arrow_receiver s x k
      else if Pos.eqb id 132 || Pos.eqb id 133 || Pos.eqb id 134 then Some x else None
  | Invoke id [RVal v] _ =>
      if Pos.eqb id 123 || Pos.eqb id 125 then indexed_receiver s v else None
  | _ => None end.

Lemma index_link : forall R s p id v k,
  id = 123%positive \/ id = 125%positive ->
  indexed_receiver s v = Some p -> read_size R (memory s) (next s) p ->
  linked R (memory s) (next s) (memory (space R)) (Invoke id [RVal v] k).
Proof.
  intros R [M c] p id v k Id Hit Size.
  unfold indexed_receiver in Hit. destruct v;try discriminate.
  match goal with l : place |- _ =>
    first [constr_eq l p;fail 1|destruct l as [a [g|] path];[|discriminate]] end.
  match type of Hit with context[fetch _ (NativeUnrSource.row_at _ ?n)] =>
    rename n into j end.
  set (base := Place a None path) in *.
  destruct (fetch (memory (State M c)) (NativeUnrSource.row_at (stamped g base) j))
    as [w|] eqn:Fetch;[|discriminate].
  injection Hit as <-.
  destruct Size as (T & rs & gen & slot & tag & t & At & Map & Table & Bound).
  destruct (live_index _ _ _ _ _ _ _ _ Map Fetch) as [-> Valid].
  destruct Id as [->| ->].
  - exact (AtCursor _ _ _ _ T rs gen base 123 t slot tag k (at_cell 0) j At (or_introl eq_refl)
      eq_refl Bound Map Table Valid ltac:(discriminate)).
  - exact (AtCursor _ _ _ _ T rs gen base 125 t slot tag k (at_cell 0) j At (or_intror (or_intror eq_refl))
      eq_refl Bound Map Table Valid ltac:(discriminate)).
Qed.

Lemma observed_link : forall i sigma pi tau K s R cmd p,
  ready i -> past_to i sigma pi (tau,Running cmd K s) ->
  observed_receiver s cmd = Some p -> read_size R (memory s) (next s) p ->
  linked R (memory s) (next s) (memory (space R)) cmd.
Proof.
  intros * Ready Past Hit Size.
  unfold observed_receiver in Hit. destruct cmd;try discriminate.
  destruct args as [|[v|x|x] [|a rest]];try discriminate.
  - destruct (Pos.eqb i0 123 || Pos.eqb i0 125) eqn:Test;[|discriminate].
    apply orb_true_iff in Test. rewrite !Pos.eqb_eq in Test.
    exact (index_link _ _ _ _ _ _ Test Hit Size).
  - destruct (Pos.eqb i0 124) eqn:Arrow.
    + apply Pos.eqb_eq in Arrow. subst i0.
      unfold arrow_receiver in Hit.
      destruct (fetch (memory s) x) as [v|] eqn:It;[|discriminate].
      destruct v;try discriminate.
      match type of It with _ = Some (VIter ?l _) =>
        destruct l as [a [g|] path];[|discriminate] end.
      match type of Hit with context[k ?e] => destruct (k e) eqn:Next;try discriminate end.
      destruct (NativeKernelObjectMatch.place_dec _ _) as [Eq|];[|discriminate].
      subst. injection Hit as <-.
      eapply (arrow_link _ _ _ _ _ _ _ _ _ _ _ _ Ready Past Size eq_refl It).
      eexists. exact Next.
    + destruct (Pos.eqb i0 132 || Pos.eqb i0 133 || Pos.eqb i0 134) eqn:Query;[|discriminate].
      rewrite !orb_true_iff,!Pos.eqb_eq in Query. injection Hit as <-.
      destruct Size as (T & rs & g & slot & tag & t & At & Map & Table & Bound).
      exact (AtQuery _ _ _ _ T rs g x i0 t slot tag k At ltac:(tauto) Bound Map Table).
Qed.

(* A repeated read uses the earlier physical table. If the current
   sizes differ, repeat_size excludes every such earlier call. *)
Definition first_receivers := forall i sigma, ready i ->
  forall pi es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (src own h)) in
  runs (initial i sigma) es (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  past_to i sigma pi d -> B.observes i p d ->
  earlier i sigma (List.length es) -> owned_heap (fst r) ->
  (forall l, observed_receiver (src own h) cmd = Some l ->
    ~ read_again i sigma (List.length es) (fst r) (src own h) l) ->
  local_attachment i (fst r) cmd (src own h).

Theorem attached_from_first : prior_change -> first_receivers -> owned_receivers.
Proof.
  intros Changed First i sigma Ready pi es.
  assert (All : forall n, receivers_before i sigma n).
  { clear pi es. intro n. induction n as [n IH] using lt_wf_ind.
    intros pre Lt pi r b site u tau cmd K own h p d Run Past View Earlier Owned.
    pose proof (First _ _ Ready _ _ _ _ _ _ _ _ _ _ _ Run Past View Earlier Owned) as Fresh.
    destruct (observed_receiver (src own h) cmd) as [l|] eqn:Seen.
    2: { apply Fresh. intros q Eq. discriminate. }
    destruct (size_cases _ (src own h) l Owned) as [Valid|Missing].
    - pose proof (observed_link _ _ _ _ _ _ _ _ _ Ready Past Seen Valid) as Link.
      destruct cmd;try discriminate Seen. intros _ _ _ _. exact Link.
    - apply Fresh. intros q Eq Again. injection Eq as <-. apply Missing.
      destruct View as (_ & Ow & Fit & _).
      exact (repeat_size Changed _ _ _ Ready Ow Fit Earlier (IH _ Lt) _ _ _ Again). }
  exact (All _ es (Nat.lt_succ_diag_r _) pi).
Qed.

Theorem table_refined_from_first : first_receivers -> m7 host.
Proof.
  intro First. apply NativeUnrTableCacheTag.table_refined_from_ownership.
  exact (attached_from_first (storage_at_launch NativeUnrTableCacheTag.launched_cache) First).
Qed.
