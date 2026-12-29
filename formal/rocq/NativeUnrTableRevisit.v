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
  NativeUnrTableDonors NativeUnrTableCopyReceipt NativeUnrTableAddressPath NativeUnrTableReclamation
  NativeUnrTableRegionUpdate NativeUnrTableSecured.
From CppL Require NativeUnrTableCacheTag.
From CppL Require NativeKernelObjectMatch NativeUnrRun NativeUnrMarks NativeUnrSource.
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

Lemma vacated_table : forall R p q g t l,
  separated R -> addresses R p = Some q -> table_in (store R) q g t ->
  same_place p l = false -> table_in (store (vacate R l)) q g t.
Proof.
  intros * (regions & Layout & Unique) Addr Table Safe.
  pose proof (eq_trans (vacate_spares R l p Safe) Addr) as Keep.
  unfold vacate in Keep |- *. destruct (addresses R l) as [u|] eqn:Here;[|exact Table].
  destruct (read_table _ _) as [old|];[|exact Table].
  unfold addresses in Here.
  destruct (find _ _) as [[w j]|] eqn:At;[|discriminate].
  injection Here as ->. apply find_some in At as [Used Same]. cbn [fst] in Same.
  destruct (take_region _ _ _ _ _ _ Layout Unique Used Same)
    as (cs & rest & Item & Held & Apart).
  destruct (located _ _ _ _ _ Keep Held) as (v & xs & _ & Found & Part).
  refine (kept_table _ _ _ _ _ _ _ Part _ Table).
  intros c InC. apply lookup_drop_other. intro Eq. subst c.
  pose proof (region_head _ _ _ _ Item) as Head.
  apply (nodup_app_apart _ _ u Apart).
  - destruct cs as [|h tail];[discriminate|]. injection Head as ->. now left.
  - apply in_concat. now exists xs.
Qed.

Lemma moved_table : forall v R p q g t l,
  separated R -> addresses R p = Some q -> table_in (store R) q g t ->
  misses_terms p l -> table_in (store (moved R l v)) q g t.
Proof.
  fix IH 1. intros v R p q g t l Packed Addr Table Safe. destruct v;try exact Table.
  - destruct o as [body|];[|exact Table]. apply (IH body _ _ _ _ _ _ Packed Addr Table).
    intros Eq middle. change (NativeCxxValue.path p <>
      (NativeCxxValue.path l ++ [PSome]) ++ middle ++ [PField F_terms]).
    rewrite <- app_assoc. exact (Safe Eq (PSome::middle)).
  - destruct good;[|exact Table]. apply (IH v _ _ _ _ _ _ Packed Addr Table).
    intros Eq middle. change (NativeCxxValue.path p <>
      (NativeCxxValue.path l ++ [PSome]) ++ middle ++ [PField F_terms]).
    rewrite <- app_assoc. exact (Safe Eq (PSome::middle)).
  - cbn [moved]. apply (vacated_table _ _ _ _ _ _ Packed Addr Table).
    destruct (same_place _ _) eqn:Test;[|reflexivity].
    exfalso. exact (Safe (same_root _ _ Test) [] (place_paths _ _ Test)).
Qed.

Definition leaves_table p v e w q :=
  leaves_entry p v e /\ forall site, writes_site v e w site -> slot site <> q.

Lemma table_step_frame : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e u w p q g t, List.length pre < n ->
  runs (initial i sigma) pre (r,v) -> stepP (r,v) = Some (e,(u,w)) ->
  addresses (fst r) p = Some q -> table_in (store (fst r)) q g t ->
  leaves_table p v e w q ->
  addresses (fst u) p = Some q /\ table_in (store (fst u)) q g t.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e u w p q g t Lt Run One Addr Table (Idle & Other).
  split;[now rewrite (entry_step _ _ _ _ _ _ One Idle)|].
  pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) as Short.
  assert (Previous : receivers_before i sigma (List.length pre)).
  { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
  destruct (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit pre r v Previous Short Run)
    as [Owned Guard].
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (step_edit _ _ _ _ _ One)
    as [(E & src & l & x & ds & Copy)|[Eq|[(b & site & y & Active & Eq)|(s & Wrote & Eq)]]].
  - exact (table_extended _ _ _ _ _ (proj1 (copy_frame _ _ _ _ _ _ _ _ _ _ Copy One)) Table).
  - now rewrite Eq.
  - rewrite Eq. unfold leaves_entry in Idle. rewrite Active in Idle. cbn [snd] in Idle.
    destruct y as [E [tau raw]]. unfold client_event. cbn [snd].
    destruct raw;try exact Table;destruct e;try exact Table;
      try exact (table_extended _ _ _ _ _ (space_older _ _ _ Small) Table);
      try exact (proj2 (end_table _ _ _ _ _ _ (directory_owned _ Owned) Addr Idle Table));
      destruct b0;try exact Table;exact (moved_table _ _ _ _ _ _ _ (directory_owned _ Owned) Addr Table Idle).
  - rewrite Eq.
    assert (Changed : saves_except (fst r) s (slot s)).
    { pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Text.
      destruct (saved_from _ _ _ _ _ _ _ _ Text Wrote) as [[back Origin]|
        (old & y & next & l & z & Armed & _ & _ & _ & Put)].
      - exact (returned_with _ (saved_change Empty) (fun R t => unchanged_space R t (slot t))
          _ _ _ _ _ _ Ready Ow Fit Inputs Earlier Origin Owned).
      - rewrite Armed in Guard.
        destruct (Guard eq_refl) as [(Got & Plain & _) Space].
        exact (write_owned _ _ _ _ _ Owned Small Got Plain Space Put). }
    exact (saved_table _ _ _ _ _ _ _ Changed Addr (not_eq_sym (Other _ Wrote)) Table).
Qed.

Definition passes_table p q x es :=
  forall pre y e w post, es = pre ++ e :: post -> runs x pre y ->
    stepP y = Some (e,w) -> leaves_table p (snd y) e (snd w) q.

Theorem table_path_frame : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall x es z, runs x es z ->
  forall pre p q g t, List.length pre + List.length es <= n ->
  runs (initial i sigma) pre x -> passes_table p q x es ->
  addresses (fst (fst x)) p = Some q -> table_in (store (fst (fst x))) q g t ->
  addresses (fst (fst z)) p = Some q /\ table_in (store (fst (fst z))) q g t.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs x es z Run.
  induction Run as [x|[u v] e [r w] fs z Step Tail IH];
    intros pre p q g t Bound Prefix Safe Addr Table;[now split|].
  cbn [List.length] in Bound.
  destruct (table_step_frame Empty _ _ _ Ready Ow Fit Earlier Inputs pre _ _ _ _ _ _ _ _ _
    ltac:(lia) Prefix Step Addr Table (Safe [] _ _ _ fs eq_refl (Stay _ _ _ _) Step))
    as [Next Kept].
  refine (IH _ _ _ _ _ _ (one_more _ _ _ _ _ Prefix Step) _ Next Kept).
  - rewrite length_app. cbn [List.length]. lia.
  - intros before y j y' post Eq Seen One. subst fs.
    refine (Safe (e::before) y j y' post eq_refl _ One). econstructor;eassumption.
Qed.

(* The count of a newly installed header is determined by the actual
   outgoing tree, including a return inside optional or expected. *)
Definition installed_count R a val p count :=
  match expression (at_cell a) val with
  | Some (l,clear) =>
      p = l /\
      match outgoing R with
      | Some t => count = List.length (cells t)
      | None => clear = true /\ count = 0 end
  | None =>
      match val with
      | VObj c _ => c = C_Builder /\ count = 0 /\
          In p [field a F_divisions_;field a F_variables_;field a F_values_;field a F_ranges_]
      | VMap _ _ _ [] => p = at_cell a /\ count = 0
      | _ => False end
  end.

Lemma installed_leaf : forall R p,
  table_in (store (install R p)) (next (space R)) 0 Leaf.
Proof.
  intros. split;[apply lookup_cons_eq|]. split;[exact I|].
  split;[constructor;[intro Bad;inversion Bad|constructor]|]. exact (conj I I).
Qed.

Lemma placed_count : forall R a v p n,
  owned_heap R -> C.below (next (space R)) (store R) ->
  installed_count R a v p n ->
  let D := begin_cell R a v in
  exists q t, addresses D p = Some q /\ table_in (store D) q 0 t /\ n = List.length (cells t).
Proof.
  intros R a v p n Own Low. unfold installed_count,begin_cell.
  destruct (expression (at_cell a) v) as [[l clear]|] eqn:Place.
  - intros [-> Size]. unfold take_tree.
    destruct (outgoing R) as [t|] eqn:Out.
    + destruct Own as (regions & Layout & Unique & Tree).
      unfold detached in Unique,Tree. rewrite Out in Unique,Tree.
      exists (next (space R)),t. split.
      { exact (placed_at (Heap (headers R) (space R) (calls R) (claims R) None) l t). }
      split;[|exact Size]. split;[apply lookup_cons_eq|].
      split;[exact (nodes_in_cons _ _ _ _ _ (proj1 Tree) Low)|].
      split;[|exact (proj2 Tree)]. constructor;[|exact (nodup_app_left _ _ Unique)].
      intro Used. destruct (nodes_in_cells _ _ _ _ (proj1 Tree) Used) as (cell & Read).
      exact (Nat.lt_irrefl _ (Low _ _ Read)).
    + destruct Size as [-> ->]. exists (next (space R)),Leaf.
      split;[apply placed_at|]. exact (conj (installed_leaf _ _) eq_refl).
  - destruct v;try contradiction.
    + intros (-> & -> & Member). rewrite Pos.eqb_refl.
      destruct (builder_slots R a) as (D & V & X & G).
      destruct Member as [<-|[<-|[<-|[<-|[]]]]].
      all: eexists;exists Leaf;split;[eassumption|];split;[|reflexivity].
      all: split;[|split;[exact I|];split;[constructor;[intro Bad;inversion Bad|constructor]|exact (conj I I)]].
      all: set (m := next (space R));set (cell := Cell 0 (table_object Leaf));
        change (store (builder R a)) with
          ((S (S (S m)),cell)::(S (S m),cell)::(S m,cell)::(m,cell)::store R);
        repeat rewrite lookup_cons_ne by lia;apply lookup_cons_eq.
    + destruct rows;[|contradiction]. intros [-> ->].
      exists (next (space R)),Leaf. split;[apply placed_at|]. exact (conj (installed_leaf _ _) eq_refl).
Qed.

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

(* Begin installs the header in the routed heap. Between that event or
   an earlier read and the current call, other tables may be changed,
   copied, moved or destroyed. Only the receiver is protected. *)
Definition known_read i sigma n R s p :=
  exists pre x es z,
    List.length pre + List.length es <= n /\
    runs (initial i sigma) pre x /\ runs x es z /\ fst (fst z) = R /\
    (forall q, addresses (fst (fst x)) p = Some q -> passes_table p q x es) /\
    (read_again i sigma n (fst (fst x)) s p \/
     exists prefix u b site E tau val k K own h a notes replies num e ord key value rs,
       let y := (A.Point (b,AtClient site (E,(tau,H.PRunning (Begin val k) K own h)))
         a notes replies,num) in
       List.length prefix < n /\ runs (initial i sigma) prefix (u,y) /\
       stepP (u,y) = Some (e,x) /\
       fetch (memory s) p = Some (VMap ord key value rs) /\
       installed_count (fst u) (next (client h)) val p (List.length rs)).

Lemma known_size : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p, known_read i sigma n R s p -> read_size R (memory s) (next s) p.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s p
    (pre & x & es & z & Bound & Prefix & Path & <- & Safe & From).
  assert (Origin : read_size (fst (fst x)) (memory s) (next s) p).
  { destruct From as [Again|
      (before & [U pending] & b & site & E & tau & val & k & K & own & h & a &
       notes & replies & num & e & ord & key & value & rs & Lt & Run & Step & Get & Count)].
    - exact (repeat_size (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Again).
    - assert (Old : receivers_before i sigma (List.length before)).
      { intros events Few. exact (Inputs events (Nat.lt_trans _ _ _ Few Lt)). }
      destruct (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit _ _ _ Old
        (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Run) as [Owned _].
      destruct x as [u w]. cbn [fst].
      destruct (NativeUnrTableCopyReceipt.begin_committed _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Step) as [_ ->].
      destruct (placed_count _ _ _ _ _ Owned (proj2 (numbered_run _ _ _ _ _ Run)) Count)
        as (slot & tree & At & Table & Size).
      destruct s as [M c]. destruct (fetched_rows (State M c) p ord key value rs Get) as (g & Map).
      exists (Instance key value ord),rs,g,slot,0,tree. exact (conj At (conj Map (conj Table Size))). }
  destruct Origin as (T & rs & g & slot & tag & t & At & Map & Table & Size).
  destruct (table_path_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Path _ _ _ _ _ Bound
    Prefix (Safe _ At) At Table) as [Next Held].
  exists T,rs,g,slot,tag,t. exact (conj Next (conj Map (conj Held Size))).
Qed.

(* A repeated read uses the earlier physical table. If the current
   sizes differ, known_size excludes each of the two origins. *)
Definition first_receivers := forall i sigma, ready i ->
  forall pi es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (src own h)) in
  runs (initial i sigma) es (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  past_to i sigma pi d -> B.observes i p d ->
  earlier i sigma (List.length es) -> owned_heap (fst r) ->
  (forall l, observed_receiver (src own h) cmd = Some l ->
    ~ known_read i sigma (List.length es) (fst r) (src own h) l) ->
  local_attachment i (fst r) cmd (src own h).

Theorem attached_from_first : first_receivers -> owned_receivers.
Proof.
  intros First i sigma Ready pi es.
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
      exact (known_size NativeUnrTableCacheTag.launched_cache _ _ _ Ready Ow Fit
        Earlier (IH _ Lt) _ _ _ Again). }
  exact (All _ es (Nat.lt_succ_diag_r _) pi).
Qed.

Theorem table_refined_from_first : first_receivers -> m7 host.
Proof.
  intro First. apply NativeUnrTableCacheTag.table_refined_from_ownership.
  exact (attached_from_first First).
Qed.
