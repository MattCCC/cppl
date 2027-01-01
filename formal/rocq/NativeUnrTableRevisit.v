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
Local Abbreviation cached a g j :=
  (NativeCxxValue.member (NativeUnrSource.row_at (stamped g (field a F_values_)) j) s_second).


(* Preserve nested expression resources as well as the outer header.
   A cache load may follow reads of the same table. *)
Definition retained p M q g t N :=
  table_in N q g t /\
  forall a rs, p = field a F_values_ -> values_kept M t rs -> values_kept N t rs.

Lemma retained_same : forall p M q g t, table_in M q g t -> retained p M q g t M.
Proof. intros * Table. split;[exact Table|auto]. Qed.

Lemma retained_more : forall p M N q g t, NativeCxxLogic.extends M N ->
  table_in M q g t -> retained p M q g t N.
Proof.
  intros * More Table. split;[exact (table_extended _ _ _ _ _ More Table)|].
  intros * _ Values. exact (cache_extended _ _ _ _ More Values).
Qed.

Lemma retained_slot : forall p M N q g t l cs,
  same_place l p = true -> footprint M (l,q) cs -> NoDup cs ->
  (forall c, In c cs -> lookup c N = lookup c M) ->
  table_in M q g t -> retained p M q g t N.
Proof.
  intros * Same Region Unique Fr Table.
  split;[exact (kept_table _ _ _ _ _ _ _ Region Fr Table)|].
  intros a rs -> [Shown _].
  destruct Region as (gen & tree & Slot & How).
  pose proof (read_table_exact _ _ _ _ Slot) as Read.
  rewrite (read_table_exact _ _ _ _ Table) in Read. injection Read as <-.
  rewrite (same_root _ _ Same) in How. change (root (field a F_values_)) with a in How.
  rewrite Same in How. destruct How as (ts & Nested & ->).
  eapply values_frame;[exact Nested| | |exact Shown].
  - exact (proj2 (proj1 (NoDup_cons_iff _ _) Unique)).
  - intros c Here. apply Fr. right. apply in_or_app. now right.
Qed.

Lemma retained_end : forall R p q a g t, separated R ->
  addresses R p = Some q -> root p <> a -> table_in (store R) q g t ->
  retained p (store R) q g t (store (end_cell R a)).
Proof.
  intros * Packed Addr Other Table.
  destruct (end_slot _ _ _ _ Packed Addr Other) as (l & cs & Match & Region & Unique & Frame).
  exact (retained_slot _ _ _ _ _ _ _ _ Match Region Unique Frame Table).
Qed.

Lemma vacated_table : forall R p q g t l,
  separated R -> addresses R p = Some q -> table_in (store R) q g t ->
  same_place p l = false -> retained p (store R) q g t (store (vacate R l)).
Proof.
  intros * (regions & Layout & Unique) Addr Table Safe.
  pose proof (eq_trans (vacate_spares R l p Safe) Addr) as Keep.
  unfold vacate in Keep |- *. destruct (addresses R l) as [u|] eqn:Here;[|exact (retained_same _ _ _ _ _ Table)].
  destruct (read_table _ _) as [old|];[|exact (retained_same _ _ _ _ _ Table)].
  unfold addresses in Here.
  destruct (find _ _) as [[w j]|] eqn:At;[|discriminate].
  injection Here as ->. apply find_some in At as [Used Same]. cbn [fst] in Same.
  destruct (take_region _ _ _ _ _ _ Layout Unique Used Same)
    as (cs & rest & Item & Held & Apart).
  destruct (located _ _ _ _ _ Keep Held) as (v & xs & Match & Found & Part).
  refine (retained_slot _ _ _ _ _ _ _ _ Match Part _ _ Table).
  { apply in_split in Found as (first & last & ->). rewrite concat_app in Apart.
    exact (nodup_app_left _ _ (nodup_app_right _ _ (nodup_app_right _ _ Apart))). }
  intros c InC. apply lookup_drop_other. intro Eq. subst c.
  pose proof (region_head _ _ _ _ Item) as Head.
  apply (nodup_app_apart _ _ u Apart).
  - destruct cs as [|h tail];[discriminate|]. injection Head as ->. now left.
  - apply in_concat. now exists xs.
Qed.

Lemma moved_table : forall v R p q g t l,
  separated R -> addresses R p = Some q -> table_in (store R) q g t ->
  misses_terms p l -> retained p (store R) q g t (store (moved R l v)).
Proof.
  fix IH 1. intros v R p q g t l Packed Addr Table Safe. destruct v;try exact (retained_same _ _ _ _ _ Table).
  - destruct o as [body|];[|exact (retained_same _ _ _ _ _ Table)]. apply (IH body _ _ _ _ _ _ Packed Addr Table).
    intros Eq middle. change (NativeCxxValue.path p <>
      (NativeCxxValue.path l ++ [PSome]) ++ middle ++ [PField F_terms]).
    rewrite <- app_assoc. exact (Safe Eq (PSome::middle)).
  - destruct good;[|exact (retained_same _ _ _ _ _ Table)]. apply (IH v _ _ _ _ _ _ Packed Addr Table).
    intros Eq middle. change (NativeCxxValue.path p <>
      (NativeCxxValue.path l ++ [PSome]) ++ middle ++ [PField F_terms]).
    rewrite <- app_assoc. exact (Safe Eq (PSome::middle)).
  - cbn [moved]. apply (vacated_table _ _ _ _ _ _ Packed Addr Table).
    destruct (same_place _ _) eqn:Test;[|reflexivity].
    exfalso. exact (Safe (same_root _ _ Test) [] (place_paths _ _ Test)).
Qed.

Definition leaves_table p R v e U w q :=
  (leaves_entry p v e \/ (exists a f, p = field a f /\ f <> F_terms /\ addresses U p = Some q)) /\ forall site, writes_site v e w site ->
    slot site <> q \/ memory (node_store site) = store R.

Lemma retained_write : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e w p q g t s, List.length pre < n ->
  runs (initial i sigma) pre (r,v) -> writes_site v e w s ->
  addresses (fst r) p = Some q -> table_in (store (fst r)) q g t ->
  (slot s <> q \/ memory (node_store s) = store (fst r)) ->
  retained p (store (fst r)) q g t (store (save (fst r) s)).
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e w p q g t s Lt Run Wrote Addr Table Other.
  pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) as Short.
  assert (Previous : receivers_before i sigma (List.length pre)).
  { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
  destruct (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit pre r v Previous Short Run)
    as [Owned Guard].
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  assert (Changed : saves_except (fst r) s (slot s)).
  { pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Text.
    destruct (saved_from _ _ _ _ _ _ _ _ Text Wrote) as [[back Origin]|
      (old & y & next & l & z & Armed & _ & _ & _ & Put)].
    - exact (returned_with _ (saved_change Empty) (fun R t => unchanged_space R t (slot t))
        _ _ _ _ _ _ Ready Ow Fit Inputs Earlier Origin Owned).
    - rewrite Armed in Guard.
      destruct (Guard eq_refl) as [(Got & Plain & _) Space].
      exact (proj1 (write_owned _ _ _ _ _ Owned Small Got Plain Space Put)). }
  destruct Other as [Different|Same].
  - destruct (proj2 Changed _ _ Addr (not_eq_sym Different)) as (l & cs & Match & Region & Unique & Frame).
    exact (retained_slot _ _ _ _ _ _ _ _ Match Region Unique Frame Table).
  - cbn [space save]. rewrite Same. now apply retained_same.
Qed.

Lemma table_step_frame : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e u w p q g t, List.length pre < n ->
  runs (initial i sigma) pre (r,v) -> stepP (r,v) = Some (e,(u,w)) ->
  addresses (fst r) p = Some q -> table_in (store (fst r)) q g t ->
  leaves_table p (fst r) v e (fst u) w q ->
  addresses (fst u) p = Some q /\ retained p (store (fst r)) q g t (store (fst u)).
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e u w p q g t Lt Run One Addr Table (Idle & Other).
  split.
  { destruct Idle as [Idle|(_ & _ & _ & _ & Next)];[now rewrite (entry_step _ _ _ _ _ _ One Idle)|exact Next]. }
  pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) as Short.
  assert (Previous : receivers_before i sigma (List.length pre)).
  { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
  destruct (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit pre r v Previous Short Run)
    as [Owned _].
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (step_edit _ _ _ _ _ One)
    as [(E & src & l & x & ds & Copy)|
       [(l & site & client & _ & Active & -> & Eq)|[Eq|[(b & site & y & Active & Eq)|(s & Wrote & Eq)]]]].
  - exact (retained_more _ _ _ _ _ _ (proj1 (copy_frame _ _ _ _ _ _ _ _ _ _ Copy One)) Table).
  - assert (OtherRoot : root p <> root l).
    { destruct Idle as [Spare|(_ & _ & _ & _ & Next)].
      - unfold leaves_entry in Spare. rewrite Active in Spare. exact Spare.
      - rewrite Eq in Next. intro Same. rewrite (ends_at _ _ _ Same) in Next. discriminate. }
    assert (Apart : misses_terms p l) by (intros Same;contradiction).
    destruct (moved_table VMoved _ _ _ _ _ _ (directory_owned _ Owned) Addr Table Apart)
      as [Present Keep].
    rewrite Eq. destruct (retained_end _ _ _ (root l) _ _
      (directory_owned _ (owned_moved VMoved _ l Owned))
      (eq_trans (moved_spares VMoved _ _ _ Apart) Addr) OtherRoot Present) as [Final Safe].
    split;[exact Final|]. intros a rows Field Cache. exact (Safe a rows Field (Keep a rows Field Cache)).
  - rewrite Eq. now apply retained_same.
  - rewrite Eq. unfold leaves_entry in Idle. rewrite Active,Eq in Idle. cbn [snd] in Idle.
    destruct y as [E [tau raw]]. unfold client_event in *. cbn [snd] in Idle |- *.
    destruct raw;try exact (retained_same _ _ _ _ _ Table);destruct e;try exact (retained_same _ _ _ _ _ Table);
      try exact (retained_more _ _ _ _ _ _ (space_older _ _ _ Small) Table);
      try (refine (retained_end _ _ _ _ _ _ (directory_owned _ Owned) Addr _ Table);
        destruct Idle as [Away|(_ & _ & _ & _ & Next)];[exact Away|intro Same;rewrite (ends_at _ _ _ Same) in Next;discriminate]);
      destruct b0;try exact (retained_same _ _ _ _ _ Table);
      (refine (moved_table _ _ _ _ _ _ _ (directory_owned _ Owned) Addr Table _);
      destruct Idle as [Safe|(a & f & -> & Apart & _)];[exact Safe|];
      intros _ middle EqPath;
      change ([] ++ [PField f] = NativeCxxValue.path p0 ++ middle ++ [PField F_terms]) in EqPath;
      rewrite app_assoc in EqPath;apply app_inj_tail in EqPath;destruct EqPath as [_ Bad];apply Apart;now injection Bad).
  - rewrite Eq.
    exact (retained_write Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e w p q g t s
      Lt Run Wrote Addr Table (Other s Wrote)).
Qed.

Definition passes_table p q x es :=
  forall pre y e w post, es = pre ++ e :: post -> runs x pre y ->
    stepP y = Some (e,w) -> leaves_table p (fst (fst y)) (snd y) e (fst (fst w)) (snd w) q.

Theorem table_path_frame : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall x es z, runs x es z ->
  forall pre p q g t, List.length pre + List.length es <= n ->
  runs (initial i sigma) pre x -> passes_table p q x es ->
  addresses (fst (fst x)) p = Some q -> table_in (store (fst (fst x))) q g t ->
  addresses (fst (fst z)) p = Some q /\ retained p (store (fst (fst x))) q g t (store (fst (fst z))).
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs x es z Run.
  induction Run as [x|[u v] e [r w] fs z Step Tail IH];
    intros pre p q g t Bound Prefix Safe Addr Table;[split;[exact Addr|now apply retained_same]|].
  cbn [List.length] in Bound.
  destruct (table_step_frame Empty _ _ _ Ready Ow Fit Earlier Inputs pre _ _ _ _ _ _ _ _ _
    ltac:(lia) Prefix Step Addr Table (Safe [] _ _ _ fs eq_refl (Stay _ _ _ _) Step))
    as [Next [Kept Carry]].
  unshelve epose proof (IH _ _ _ _ _ _ (one_more _ _ _ _ _ Prefix Step) _ Next Kept) as Rest.
  - rewrite length_app. cbn [List.length]. lia.
  - intros before y j y' post Eq Seen One. subst fs.
    refine (Safe (e::before) y j y' post eq_refl _ One). econstructor;eassumption.
  - destruct Rest as (Get & Hold & More). split;[exact Get|]. split;[exact Hold|].
    intros * Eq Cache. eapply More;[exact Eq|]. exact (Carry _ _ Eq Cache).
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

Lemma placed_tree : forall R p t,
  owned_heap R -> C.below (next (space R)) (store R) -> outgoing R = Some t ->
  let D := place_tree (Heap (headers R) (space R) (calls R) (claims R) None) p t in
  addresses D p = Some (next (space R)) /\ table_in (store D) (next (space R)) 0 t.
Proof.
  intros R p t (regions & Layout & Unique & Tree) Low Out D.
  unfold detached in Unique,Tree. rewrite Out in Unique,Tree.
  split;[exact (placed_at (Heap (headers R) (space R) (calls R) (claims R) None) p t)|].
  split;[apply lookup_cons_eq|].
  split;[exact (nodes_in_cons _ _ _ _ _ (proj1 Tree) Low)|].
  split;[|exact (proj2 Tree)]. constructor;[|exact (nodup_app_left _ _ Unique)].
  intro Used. destruct (nodes_in_cells _ _ _ _ (proj1 Tree) Used) as (cell & Read).
  exact (Nat.lt_irrefl _ (Low _ _ Read)).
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
    + destruct (placed_tree R l t Own Low Out) as [Addr Table].
      exists (next (space R)),t. exact (conj Addr (conj Table Size)).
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

Lemma prior_call : prior_change -> forall i sigma n,
  ready i -> owed i -> fit (environment i) -> earlier i sigma n -> receivers_before i sigma n ->
  forall pre u v p, List.length pre < n -> runs (initial i sigma) pre (u,v) -> calling v = Some p ->
  exists pi tau own h K id args k,
    let cmd := Invoke id args k in let s := src own h in let d := (tau,Running cmd K s) in
    p = at_host i tau own h cmd K /\ past_to i sigma pi d /\ B.observes i p d /\
    owned_heap (fst u) /\ linked (fst u) (memory s) (next s) (store (fst u)) cmd.
Proof.
  intros Changed i sigma n Ready Ow Fit Earlier Inputs pre u v p Lt Run Call.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Run [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) (Nat.lt_le_incl _ _ Lt) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & draw & Past & View & _).
  pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) as Short.
  assert (Previous : receivers_before i sigma (List.length pre)).
  { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
  destruct (secured_before Changed i sigma Ready Ow Fit pre u v Previous Short Run) as [Owned _].
  destruct (linked_before _ _ _ Ready Inputs _ _ _ _ _ _ Lt Run Past View Short Owned Call)
    as (tau' & own' & h' & K' & id' & args' & k' & Eq & -> & Base & Link).
  exists pi,tau',own',h',K',id',args',k'. exact (conj Eq (conj Past (conj Base (conj Owned Link)))).
Qed.

Lemma prior_link : prior_change -> forall i sigma n,
  ready i -> owed i -> fit (environment i) -> earlier i sigma n -> receivers_before i sigma n ->
  forall pre u v tau own h K id args k,
  let cmd := Invoke id args k in let s := src own h in
  let d := (tau,Running cmd K s) in let p := at_host i tau own h cmd K in
  List.length pre < n -> runs (initial i sigma) pre (u,v) -> calling v = Some p ->
  exists pi, past_to i sigma pi d /\ B.observes i p d /\ owned_heap (fst u) /\
    linked (fst u) (memory s) (next s) (store (fst u)) cmd.
Proof.
  intros Changed i sigma n Ready Ow Fit Earlier Inputs pre u v tau own h K id args k cmd s d p Lt Run Call.
  unfold p,cmd in Call.
  destruct (prior_call Changed _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ Lt Run Call)
    as (pi & tau' & own' & h' & K' & id' & args' & k' & Eq & Past & Base & Owned & Link).
  injection Eq as <- <- <- <- <- <- <-.
  exists pi. exact (conj Past (conj Base (conj Owned Link))).
Qed.

(* The body is a walk of the member selected at the earlier call.
   Other members of the enclosing object may change. The iterator
   generation is checked in the current state. *)
(* Iterators retain the path. Both actual reads still check their own generations. *)
Definition read_again i sigma n R s p :=
  exists pre u v tau own h K id args k site fs returned q raw,
    let start := at_host i tau own h (Invoke id args k) K in
    List.length pre < n /\ runs (initial i sigma) pre (u,v) /\ calling v = Some start /\
    target (memory (src own h)) id args = Some raw /\ same_place raw p = true /\
    mutates (Invoke id args k) = false /\
    locate (fst u) start = Some site /\ body (AtSite site start) fs (AtClient returned q) /\
    (forall slot g t, addresses (fst u) raw = Some slot ->
      table_in (memory (node_store returned)) slot g t ->
      addresses R p = Some slot /\ table_in (memory (space R)) slot g t) /\
    fetch (memory s) p = fetch (memory (src own h)) raw.

Lemma repeat_size : prior_change -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s p, read_again i sigma n R s p -> read_size R (memory s) (next s) p.
Proof.
  intros Changed i sigma n Ready Ow Fit Earlier Inputs R s p
    (pre & u & v & tau & own & h & K & id & args & k & site & fs & ret & q & raw &
     Lt & Run & Call & Receiver & _ & Read & Site & Path & Blocks & Object).
  destruct (prior_link Changed _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ Lt Run Call)
    as (pi & Past & Base & Owned & Link).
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

Lemma arrow_read : forall i sigma pi tau K s x p g j k,
  ready i -> past_to i sigma pi (tau,Running (Invoke 124 [RLoc x] k) K s) ->
  fetch (memory s) x = Some (VIter (stamped g p) j) ->
  exists v, fetch (memory s) (stamped g p) = Some v.
Proof.
  intros * Ready Past It.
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
  now exists w.
Qed.

Lemma arrow_stamp : forall i sigma pi tau K s x p g j k T rs g',
  ready i -> past_to i sigma pi (tau,Running (Invoke 124 [RLoc x] k) K s) ->
  fetch (memory s) x = Some (VIter (stamped g p) j) ->
  map_at T rs g' s p -> g = g'.
Proof.
  intros * Ready Past It (v & Here & _).
  destruct (arrow_read _ _ _ _ _ _ _ p _ _ _ Ready Past It) as [w Fetch].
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

Lemma expression_owner : forall R s p seq y (f : value -> command) cont l x ds after,
  fetch (memory s) p = Some (enc_expression seq y) ->
  owner R s p seq ->
  f (enc_expression seq y) = NativeUnrLibrary.copy (enc_expression seq y) cont ->
  expression_load p (enc_expression seq y) = Some (l,x) ->
  (seq = [] -> cont (enc_expression [] y) <> Acquire ds after) ->
  f (enc_expression seq y) = Acquire ds after -> own_copy R s l x ds.
Proof.
  intros * Read Owner Copy Expr Empty Asked.
  change (Some (p,y) = Some (l,x)) in Expr. injection Expr as <- <-.
  rewrite Copy in Asked. unfold NativeUnrLibrary.copy in Asked.
  rewrite expression_copies,expression_owns,expression_needs in Asked.
  exists seq. split;[exact Read|]. split;[exact Owner|].
  destruct seq as [|entry seq];[exact (False_rect _ (Empty eq_refl Asked))|].
  split;[discriminate|]. now injection Asked.
Qed.

Lemma cached_access : forall i R s a g g' j slot tag t rs k ret,
  addresses R (field a F_values_) = Some slot ->
  table_in (store R) slot tag t -> values_kept (store R) t rs ->
  map_at T_values rs g' s (field a F_values_) ->
  NativeUnrTableCache.reads_cached ret k ->
  local_attachment i R (k (RLoc (NativeUnrSource.row_at (stamped g (field a F_values_)) j))) s.
Proof.
  intros * Addr Table Values Client Reads.
  destruct (Reads (NativeUnrSource.row_at (stamped g (field a F_values_)) j)) as (load & Next & Copy).
  rewrite Next. intros z l x ds after Read Expr Asked _.
  change (fetch (memory s) (cached a g j) = Some z) in Read.
  assert (Stamp : g = g').
  { destruct Client as (v & Here & _).
    unfold fetch,current in Read. cbn [root at_cell stamped NativeCxxValue.member NativeUnrSource.row_at version] in Read.
    change (lookup a (memory s) = Some (Cell g' v)) in Here. rewrite Here in Read.
    cbn [generation] in Read. destruct (Nat.eqb g g') eqn:Now;[now apply Nat.eqb_eq|discriminate]. }
  subst g'.
  pose proof (mapped_index _ _ _ _ _ j _ Client Read) as Index.
  rewrite (shown_length _ _ _ _ (proj1 Values)) in Index.
  apply (proj2 (nth_error_Some _ _)) in Index.
  destruct (nth_error (cells t) j) as [b|] eqn:Nth;[|contradiction].
  destruct (shown_reads _ _ _ _ _ _ _ _ _ _ (proj1 (proj2 Table)) (proj1 Values) Client Nth)
    as (key & left & right & (te & seq & y & -> & -> & Held) & Here & At).
  pose proof (NativeCxxLogic.fetch_member _ _ s_second _ (enc_expression seq y) At eq_refl) as Other.
  change (fetch (memory s) (cached a g j) = Some (enc_expression seq y)) in Other.
  rewrite Read in Other. injection Other as ->.
  refine (expression_owner _ _ _ _ _ _ _ _ _ _ _ Read _ (Copy seq y) Expr ltac:(intros _;discriminate) Asked).
  right. exists a,g,j,slot,tag,t,rs. exact (conj eq_refl (conj Addr (conj Table (conj Values Client)))).
Qed.

Lemma kept_pending : forall E wait ctx st es E' wait' ctx' st',
  body (AtText E wait ctx st) es (AtText E' wait' ctx' st') -> wait' = wait.
Proof.
  intros * Run. remember (AtText E wait ctx st) as x. remember (AtText E' wait' ctx' st') as z.
  revert E ctx st Heqx. induction Run as [x|x e y fs z Step Tail IH];intros E ctx st Eq.
  - rewrite Eq in Heqz. now injection Heqz.
  - subst x. cbn [segment_step] in Step. destruct (table_step _ _ _) as [[j mid]|];[|discriminate].
    injection Step as _ <-. unfold deliver in *.
    destruct (receive _ _ _) as [[s q]|];[|eapply IH;[exact Heqz|reflexivity]].
    subst z. inversion Tail;subst;discriminate.
Qed.

Lemma text_pending : forall s p wait code es E wait' ctx st,
  dispatch_site s p = Some (wait,code) ->
  body (AtSite s p) es (AtText E wait' ctx st) -> wait' = wait.
Proof.
  intros * Send Run. inversion Run as [|? e y fs ? First Steps];subst.
  cbn [segment_step] in First. unfold launch_site in First.
  rewrite Send in First.
  destruct (NativeUnrTableMachine.tstep _ _ _) as [[j z]|];[|discriminate].
  destruct (context_at s wait), (NativeUnrTableQuestions.table_clock z);try discriminate.
  injection First as _ <-. exact (kept_pending _ _ _ _ _ _ _ _ _ Steps).
Qed.

Definition outside_cache (a : nat) (v w : P.point) :=
  match snd (A.active (fst v)),snd (A.active (fst w)) with
  | AtText _ wait _ _,AtClient _ _ =>
      H.p_index (saved_call wait) = 137%positive -> object wait <> field a F_values_
  | _,_ => True end.

Lemma cache_writes : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pre r v e w a t, List.length pre < n -> runs (initial i sigma) pre (r,v) ->
  writes_site v e w t -> addresses (fst r) (field a F_values_) = Some (slot t) ->
  outside_cache a v w -> memory (node_store t) = store (fst r).
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pre r v e w a t Lt Run
    (back & After & Change) Addr Outside.
  pose proof (text_origin _ _ _ Ready Ow Fit Earlier _ _ _ (Nat.lt_le_incl _ _ Lt) Run) as Text.
  assert (Previous : receivers_before i sigma (List.length pre)).
  { intros es Bound. exact (Inputs es (Nat.lt_trans _ _ _ Bound Lt)). }
  destruct (secured_before (storage_at_launch Empty) i sigma Ready Ow Fit pre r v Previous
    (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Run) as [Owned Guard].
  unfold outside_cache in Outside. rewrite After in Outside.
  unfold in_text in Text.
  destruct (A.active (fst v)) as [b [s p|E waiting ctx st|s p]];[contradiction| |].
  - assert (Done : exists final, table_step E ctx st = Some (e,final) /\ receive E waiting final = Some (t,back))
      by (destruct b;exact Change).
    destruct Done as (final & Step & End).
    destruct (launched_site _ _ _ _ _ _ Text) as (prefix & u & node & y & site & fs & Short & Head & Same & Call & Found & Start).
    assert (Whole : body (AtSite site y) (fs ++ [e]) (AtClient t back)).
    { assert (Last : segment_step (AtText E waiting ctx st) = Some (e,AtClient t back)).
      { cbn [segment_step]. rewrite Step. unfold deliver. now rewrite End. }
      clear -Start Last. generalize dependent (AtText E waiting ctx st).
      intros z Start. induction Start as [x|x j nextPt past z First Next IH];intro Last.
      - econstructor;[exact Last|constructor].
      - econstructor;[exact First|exact (IH Last)]. }
    destruct (prior_call (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ Short Head Call)
      as (pi & tau & own & h & K & id & args & k & -> & Past & Base & Own & Link).
    rewrite <- Same in Addr,Found |- *.
    pose proof (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Short)) as Before.
    pose proof (saved_for Empty _ _ Ready _ _ _ _ _ _ _ _ _ _ _ _ _ Head Call Past Base Before Link
      Found Whole Own) as Effect.
    destruct (proj2 Effect a Addr) as [Keep|(addr & idx & next & Eq)];[exact Keep|].
    injection Eq as -> -> ->.
    pose proof (Empty _ _ Ready _ _ _ _ _ _ _ _ _ Head Call Past Base Before Own Link eq_refl) as Typed.
    pose proof (proj2 (numbered_run _ _ _ _ _ Head)) as Small.
    destruct (src own h) as [M c] eqn:Client.
    destruct (space (fst u)) as [D m] eqn:Heap.
    destruct (NativeUnrTableCacheRegions.value_receipt i (fst u) tau own h K M c D m a addr idx next
      site (fs ++ [e]) t back Own Heap Small Base Typed Link Found Whole) as [(wait & code & Sent & Id & Object) _].
    pose proof (text_pending _ _ _ _ _ _ _ _ _ Sent Start) as Eq. subst waiting.
    exfalso. exact (Outside Id Object).
  - destruct b;[|contradiction]. destruct Change as (l & x & _ & _ & _ & Write).
    destruct (Guard eq_refl) as [(Got & Plain & _) Space].
    exact (proj2 (write_owned _ _ _ _ _ Owned (proj2 (numbered_run _ _ _ _ _ Run)) Got Plain Space Write) _ Addr).
Qed.

Definition no_cache_return a x es :=
  forall pre y e w post, es = pre ++ e :: post -> runs x pre y ->
    stepP y = Some (e,w) -> outside_cache a (snd y) (snd w).

Lemma cache_interval : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall x es z, runs x es z ->
  forall pre pi d a q, runs (initial i sigma) pre x ->
  List.length pre + List.length es <= n ->
  past_to i sigma pi d -> P.observes i (snd x) d ->
  a < count d ->
  (forall last, P.observes i (snd z) last -> ~ S.retired a (snd last)) ->
  no_cache_return a x es -> addresses (fst (fst x)) (field a F_values_) = Some q ->
  passes_table (field a F_values_) q x es.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs x es z Path.
  induction Path as [x|[r v] e [u w] fs z One Tail IH];
    intros pre pi d a q Prefix Len Past View Old Live Off Addr.
  - intros before y j out post Eq. destruct before;discriminate.
  - cbn [List.length] in Len.
    pose proof (Earlier pi pre r v d ltac:(lia) Prefix Past View) as Can.
    destruct (taken _ _ _ _ _ _ _ _ _ Ready Past View One Can) as (events & d' & Way & Next & Quiet).
    destruct (continued _ _ _ _ _ _ _ Ready Past Way) as [Le [theta Moved]].
    pose proof (one_more _ _ _ _ _ Prefix One) as Through.
    assert (Bound : List.length (pre ++ [e]) + List.length fs <= n)
      by (rewrite length_app;cbn [List.length];lia).
    destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Tail _ _ _ Through Bound Moved Next)
      as (rho & last & _ & End & Keep).
    pose proof (proj1 (Keep a (Nat.lt_le_trans _ _ _ Old Le) (Live _ End))) as Alive.
    pose proof (live_step _ _ _ _ _ _ _ _ _ _ _ _ F_values_ Ready Past View One Way Quiet Old Alive ltac:(discriminate)) as Same.
    assert (Here : addresses (fst u) (field a F_values_) = Some q) by (rewrite Same;exact Addr).
    intros before y j out post Eq Run Step. destruct before as [|first before].
    + inversion Run;subst. injection Eq as <- <-. rewrite One in Step. injection Step as <-.
      split;[right;exists a,F_values_;split;[reflexivity|split;[discriminate|exact Here]]|]. intros site Wrote.
      destruct (Nat.eq_dec (slot site) q) as [Equal|Other];[right;subst q|now left].
      exact (cache_writes Empty _ _ _ Ready Ow Fit Earlier Inputs pre _ _ _ _ a site
        ltac:(lia) Prefix Wrote Addr (Off [] _ _ _ fs eq_refl (Stay _ _ _ _) One)).
    + inversion Run as [|? f nextPoint tail ? Step0 Steps];subst. rewrite One in Step0.
      injection Step0 as <- <-. injection Eq as Eq.
      refine (IH _ _ _ _ _ Through Bound Moved Next (Nat.lt_le_trans _ _ _ Old Le) Live _
        Here before y j out post Eq Steps Step).
      intros early current ev result after Split Short Done.
      refine (Off (e::early) current ev result after _ _ Done).
      * now rewrite Split.
      * econstructor;eassumption.
Qed.

(* The caller can identify the interval just by the field, its lifetime
   and the calls that returned. No facts about the intermediate blocks
   or about preservation of the directory are needed for that case. *)
Definition cache_window i p x es (z : point) s :=
  exists a b site u tau cmd K own h,
    let y := at_host i tau own h cmd K in
    p = field a F_values_ /\ a < clock x /\ no_cache_return a x es /\
    snd z = (A.Point (b,AtClient site y) y [] u,0) /\ s = src own h.

Lemma window_frame : empty_at_launch ->
  forall i sigma n, ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall x es z pre p q s T rs g, runs x es z -> runs (initial i sigma) pre x ->
  List.length pre + List.length es <= n ->
  cache_window i p x es z s -> map_at T rs g s p ->
  addresses (fst (fst x)) p = Some q -> passes_table p q x es.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs x es z pre p q s T rs g Path Prefix Len
    (a & b & site & u & tau & cmd & K & own & h & -> & Early & Off & Last & ->) (v & Here & _) Addr.
  destruct (live_path _ _ _ Ready Ow Earlier _ _ _ Prefix [] (reply_at (actual i)) (begun i sigma)
    (Stay _ _ _ _) ltac:(cbn [List.length];lia) (Reached _ _ _ _ _ _ _) (P.first _ _ _ Ow Fit))
    as (pi & d & Past & View & _).
  refine (cache_interval Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Path _ _ _ _ _
    Prefix Len Past View _ _ Off Addr).
  - rewrite (P.on_time _ _ _ View). exact Early.
  - intros last See. rewrite Last in See.
    pose proof (running_source i tau own h cmd K last (proj1 See)) as Eq. subst last.
    intros [_ Gone]. apply Gone. exact (in_map fst _ _ (NativeUnrBufferAgreement.lookup_in _ _ _ Here)).
Qed.

(* Begin installs the header in the routed heap. Between that event or
   an earlier read and the current call, other tables may be changed,
   copied, moved or destroyed. Only the receiver is protected. *)
Definition known_read i sigma n R s p :=
  exists pre x es z,
    List.length pre + List.length es <= n /\
    runs (initial i sigma) pre x /\ runs x es z /\ fst (fst z) = R /\
    (cache_window i p x es z s \/
     forall q, addresses (fst (fst x)) p = Some q -> passes_table p q x es) /\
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
  assert (SafePath : passes_table p slot x es).
  { destruct Safe as [Window|Keep];[|exact (Keep _ At)].
    destruct s as [M c].
    exact (window_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _
      Path Prefix Bound Window Map At). }
  destruct (table_path_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Path _ _ _ _ _ Bound
    Prefix SafePath At Table) as [Next [Held _]].
  exists T,rs,g,slot,tag,t. exact (conj Next (conj Map (conj Held Size))).
Qed.

Lemma known_empty : forall R s p T, read_size R (memory s) (next s) p ->
  fetch (memory s) p = Some (map_value T []) ->
  exists slot tag, addresses R p = Some slot /\ table_in (store R) slot tag Leaf.
Proof.
  intros * (U & rs & g & slot & tag & t & Addr & Present & Table & Size) Get.
  pose proof (map_fetch _ _ _ _ _ Present) as At. cbn [memory] in At.
  rewrite Get in At. unfold map_value in At. injection At as _ _ _ <-.
  destruct t.
  - now exists slot,tag.
  - cbn [cells] in Size. rewrite length_app in Size. cbn [List.length] in Size. lia.
Qed.

(* The emitting call is an actual earlier activation. Its saved store
   is the start of the suffix, which may contain reads of the cache
   and writes to other tables. No physical rows are supplied here. *)
Definition cache_history i sigma n R s a :=
  (known_read i sigma n R s (field a F_values_) /\
   fetch (memory s) (field a F_values_) = Some (map_value T_values [])) \/
  exists prefix u v tau own h K addr idx k site fs returned back pre x es z,
    let start := at_host i tau own h
      (Invoke 137 [RLoc (field a F_values_);RLoc (at_cell addr);RLoc (at_cell idx)] k) K in
    List.length prefix < n /\ runs (initial i sigma) prefix (u,v) /\ calling v = Some start /\
    locate (fst u) start = Some site /\ body (AtSite site start) fs (AtClient returned back) /\
    List.length pre + List.length es <= n /\
    runs (initial i sigma) pre x /\ fst (fst x) = save (fst u) returned /\
    runs x es z /\ fst (fst z) = R /\
    (cache_window i (field a F_values_) x es z s \/
     forall q, addresses (fst u) (field a F_values_) = Some q -> passes_table (field a F_values_) q x es) /\
    fetch (memory s) (field a F_values_) =
      fetch (NativeUnrTableRegionUpdate.response_memory back) (field a F_values_).

Lemma cached_table : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall R s a, cache_history i sigma n R s a ->
  exists slot tag t rs g, addresses R (field a F_values_) = Some slot /\
    table_in (store R) slot tag t /\ values_kept (store R) t rs /\
    NativeUnrTableCacheRegions.cache_keys rs /\ map_at T_values rs g s (field a F_values_).
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs R s a From.
  destruct From as [[First Get]|From].
  { destruct (known_empty _ _ _ _ (known_size Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ First) Get)
      as (slot & tag & Addr & Table).
    destruct (fetched_rows s (field a F_values_) _ _ _ [] Get) as (version & Here).
    exists slot,tag,Leaf,[],version. split;[exact Addr|]. split;[exact Table|].
    split;[apply values_kept_empty|]. split;[|exact Here].
    exists []. now split. }
  destruct From as
    (prefix & u & v & tau & own & h & K & addr & idx & k & site & fs & returned & back & pre & x & es & z &
     Lt & Run & Call & Site & Path & Bound & Prefix & Saved & Walk & <- & Safe & Object).
  destruct (prior_link (storage_at_launch Empty) _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _ Lt Run Call)
    as (pi & Past & Base & Owned & Link).
  pose proof (Empty _ _ Ready _ _ _ _ _ _ _ _ _ Run Call Past Base
    (prior_dispatch _ _ _ _ Earlier (Nat.lt_le_incl _ _ Lt)) Owned Link eq_refl) as Typed.
  pose proof (proj2 (numbered_run _ _ _ _ _ Run)) as Small.
  destruct (src own h) as [M c] eqn:Start.
  destruct (space (fst u)) as [D m] eqn:Heap.
  destruct (NativeUnrTableCacheRegions.value_receipt i (fst u) tau own h K M c D m a addr idx k
    site fs returned back Owned Heap Small Base Typed Link Site Path) as
    (_ & slot & tag & t & rs & Addr & Table & Values & Keys & Get).
  assert (At : addresses (fst (fst x)) (field a F_values_) = Some slot) by (rewrite Saved;exact Addr).
  assert (Here : table_in (store (fst (fst x))) slot tag t) by (rewrite Saved;exact Table).
  destruct (fetched_rows s (field a F_values_) _ _ _ rs (eq_trans Object Get)) as (g & Map).
  assert (SafePath : passes_table (field a F_values_) slot x es).
  { destruct Safe as [Window|Keep];[|exact (Keep _ Addr)].
    exact (window_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ _ _ _
      Walk Prefix Bound Window Map At). }
  destruct (table_path_frame Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ Walk _ _ _ _ _ Bound
    Prefix SafePath At Here) as (Next & Held & Carry).
  exists slot,tag,t,rs,g. split;[exact Next|]. split;[exact Held|]. split;[|exact (conj Keys Map)].
  apply (Carry a _ eq_refl). now rewrite Saved.
Qed.

Definition uses_cache s cmd a :=
  observed_receiver s cmd = Some (field a F_values_) \/
  (exists idx w sign v k, cmd = Invoke 135 [RLoc (field a F_values_);RLoc (at_cell idx)] k /\
    NativeKernelLinearValues.key_fits (w,sign,v) /\
    fetch (memory s) (at_cell idx) = Some (enc_typed w sign v)) \/
  exists g j k ret, NativeUnrTableCache.reads_cached ret k /\
    cmd = k (RLoc (NativeUnrSource.row_at (stamped g (field a F_values_)) j)).

Theorem use_cache : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pi tau K R s cmd a, past_to i sigma pi (tau,Running cmd K s) ->
  cache_history i sigma n R s a -> uses_cache s cmd a -> local_attachment i R cmd s.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pi tau K R s cmd a Past History Use.
  destruct (cached_table Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ History)
    as (slot & tag & t & rs & g & Addr & Table & Values & Keys & Map).
  destruct Use as [Read|[(idx & w & sign & v & k & -> & Valid & Key)|(gen & j & k & ret & Reads & ->)]].
  - assert (Size : read_size R (memory s) (next s) (field a F_values_)).
    { destruct s as [M c]. exists T_values,rs,g,slot,tag,t.
      exact (conj Addr (conj Map (conj Table (shown_length _ _ _ _ (proj1 Values))))). }
    pose proof (observed_link _ _ _ _ _ _ _ _ _ Ready Past Read Size) as Link.
    destruct cmd;try discriminate Read. intros _ _ _ _. exact Link.
  - intros _ _ _ _. destruct s as [M c].
    exact (AtTypedFind _ _ _ _ T_values expression_shown rs slot tag t w sign v
      (field a F_values_) idx g k Addr eq_refl eq_refl Table (proj1 Values) Keys Valid Key Map).
  - exact (cached_access i R s a gen g j slot tag t rs k ret Addr Table Values Map Reads).
Qed.

(* A repeated read uses the earlier physical table. If the current
   sizes differ, known_size excludes each of the two origins. *)
Definition first_with (claim : invocation -> (nat -> nat) -> nat -> heap -> command -> state -> Prop) := forall i sigma, ready i ->
  forall pi es r b site u tau cmd K own h,
  let p := at_host i tau own h cmd K in
  let d := (tau,Running cmd K (src own h)) in
  runs (initial i sigma) es (r,(A.Point (b,AtClient site p) p [] u,0)) ->
  past_to i sigma pi d -> B.observes i p d ->
  earlier i sigma (List.length es) -> owned_heap (fst r) ->
  (forall l, observed_receiver (src own h) cmd = Some l ->
    ~ known_read i sigma (List.length es) (fst r) (src own h) l) ->
  claim i sigma (List.length es) (fst r) cmd (src own h).

Definition first_receivers := first_with (fun i _ _ => local_attachment i).

Definition origin i sigma n R cmd s :=
  local_attachment i R cmd s \/
  exists a, cache_history i sigma n R s a /\ uses_cache s cmd a.
Definition receiver_origins := first_with origin.

Theorem attached_from_cases : forall (claim : invocation -> (nat -> nat) -> nat -> heap -> command -> state -> Prop), empty_at_launch ->
  (forall i sigma n, ready i -> owed i -> fit (environment i) ->
    earlier i sigma n -> receivers_before i sigma n ->
    forall pi tau K R s cmd, past_to i sigma pi (tau,Running cmd K s) ->
    claim i sigma n R cmd s -> local_attachment i R cmd s) ->
  first_with claim -> owned_receivers.
Proof.
  intros claim Empty Resolve First i sigma Ready pi es.
  assert (All : forall n, receivers_before i sigma n).
  { clear pi es. intro n. induction n as [n IH] using lt_wf_ind.
    intros pre Lt pi r b site u tau cmd K own h p d Run Past View Earlier Owned.
    pose proof (First _ _ Ready _ _ _ _ _ _ _ _ _ _ _ Run Past View Earlier Owned) as Fresh.
    destruct View as (_ & Ow & Fit & _).
    assert (Other : (forall l, observed_receiver (src own h) cmd = Some l ->
      ~ known_read i sigma (List.length pre) (fst r) (src own h) l) ->
      local_attachment i (fst r) cmd (src own h)).
    { intro NotRead. exact (Resolve _ _ _ Ready Ow Fit Earlier (IH _ Lt) _ _ _ _ _ _ Past (Fresh NotRead)). }
    destruct (observed_receiver (src own h) cmd) as [l|] eqn:Seen.
    2: { apply Other. intros q Eq. discriminate. }
    destruct (size_cases _ (src own h) l Owned) as [Valid|Missing].
    - pose proof (observed_link _ _ _ _ _ _ _ _ _ Ready Past Seen Valid) as Link.
      destruct cmd;try discriminate Seen. intros _ _ _ _. exact Link.
    - apply Other. intros q Eq Again. injection Eq as <-. apply Missing.
      exact (known_size Empty _ _ _ Ready Ow Fit Earlier (IH _ Lt) _ _ _ Again). }
  exact (All _ es (Nat.lt_succ_diag_r _) pi).
Qed.

Lemma from_origin : empty_at_launch -> forall i sigma n,
  ready i -> owed i -> fit (environment i) ->
  earlier i sigma n -> receivers_before i sigma n ->
  forall pi tau K R s cmd, past_to i sigma pi (tau,Running cmd K s) ->
  origin i sigma n R cmd s -> local_attachment i R cmd s.
Proof.
  intros Empty i sigma n Ready Ow Fit Earlier Inputs pi tau K R s cmd Past [Done|(a & History & Use)].
  - exact Done.
  - exact (use_cache Empty _ _ _ Ready Ow Fit Earlier Inputs _ _ _ _ _ _ _ Past History Use).
Qed.

Theorem attached_from_origins : empty_at_launch -> receiver_origins -> owned_receivers.
Proof. intro Empty. exact (attached_from_cases origin Empty (from_origin Empty)). Qed.

Theorem table_refined_from_origins : receiver_origins -> m7 host.
Proof.
  intro From. apply NativeUnrTableCacheTag.table_refined_from_ownership.
  exact (attached_from_origins NativeUnrTableCacheTag.launched_cache From).
Qed.

Theorem attached_from_first : empty_at_launch -> first_receivers -> owned_receivers.
Proof.
  intros Empty First. apply (attached_from_origins Empty).
  intros i sigma Ready pi es r b site u tau cmd K own h p d Run Past View Earlier Owned Fresh.
  left. exact (First _ _ Ready _ _ _ _ _ _ _ _ _ _ _ Run Past View Earlier Owned Fresh).
Qed.

Theorem table_refined_from_first : first_receivers -> m7 host.
Proof.
  intro First. apply NativeUnrTableCacheTag.table_refined_from_ownership.
  exact (attached_from_first NativeUnrTableCacheTag.launched_cache First).
Qed.
