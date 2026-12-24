(* The members of ordered_table.hpp against the map operations of the library,
   for the tables under std::less.

   source_host keeps a table as the rows of a map (VMap) in a place of client
   code; the text keeps it as nodes in storage. The two are compared where the
   map has the rows of the tree in their order (`map_at` with `rows t`), and
   what client code is handed is compared by the rank of the element
   (`handed`): the text hands out the node of rank i, the library the row i of
   the map. For the iterator past the end the rank is the number of rows.

   Each theorem is about one use in the kernel: the member runs from its text
   (NativeUnrTableSites) to an end, and the library's program for the same use
   comes to an end of the same kind (`agrees`), with the same exception or
   corresponding results, the same rows again on both sides, the map changed
   as the library changes it and nothing else (`left_with`), at the same
   clock, and with the same requests, made at the same clocks. The programs of
   the library are the ones NativeUnrSource.map_method and index_any run for
   an order that is std::less, from the arguments on.

   A run of the library asks a platform of its own (E'), which answers every
   request like the platform of the text (`alike`): a host may let the two
   differ in the numbers a search is directed by.

   Two differences are no part of the kernel's behaviour. The library takes
   the arguments before it searches, the text the mapped value after; a key
   and a mapped value of these tables have no storage and are not moved from,
   so nothing tells the two apart. `erase` answers with a flag in the text and
   with the number of rows erased in the library; no use in the kernel reads
   the answer (NativeUnrTableUses.erase_unread).

   A put needs a place that names an object, or a member of one, without a
   version (`own_object`): a map reached through an iterator ends by its own
   insertion, and there the library's run has no meaning.

   Place under the M7 theorem: the row `library-primitives` for the tables
   under std::less. NativeUnrTableCompared does it for the others. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation Sorted.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelObjects NativeKernelEncoding NativeKernelLinearState NativeOrderedTable NativeOrderedBalance
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableHeights
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableSource NativeUnrTableCode
  NativeUnrTableLogic NativeUnrTableTree NativeUnrTableRead NativeUnrTableInsert NativeUnrTableRank
  NativeUnrTableBound NativeUnrTableMembers NativeUnrTableNames NativeUnrTableValues NativeUnrTableStored
  NativeUnrTableSites NativeUnrMachine NativeUnrLibrary NativeUnrTableSearch.
From CppL Require NativeCxxFrames NativeKernelLinear NativeUnrTablePosition.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope prog_scope.

Local Abbreviation row_need T := ([Row (i_key T) (i_value T)]).
(* The iterator of the text; the library's is NativeUnrLibrary.iterator. *)
Local Abbreviation iterator := NativeUnrTableTree.iterator.
Local Abbreviation tshape := NativeKernelOrderedTableHeights.shape.

(* ------------------------------------------------------------------------ *)
(* The map of the library. *)
Definition map_value (T : instance) (rs : list (value * value)) : value := VMap (i_order T) (i_key T) (i_value T) rs.
(* The map at p has the rows rs, and its object the generation g. *)
Definition map_at (T : instance) (rs : list (value * value)) (g : nat) (s : state) (p : place) : Prop :=
  exists v, lookup (root p) (memory s) = Some (Cell g v) /\ (version p = None \/ version p = Some g) /\
    path_get (NativeCxxValue.path p) v = Some (map_value T rs).
(* An object of the program or a member of one. *)
Definition own_object (p : place) : Prop :=
  version p = None /\ Forall (fun st => exists f, st = PField f) (NativeCxxValue.path p).
(* The place with the generation of its object, as an iterator keeps it, and a row there. *)
Definition stamped (g : nat) (p : place) : place := Place (root p) (Some g) (NativeCxxValue.path p).
Definition row_at (q : place) (i : nat) : place := Place (root q) (version q) (NativeCxxValue.path q ++ [PRow i]).
(* The state s with other rows in the map at p, at the clock c; the same rows are not written. *)
Definition left_with (T : instance) (rs rs' : list (value * value)) (p : place) (s : state) (c : nat) (s' : state) : Prop :=
  (rs' = rs /\ s' = State (memory s) c) \/
  exists M, assign true (memory s) p (map_value T rs') = Some M /\ s' = State M c.

Lemma map_fetch : forall T rs g s p, map_at T rs g s p -> fetch (memory s) p = Some (map_value T rs).
Proof.
  intros T rs g s p (v & L & V & G). unfold fetch, current. rewrite L. cbn [generation contents].
  destruct V as [-> | ->]; [exact G | rewrite Nat.eqb_refl; exact G].
Qed.
Lemma map_current : forall T rs g s p, map_at T rs g s p -> exists c, lookup (root p) (memory s) = Some c /\
  current p c = true /\ generation c = g.
Proof.
  intros T rs g s p (v & L & V & _). exists (Cell g v). split; [exact L|]. split; [|reflexivity]. unfold current. cbn [generation].
  destruct V as [-> | ->]; [reflexivity | apply Nat.eqb_refl].
Qed.
Lemma map_stamped : forall T rs g s p, map_at T rs g s p -> map_at T rs g s (stamped g p).
Proof. intros T rs g s p (v & L & _ & G). exists v. split; [exact L|]. split; [right; reflexivity | exact G]. Qed.
Lemma row_extended : forall T rs g s p i, map_at T rs g s p -> extend g p (PRow i) = row_at (stamped g p) i.
Proof. intros T rs g s p i (v & _ & [V | V] & _); unfold extend, row_at, stamped; cbn; rewrite V; reflexivity. Qed.
Lemma map_clock : forall T rs g s p c, map_at T rs g s p -> map_at T rs g (State (memory s) c) p.
Proof. intros T rs g s p c H. exact H. Qed.

(* A write through members of objects is possible and is read back. *)
Lemma field_written : forall f fs u w, field_get f fs = Some u ->
  exists fs', field_set f w fs = Some fs' /\ field_get f fs' = Some w.
Proof.
  intros f fs u w. induction fs as [|[g v] fs IH]; intros H; [discriminate H|]. cbn [field_get field_set] in *.
  destruct (Pos.eqb f g) eqn:Eq; [eexists; split; [reflexivity|]; cbn [field_get]; rewrite Eq; reflexivity|].
  destruct (IH H) as (fs' & -> & G). eexists. split; [reflexivity|]. cbn [field_get]. rewrite Eq. exact G.
Qed.
Lemma members_written : forall w r u' q v u, Forall (fun st => exists f, st = PField f) q -> path_get q v = Some u ->
  path_set r w u = Some u' -> exists v', path_set (q ++ r) w v = Some v' /\ path_get q v' = Some u'.
Proof.
  intros w r u' q. induction q as [|st q IH]; intros v u F H W; [injection H as ->; exists u'; split; [exact W | reflexivity]|].
  apply Forall_cons_iff in F as [[f ->] F]. cbn [path_get path_set app] in *. destruct (step_get (PField f) v) as [x|] eqn:Sx; [|discriminate H].
  destruct (IH x u F H W) as (x' & -> & G). destruct v; try discriminate Sx. cbn [step_get step_set] in *.
  destruct (field_written f _ x x' Sx) as (fs' & -> & G'). eexists. split; [reflexivity|]. cbn [step_get]. rewrite G'. exact G.
Qed.
Theorem map_written : forall T rs g s p, map_at T rs g s p -> own_object p -> forall rs',
  exists M, assign true (memory s) p (map_value T rs') = Some M /\ forall c, map_at T rs' (S g) (State M c) p.
Proof.
  intros T rs g s p (v & L & _ & G) [V F] rs'.
  destruct (members_written (map_value T rs') [] _ _ v _ F G eq_refl) as (v' & Ps & Pg). rewrite app_nil_r in Ps.
  exists (update (root p) (Cell (S g) v') (memory s)). split.
  - unfold assign, current. rewrite L, V. cbn [contents generation]. rewrite Ps. reflexivity.
  - intros c. exists v'. split; [exact (lookup_update_same _ _ _ _ L)|]. split; [left; exact V | exact Pg].
Qed.

(* ------------------------------------------------------------------------ *)
(* What client code is handed for one element, by the text and by the
   library: t is the tree of the table, q the map with its generation. *)
Inductive handed (t : tree) (q : place) : hrv -> rv -> Prop :=
| HandedIterator : forall i, i <= List.length (cells t) ->
    handed t q (HVal (iterator (nth_error (cells t) i))) (RVal (VIter q i))
| HandedPut : forall i a b, nth_error (cells t) i = Some a ->
    handed t q (HVal (emplaced (Some (at_cell a)) (Z.b2z b))) (RVal (VPair (VIter q i) (VBool b)))
| HandedRow : forall i a, nth_error (cells t) i = Some a ->
    handed t q (HLoc (Slot (member (at_cell a) s_row))) (RLoc (row_at q i))
| HandedMapped : forall i a, nth_error (cells t) i = Some a ->
    handed t q (HLoc (mapped_spot a)) (RLoc (member (row_at q i) s_second))
| HandedErased : forall b, handed t q (HVal (VBool b)) (RVal (VSize (Nat.b2n b)))
| HandedFlag : forall b, handed t q (HVal (VBool b)) (RVal (VBool b)).

(* The element of rank i reads the same through either: its key and its mapped value. *)
Lemma nodes_row : forall M p t i a, nodes_in M p t -> nth_error (cells t) i = Some a ->
  exists k v, nth_error (rows t) i = Some (k, v) /\ fetch M (member (at_cell a) s_row) = Some (VPair k v).
Proof.
  intros M p t. revert p. induction t as [|l IHl a0 k v h r IHr]; intros p i a N At; [destruct i; discriminate At|].
  cbn [nodes_in cells rows] in *. destruct N as ((g & L) & Nl & Nr). pose proof (rows_cells l) as El.
  destruct (Nat.lt_trichotomy i (List.length (cells l))) as [Lt|[Eq|Gt]].
  - rewrite nth_error_app1 in At by exact Lt. rewrite nth_error_app1 by lia. exact (IHl _ i a Nl At).
  - subst i. rewrite nth_error_app2, Nat.sub_diag in At by lia. rewrite nth_error_app2 by lia. rewrite El, Nat.sub_diag.
    injection At as <-. exists k, v. split; [reflexivity|]. unfold fetch. cbn [root member at_cell]. rewrite L. reflexivity.
  - rewrite nth_error_app2 in At by lia. rewrite nth_error_app2 by lia. rewrite El.
    destruct (i - List.length (cells l)) as [|j] eqn:Ej; [lia|]. exact (IHr _ j a Nr At).
Qed.
Lemma map_row : forall T rs g s p i k v, map_at T rs g s p -> nth_error rs i = Some (k, v) ->
  fetch (memory s) (row_at (stamped g p) i) = Some (VPair k v).
Proof.
  intros T rs g s p i k v (v0 & L & _ & G) Nr. unfold fetch, row_at, stamped, current.
  cbn [root version NativeCxxValue.path]. rewrite L. cbn [generation contents]. rewrite Nat.eqb_refl.
  assert (Pa : forall q x y, path_get q x = Some (map_value T y) -> path_get (q ++ [PRow i]) x = step_get (PRow i) (map_value T y)).
  { induction q as [|st q IH]; intros x y H; cbn [app path_get] in *; [injection H as ->; destruct (step_get (PRow i) (map_value T y)); reflexivity|].
    destruct (step_get st x); [exact (IH _ _ H) | discriminate H]. }
  rewrite (Pa _ _ _ G). cbn [map_value step_get]. rewrite Nr. reflexivity.
Qed.
Theorem handed_reads : forall T M t g s p i a, nodes_in M None t -> map_at T (rows t) g s p -> nth_error (cells t) i = Some a ->
  exists k v, nth_error (rows t) i = Some (k, v) /\ fetch M (member (at_cell a) s_row) = Some (VPair k v) /\
    fetch (memory s) (row_at (stamped g p) i) = Some (VPair k v).
Proof.
  intros T M t g s p i a N Mp At. destruct (nodes_row M None t i a N At) as (k & v & Nr & F).
  exists k, v. split; [exact Nr|]. split; [exact F | exact (map_row T (rows t) g s p i k v Mp Nr)].
Qed.

(* ------------------------------------------------------------------------ *)
(* The operations of the library. *)
Lemma position_stands : forall rs keys v i there j, map fst rs = map (fun n => V_index n) keys -> stands keys v i there ->
  position natural_order (V_index v) rs j = done (j + i, there).
Proof.
  intros rs keys v i there j Ix (Le & Bef & Aft).
  assert (Len : List.length rs = List.length keys) by (rewrite <- (length_map fst rs), Ix, length_map; reflexivity).
  assert (Kf : forall (P : Z -> Prop) l l', map fst l = map (fun n => V_index n) l' ->
            Forall (fun a => P (Z.of_nat a)) l' -> Forall (fun row => P (key_of row)) l).
  { intros P l l' El Fl. assert (G : Forall (fun u => P match u with VInt _ z => z | _ => 0%Z end) (map fst l)).
    { rewrite El. apply Forall_map. exact Fl. }
    rewrite Forall_map in G. exact G. }
  apply (NativeUnrTablePosition.position_natural (KU 32) (Z.of_nat v) rs i there j).
  - assert (G : Forall (fun u => exists zk, u = VInt (KU 32) zk) (map fst rs)).
    { rewrite Ix. apply Forall_map. apply Forall_forall. intros n _. eexists. reflexivity. }
    rewrite Forall_map in G. exact G.
  - apply (Kf (fun z => (z < Z.of_nat v)%Z) _ (firstn i keys)); [rewrite <- !firstn_map, Ix; reflexivity|].
    eapply Forall_impl; [|exact Bef]. intros a Ha. cbv beta in Ha. lia.
  - lia.
  - destruct there.
    + assert (G : nth_error (map fst rs) i = Some (V_index v)) by (rewrite Ix, nth_error_map, Aft; reflexivity).
      rewrite nth_error_map in G. destruct (nth_error rs i) as [[k x]|]; [|discriminate G]. injection G as ->. exists x. reflexivity.
    + apply (Kf (fun z => (Z.of_nat v < z)%Z) _ (skipn i keys)); [rewrite <- !skipn_map, Ix; reflexivity|].
      eapply Forall_impl; [|exact Aft]. intros a Ha. cbv beta in Ha. lia.
Qed.

Section Library.
Variable E : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Local Abbreviation arrives := (NativeUnrTableSearch.arrives E enter open).

Lemma arrives_next : forall A B (m : prog A) (f : A -> prog B) s t a rs u r,
  arrives m s [] t (Normal a) -> arrives (f a) t rs u r -> arrives (sequel m f) s rs u r.
Proof. intros A B m f s t a rs u r W F. exact (arrives_then E enter open _ _ m f s [] t a rs u r W F). Qed.
Lemma arrives_load : forall s p v, fetch (memory s) p = Some v -> proper v = true -> arrives (load p) s [] s (Normal v).
Proof. intros s p v F P k K. apply (goes_load E enter open p v k K s [] _ F P). apply goes_here. Qed.
Lemma as_map_arrives : forall T rs g s p, map_at T rs g s p ->
  arrives (as_map p) s [] s (Normal (i_order T, i_key T, i_value T, rs)).
Proof.
  intros T rs g s p H. unfold as_map. eapply arrives_next; [exact (arrives_load s p _ (map_fetch _ _ _ _ _ H) eq_refl)|].
  apply (arrives_done E enter open).
Qed.
Lemma iterator_arrives : forall T rs g s p i, map_at T rs g s p ->
  arrives (NativeUnrLibrary.iterator p i) s [] s (Normal (VIter (stamped g p) i)).
Proof.
  intros T rs g s p i H. destruct (map_current _ _ _ _ _ H) as (c & L & C & <-). unfold NativeUnrLibrary.iterator.
  apply (arrives_next _ _ (anchor p) _ s s (stamped (generation c) p)); [|apply (arrives_done E enter open)].
  intros k K. apply (goes_anchor E enter open p c k K s [] _ L C). apply goes_here.
Qed.
Lemma part_arrives : forall T rs g s p i, map_at T rs g s p ->
  arrives (part p (PRow i)) s [] s (Normal (row_at (stamped g p) i)).
Proof.
  intros T rs g s p i H. rewrite <- (row_extended _ _ _ _ _ i H). destruct (map_current _ _ _ _ _ H) as (c & L & C & <-).
  intros k K. apply (goes_part E enter open p (PRow i) c k K s [] _ L C). apply goes_here.
Qed.
Lemma store_arrives : forall b s p v M, assign b (memory s) p v = Some M ->
  arrives (store b p v) s [] (State M (next s)) (Normal tt).
Proof. intros b s p v M A k K. apply (goes_write E enter open b p v M (k tt) K s [] _ A). apply goes_here. Qed.
Lemma acquire_arrives : forall s ds, arrives (acquire ds) s [(next s, 0, ds)] (tick s)
  match serve E (next s) 0 ds with Some e => Thrown e | None => Normal tt end.
Proof.
  intros s ds k K. destruct (serve E (next s) 0 ds) as [e|] eqn:Sv.
  - exact (goes_refused E enter open ds e (k tt) K s Sv).
  - exact (goes_acquire E enter open ds (k tt) K s [] _ Sv (goes_here E enter open _)).
Qed.
Lemma obtain_plain : forall s q v, fetch (memory s) q = Some v -> whole v = true -> owns_storage v = false ->
  arrives (obtain (RLoc q)) s [] s (Normal v).
Proof.
  intros s q v F W Ow. unfold obtain. eapply arrives_next; [exact (arrives_load s q v F (whole_proper v W))|].
  unfold copy. rewrite (proj1 (whole_copies v W)), Ow. apply (arrives_done E enter open).
Qed.

(* find, by a key that stands at the rank i or before it. *)
Theorem find_arrives : forall T rs keys g s p v i there, map_at T rs g s p -> i_key T = RInt (KU 32) -> fits_index v ->
  map fst rs = map (fun n => V_index n) keys -> stands keys v i there ->
  arrives (map_find kernel_layout natural_order p (V_index v)) s [] s
    (Normal (RVal (VIter (stamped g p) (if there then i else List.length rs)))).
Proof.
  intros T rs keys g s p v i there H Ek Fv Ix St. unfold map_find. eapply arrives_next; [exact (as_map_arrives _ _ _ _ _ H)|].
  cbv beta iota. rewrite Ek, (coerce_int (KU 32) (Z.of_nat v) (index_kind v Fv)).
  eapply arrives_next; [apply (arrives_done E enter open)|]. rewrite (position_stands rs keys v i there 0 Ix St).
  eapply arrives_next; [apply (arrives_done E enter open)|]. cbn [fst snd].
  eapply arrives_next; [exact (iterator_arrives _ _ _ _ _ _ H)|]. apply (arrives_done E enter open).
Qed.

(* What a put does to the map: `ans` is its answer from the map, the rank of
   the row and whether it is new, x the mapped value of a new row. *)
Definition put_arrives (T : instance) (rs : list (value * value)) (g : nat) (s : state) (p : place) (keys : list nat) (v : nat)
    (x : value) (ans : place -> nat -> bool -> rv) (m : prog rv) : Prop :=
  forall i there, stands keys v i there ->
  let c := next s in
  if there then arrives m s [] s (Normal (ans (stamped g p) i false))
  else match serve E c 0 (row_need T) with
       | Some e => arrives m s [(c, 0, row_need T)] (State (memory s) (S c)) (Thrown e)
       | None => exists M, assign true (memory s) p (map_value T (insert_at i (V_index v, x) rs)) = Some M /\
           arrives m s [(c, 0, row_need T)] (State M (S c)) (Normal (ans (stamped (S g) p) i true))
       end.
Lemma row_put : forall T rs g s p v x i, map_at T rs g s p -> own_object p -> forall A (rest : prog A) (r : place -> A),
  (forall s' g', map_at T (insert_at i (V_index v, x) rs) g' s' p -> arrives rest s' [] s' (Normal (r (stamped g' p)))) ->
  let c := next s in
  match serve E c 0 (row_need T) with
  | Some e => arrives (acquire (row_need T) ;; store true p (map_value T (insert_at i (V_index v, x) rs)) ;; rest)
                s [(c, 0, row_need T)] (State (memory s) (S c)) (Thrown e)
  | None => exists M, assign true (memory s) p (map_value T (insert_at i (V_index v, x) rs)) = Some M /\
      arrives (acquire (row_need T) ;; store true p (map_value T (insert_at i (V_index v, x) rs)) ;; rest)
        s [(c, 0, row_need T)] (State M (S c)) (Normal (r (stamped (S g) p)))
  end.
Proof.
  intros T rs g s p v x i H Own A rest r Rest c. pose proof (acquire_arrives s (row_need T)) as Aq. fold c in Aq.
  destruct (serve E c 0 (row_need T)) as [e|].
  - exact (arrives_out E enter open _ _ _ _ _ _ _ _ Aq).
  - destruct (map_written T rs g s p H Own (insert_at i (V_index v, x) rs)) as (M & As & Mp). exists M. split; [exact As|].
    apply (arrives_then E enter open _ _ _ _ s [(c, 0, row_need T)] (tick s) tt [] _ _ Aq).
    eapply arrives_next; [exact (store_arrives true (tick s) p _ M As)|]. exact (Rest _ (S g) (Mp (S c))).
Qed.
Theorem emplace_arrives : forall T rs keys g s p v x y, map_at T rs g s p -> own_object p -> i_key T = RInt (KU 32) ->
  fits_index v -> map fst rs = map (fun n => V_index n) keys -> coerce kernel_layout conversion_depth (i_value T) y = Some x ->
  put_arrives T rs g s p keys v x (fun q i b => RVal (VPair (VIter q i) (VBool b)))
    (map_emplace kernel_layout natural_order p (V_index v) (done y)).
Proof.
  intros T rs keys g s p v x y H Own Ek Fv Ix Cy i there St c.
  assert (Eq : forall R, arrives (if there then it <- NativeUnrLibrary.iterator p i ; done (RVal (VPair it (VBool false)))
                 else acquire (row_need T) ;; store true p (map_value T (insert_at i (V_index v, x) rs)) ;;
                      it <- NativeUnrLibrary.iterator p i ; done (RVal (VPair it (VBool true)))) s (fst (fst R)) (snd (fst R)) (snd R) ->
               arrives (map_emplace kernel_layout natural_order p (V_index v) (done y)) s (fst (fst R)) (snd (fst R)) (snd R)).
  { intros R Go. unfold map_emplace. eapply arrives_next; [exact (as_map_arrives _ _ _ _ _ H)|].
    cbv beta iota. rewrite Ek, (coerce_int (KU 32) (Z.of_nat v) (index_kind v Fv)).
    eapply arrives_next; [apply (arrives_done E enter open)|]. rewrite (position_stands rs keys v i there 0 Ix St).
    eapply arrives_next; [apply (arrives_done E enter open)|]. cbn [fst snd]. rewrite Nat.add_0_l. unfold map_value in Go. rewrite Ek in Go.
    destruct there; [exact Go|]. eapply arrives_next; [apply (arrives_done E enter open)|]. rewrite Cy.
    eapply arrives_next; [apply (arrives_done E enter open)|]. exact Go. }
  destruct there.
  - apply (Eq ([], s, _)). eapply arrives_next; [exact (iterator_arrives _ _ _ _ _ _ H)|]. apply (arrives_done E enter open).
  - assert (Rest : forall s' g', map_at T (insert_at i (V_index v, x) rs) g' s' p ->
              arrives (it <- NativeUnrLibrary.iterator p i ; done (RVal (VPair it (VBool true)))) s' [] s'
                (Normal (RVal (VPair (VIter (stamped g' p) i) (VBool true))))).
    { intros s' g' H'. eapply arrives_next; [exact (iterator_arrives _ _ _ _ _ _ H')|]. apply (arrives_done E enter open). }
    pose proof (row_put T rs g s p v x i H Own _ _ (fun q => RVal (VPair (VIter q i) (VBool true))) Rest) as Pu. fold c in Pu.
    cbv zeta in Pu. destruct (serve E c 0 (row_need T)) as [e|]; [exact (Eq (_, _, _) Pu)|].
    destruct Pu as (M & As & Go). exists M. split; [exact As | exact (Eq (_, _, _) Go)].
Qed.
Theorem subscript_arrives : forall T rs keys g s p v x, map_at T rs g s p -> own_object p -> i_key T = RInt (KU 32) ->
  fits_index v -> map fst rs = map (fun n => V_index n) keys -> blank kernel_layout 8 (i_value T) = Some x ->
  put_arrives T rs g s p keys v x (fun q i _ => RLoc (member (row_at q i) s_second))
    (map_subscript kernel_layout natural_order p (V_index v)).
Proof.
  intros T rs keys g s p v x H Own Ek Fv Ix By i there St c.
  assert (Eq : forall R, arrives (if there then q <- part p (PRow i) ; done (RLoc (member q s_second))
                 else acquire (row_need T) ;; store true p (map_value T (insert_at i (V_index v, x) rs)) ;;
                      q <- part p (PRow i) ; done (RLoc (member q s_second))) s (fst (fst R)) (snd (fst R)) (snd R) ->
               arrives (map_subscript kernel_layout natural_order p (V_index v)) s (fst (fst R)) (snd (fst R)) (snd R)).
  { intros R Go. unfold map_subscript. eapply arrives_next; [exact (as_map_arrives _ _ _ _ _ H)|].
    cbv beta iota. rewrite Ek, (coerce_int (KU 32) (Z.of_nat v) (index_kind v Fv)).
    eapply arrives_next; [apply (arrives_done E enter open)|]. rewrite (position_stands rs keys v i there 0 Ix St).
    eapply arrives_next; [apply (arrives_done E enter open)|]. cbn [fst snd]. rewrite Nat.add_0_l. unfold map_value in Go. rewrite Ek in Go.
    destruct there; [exact Go|]. rewrite By. exact Go. }
  destruct there.
  - apply (Eq ([], s, _)). eapply arrives_next; [exact (part_arrives _ _ _ _ _ _ H)|]. apply (arrives_done E enter open).
  - assert (Rest : forall s' g', map_at T (insert_at i (V_index v, x) rs) g' s' p ->
              arrives (q <- part p (PRow i) ; done (RLoc (member q s_second))) s' [] s'
                (Normal (RLoc (member (row_at (stamped g' p) i) s_second)))).
    { intros s' g' H'. eapply arrives_next; [exact (part_arrives _ _ _ _ _ _ H')|]. apply (arrives_done E enter open). }
    pose proof (row_put T rs g s p v x i H Own _ _ (fun q => RLoc (member (row_at q i) s_second)) Rest) as Pu. fold c in Pu.
    cbv zeta in Pu. destruct (serve E c 0 (row_need T)) as [e|]; [exact (Eq (_, _, _) Pu)|].
    destruct Pu as (M & As & Go). exists M. split; [exact As | exact (Eq (_, _, _) Go)].
Qed.

(* erase by key: how many rows went. *)
Theorem erase_arrives : forall T rs keys g s p v i there, map_at T rs g s p -> own_object p -> i_key T = RInt (KU 32) ->
  fits_index v -> map fst rs = map (fun n => V_index n) keys -> stands keys v i there ->
  if there then exists M, assign true (memory s) p (map_value T (remove_at i rs)) = Some M /\
    arrives (map_erase kernel_layout natural_order p (V_index v)) s [] (State M (next s)) (Normal (RVal (VSize 1)))
  else arrives (map_erase kernel_layout natural_order p (V_index v)) s [] s (Normal (RVal (VSize 0))).
Proof.
  intros T rs keys g s p v i there H Own Ek Fv Ix St.
  assert (Eq : forall t r, arrives (if there then store true p (map_value T (remove_at i rs)) ;; done (RVal (VSize 1)) else done (RVal (VSize 0))) s [] t r ->
               arrives (map_erase kernel_layout natural_order p (V_index v)) s [] t r).
  { intros t r Go. unfold map_erase. eapply arrives_next; [exact (as_map_arrives _ _ _ _ _ H)|].
    cbv beta iota. rewrite Ek, (coerce_int (KU 32) (Z.of_nat v) (index_kind v Fv)).
    eapply arrives_next; [apply (arrives_done E enter open)|]. rewrite (position_stands rs keys v i there 0 Ix St).
    eapply arrives_next; [apply (arrives_done E enter open)|]. cbn [fst snd]. rewrite Nat.add_0_l. unfold map_value in Go. rewrite Ek in Go. exact Go. }
  destruct there.
  - destruct (map_written T rs g s p H Own (remove_at i rs)) as (M & As & _). exists M. split; [exact As|]. apply Eq.
    eapply arrives_next; [exact (store_arrives true s p _ M As)|]. apply (arrives_done E enter open).
  - apply Eq. apply (arrives_done E enter open).
Qed.

(* empty, begin, end, and the places of the rows a range-for goes over. *)
Theorem empty_arrives : forall T rs g s p, map_at T rs g s p ->
  arrives (call_method kernel_layout MEmpty (RLoc p) []) s [] s (Normal (RVal (VBool (Nat.eqb (List.length rs) 0)))).
Proof.
  intros T rs g s p H. unfold call_method, read. eapply arrives_next; [exact (arrives_load s p _ (map_fetch _ _ _ _ _ H) eq_refl)|].
  apply (arrives_done E enter open).
Qed.
Theorem begin_arrives : forall T rs g s p, map_at T rs g s p ->
  arrives (call_method kernel_layout MBegin (RLoc p) []) s [] s (Normal (RVal (VIter (stamped g p) 0))).
Proof.
  intros T rs g s p H. unfold call_method. eapply arrives_next; [exact (arrives_load s p _ (map_fetch _ _ _ _ _ H) eq_refl)|].
  eapply arrives_next; [exact (iterator_arrives _ _ _ _ _ 0 H)|]. apply (arrives_done E enter open).
Qed.
Theorem end_arrives : forall T rs g s p, map_at T rs g s p ->
  arrives (call_method kernel_layout MEnd (RLoc p) []) s [] s (Normal (RVal (VIter (stamped g p) (List.length rs)))).
Proof.
  intros T rs g s p H. unfold call_method. eapply arrives_next; [exact (arrives_load s p _ (map_fetch _ _ _ _ _ H) eq_refl)|].
  eapply arrives_next; [apply (arrives_done E enter open)|].
  eapply arrives_next; [exact (iterator_arrives _ _ _ _ _ _ H)|]. apply (arrives_done E enter open).
Qed.
Theorem elements_arrives : forall T rs g s p, map_at T rs g s p ->
  arrives (elements (RLoc p)) s [] s (Normal (map (row_at (stamped g p)) (seq 0 (List.length rs)))).
Proof.
  intros T rs g s p H. unfold elements. eapply arrives_next; [exact (arrives_load s p _ (map_fetch _ _ _ _ _ H) eq_refl)|].
  pose proof H as H0. destruct (map_current _ _ _ _ _ H) as (c & L & C & Eg).
  apply (arrives_next _ _ (part p (PIdx 0)) _ s s (extend g p (PIdx 0))).
  - intros k K. rewrite <- Eg. apply (goes_part E enter open p (PIdx 0) c k K s [] _ L C). apply goes_here.
  - cbv beta iota delta [map_value]. destruct H0 as (v & _ & V & _).
    replace (version (extend g p (PIdx 0))) with (Some g) by (destruct V as [Ev|Ev]; unfold extend; cbn; rewrite Ev; reflexivity).
    apply (arrives_done E enter open).
Qed.
(* Two iterators of one map are equal where they are at one row. *)
Theorem equality_arrives : forall T rs g s p i j, map_at T rs g s p ->
  arrives (equality (VIter (stamped g p) i) (VIter (stamped g p) j)) s [] s (Normal (Nat.eqb i j)).
Proof.
  intros T rs g s p i j H. pose proof (map_fetch _ _ _ _ _ (map_stamped _ _ _ _ _ H)) as F.
  assert (Pk : arrives (peek (stamped g p)) s [] s (Normal (map_value T rs))).
  { intros k K. refine (goes_step E enter open _ (Action Access) _ _ [] _ (goes_here E enter open _)).
    intros pick. cbn [step perform peek]. rewrite F. reflexivity. }
  unfold equality. eapply arrives_next; [exact Pk|]. eapply arrives_next; [exact Pk|].
  rewrite (NativeCxxFrames.same_place_paths (stamped g p) (stamped g p) eq_refl eq_refl). apply (arrives_done E enter open).
Qed.
(* What an iterator is at. *)
Theorem pointee_arrives : forall T rs g s p i, map_at T rs g s p ->
  arrives (pointee (RVal (VIter (stamped g p) i))) s [] s (Normal (row_at (stamped g p) i)).
Proof.
  intros T rs g s p i H. pose proof (map_stamped _ _ _ _ _ H) as H'. unfold pointee, read.
  eapply arrives_next; [apply (arrives_done E enter open)|].
  eapply arrives_next; [exact (arrives_load s _ _ (map_fetch _ _ _ _ _ H') eq_refl)|]. exact (part_arrives _ _ _ _ _ i H').
Qed.
End Library.

(* ------------------------------------------------------------------------ *)
(* The text and the library. *)

Section Agreement.
Variables E E' : platform.
Variable enter : positive -> list rv -> command.
Variable open : lambda -> list rv -> command.
Local Abbreviation does := (twp E kernel_table).
Local Abbreviation arrives := (NativeUnrTableSearch.arrives E' enter open).

(* The library's program, run from the state s with the map at p, comes to an
   end like the end (h', r) of the text's member with the record ns. *)
Definition agrees (T : instance) (cq gq : nat) (rs : list (value * value)) (s : state) (p : place) (m : prog rv)
    (ns : list note) (h' : hstore) (r : ending hrv) : Prop :=
  exists s' r', arrives m s (wanted ns) s' r' /\ next s' = next (client h') /\ exists t' keys' g',
    natural_table T h' cq gq t' keys' /\ map_at T (rows t') g' s' p /\ left_with T rs (rows t') p s (next s') s' /\
    match r, r' with Normal a, Normal b => handed t' (stamped g' p) a b | Thrown e, Thrown e' => e = e' | _, _ => False end.

Lemma natural_blocks : forall T h h' cq gq t keys, blocks h' = blocks h -> natural_table T h cq gq t keys -> natural_table T h' cq gq t keys.
Proof. intros T h h' cq gq t keys Eb H. unfold natural_table. rewrite Eb. exact H. Qed.
Lemma left_alone : forall T rs p s, left_with T rs rs p s (next s) s.
Proof. intros T rs p [M c]. left. split; reflexivity. Qed.

(* A put, from what each side does. *)
Lemma put_agrees : forall T h cq gq t keys v x found made g s p m ans ns h' r, alike E E' ->
  natural_table T h cq gq t keys -> fits_index v -> map_at T (rows t) g s p -> own_object p -> next s = next (client h) ->
  put_natural E T v x found made h cq gq t keys ns h' r ->
  put_arrives E' enter open T (rows t) g s p keys v x ans m ->
  (forall q i a u, nth_error (cells u) i = Some a -> handed u q (found a) (ans q i false) /\ handed u q (made a) (ans q i true)) ->
  agrees T cq gq (rows t) s p m ns h' r.
Proof.
  intros T h cq gq t keys v x found made g s p m ans ns h' r Al Nt Fv Mp Own Ck (_ & _ & _ & _ & i & Put) Lib Ans.
  destruct Put as [(a & St & At & -> & Ec & Eb & ->)|(St & -> & Ec & Out)]; pose proof (Lib i _ St) as Go; cbv zeta in Go.
  - exists s, (Normal (ans (stamped g p) i false)). split; [exact Go|]. split; [rewrite Ec; exact Ck|].
    exists t, keys, g. split; [exact (natural_blocks _ _ _ _ _ _ _ Eb Nt)|]. split; [exact Mp|]. split; [apply left_alone|].
    exact (proj1 (Ans _ i a t At)).
  - rewrite Al in Go. rewrite Ck in Go. cbn [wanted flat_map NativeUnrBufferMachine.asking app]. destruct (serve E (next (client h)) 0 (row_need T)) as [e|].
    + destruct Out as (-> & Eb). exists (State (memory s) (S (next (client h)))), (Thrown e). split; [exact Go|]. split; [rewrite Ec; reflexivity|].
      exists t, keys, g. split; [exact (natural_blocks _ _ _ _ _ _ _ Eb Nt)|]. split; [exact Mp|]. split; [left; split; reflexivity | reflexivity].
    + destruct Out as (-> & _ & _ & _ & t' & Nt' & Rw & Cl). destruct Go as (M & As & Go).
      exists (State M (S (next (client h)))), (Normal (ans (stamped (S g) p) i true)). split; [exact Go|]. split; [rewrite Ec; reflexivity|].
      exists t', (insert_at i v keys), (S g). split; [exact Nt'|]. rewrite Rw. split.
      * destruct (map_written T (rows t) g s p Mp Own (insert_at i (V_index v, x) (rows t))) as (M' & As' & Mp').
        rewrite As in As'. injection As' as <-. exact (Mp' _).
      * split; [right; exists M; split; [exact As | reflexivity]|].
        assert (At : nth_error (cells t') i = Some (next (blocks h))).
        { rewrite Cl. unfold insert_at. destruct St as (Le & _). destruct Nt as (_ & _ & _ & (Ix & _) & _).
          rewrite (indexed_length t keys Ix) in Le. rewrite nth_error_app2; rewrite length_firstn, Nat.min_l by exact Le; [|apply le_n].
          rewrite Nat.sub_diag. reflexivity. }
        exact (proj2 (Ans _ i _ t' At)).
Qed.
Definition put_answer (q : place) (i : nat) (b : bool) : rv := RVal (VPair (VIter q i) (VBool b)).
Lemma put_handed : forall (q : place) i a u, nth_error (cells u) i = Some a ->
  handed u q (HVal (emplaced (Some (at_cell a)) 0)) (put_answer q i false) /\
  handed u q (HVal (emplaced (Some (at_cell a)) 1)) (put_answer q i true).
Proof. intros q i a u At. split; [exact (HandedPut u q i a false At) | exact (HandedPut u q i a true At)]. Qed.

(* The key of the library's call: the same index in the caller's object. *)
Local Abbreviation key_at s q v := (fetch (memory s) q = Some (V_index v)).
Lemma key_obtained : forall s q v B (f : value -> prog B) rs t r, key_at s q v -> arrives (f (V_index v)) s rs t r ->
  arrives (key <- obtain (RLoc q) ; f key) s rs t r.
Proof. intros s q v B f rs t r F. apply (arrives_next E' enter open _ _ _ _ s s (V_index v)). exact (obtain_plain E' enter open s q _ F eq_refl eq_refl). Qed.
Lemma value_obtained : forall s y B (f : value -> prog B) rs t r, arrives (f y) s rs t r ->
  arrives (w <- obtain (RVal y) ; f w) s rs t r.
Proof. intros s y B f rs t r. apply (arrives_next E' enter open _ _ _ _ s s y). apply (arrives_done E' enter open). Qed.

(* t.emplace(key, y) with a mapped value of the program (linear.cpp and the pair of ranges_). *)
Theorem emplace_value_agrees : forall T h cq gq t keys ks v x g s p q, alike E E' -> natural_table T h cq gq t keys ->
  index_at h ks v -> simple (i_value T) x -> coerce kernel_layout conversion_depth (i_value T) x = Some x ->
  map_at T (rows t) g s p -> own_object p -> next s = next (client h) -> key_at s q v ->
  does (code_137 false T (kernel_ops false T) (Slot (at_cell cq)) (HLoc ks) (HVal x)) h
    (agrees T cq gq (rows t) s p
      (key <- obtain (RLoc q) ; w <- obtain (RVal x) ; map_emplace kernel_layout natural_order p key (done w))).
Proof.
  intros T h cq gq t keys ks v x g s p q Al Nt Ks Sx Cx Mp Own Ck Kq. pose proof Ks as (_ & _ & Fv & _). pose proof Nt as (_ & Ek & _ & (Ix & _) & _).
  eapply twp_mono; [exact (emplace_value E T h cq gq t keys ks v x Nt Ks Sx)|]. intros ns h' r Put.
  refine (put_agrees T h cq gq t keys v x _ _ g s p _ put_answer ns h' r Al Nt Fv Mp Own Ck Put _ put_handed).
  intros i there St. pose proof (emplace_arrives E' enter open T (rows t) keys g s p v x x Mp Own Ek Fv Ix Cx i there St) as Go. cbv zeta in Go |- *.
  assert (Eq : forall rs s' r', arrives (map_emplace kernel_layout natural_order p (V_index v) (done x)) s rs s' r' ->
            arrives (key <- obtain (RLoc q) ; w <- obtain (RVal x) ; map_emplace kernel_layout natural_order p key (done w)) s rs s' r').
  { intros rs s' r' G. apply (key_obtained s q v _ _ _ _ _ Kq). apply (value_obtained s x). exact G. }
  destruct there; [exact (Eq _ _ _ Go)|]. destruct (serve E' (next s) 0 (row_need T)); [exact (Eq _ _ _ Go)|].
  destruct Go as (M & As & Go). exists M. split; [exact As | exact (Eq _ _ _ Go)].
Qed.
(* t.emplace(key, y) with an object of the caller. *)
Theorem emplace_object_agrees : forall T h cq gq t keys ks v vs x g s p q q', alike E E' -> natural_table T h cq gq t keys ->
  index_at h ks v -> simple (i_value T) x -> outer (next (autos h)) vs -> is_seen vs = false -> spot_fetch h vs = Some x ->
  coerce kernel_layout conversion_depth (i_value T) x = Some x ->
  map_at T (rows t) g s p -> own_object p -> next s = next (client h) -> key_at s q v -> fetch (memory s) q' = Some x ->
  does (code_137 false T (kernel_ops false T) (Slot (at_cell cq)) (HLoc ks) (HLoc vs)) h
    (agrees T cq gq (rows t) s p
      (key <- obtain (RLoc q) ; w <- obtain (RLoc q') ; map_emplace kernel_layout natural_order p key (done w))).
Proof.
  intros T h cq gq t keys ks v vs x g s p q q' Al Nt Ks Sx Ov Uv Fvs Cx Mp Own Ck Kq Vq. pose proof Ks as (_ & _ & Fv & _). pose proof Nt as (_ & Ek & _ & (Ix & _) & _).
  eapply twp_mono; [exact (emplace_object E T h cq gq t keys ks v vs x Nt Ks Sx Ov Uv Fvs)|]. intros ns h' r Put.
  refine (put_agrees T h cq gq t keys v x _ _ g s p _ put_answer ns h' r Al Nt Fv Mp Own Ck Put _ put_handed).
  intros i there St. pose proof (emplace_arrives E' enter open T (rows t) keys g s p v x x Mp Own Ek Fv Ix Cx i there St) as Go. cbv zeta in Go |- *.
  assert (Eq : forall rs s' r', arrives (map_emplace kernel_layout natural_order p (V_index v) (done x)) s rs s' r' ->
            arrives (key <- obtain (RLoc q) ; w <- obtain (RLoc q') ; map_emplace kernel_layout natural_order p key (done w)) s rs s' r').
  { intros rs s' r' G. apply (key_obtained s q v _ _ _ _ _ Kq).
    apply (arrives_next E' enter open _ _ _ _ s s x); [|exact G]. exact (obtain_plain E' enter open s q' x Vq (proj1 (proj2 Sx)) (proj1 (proj2 (proj2 Sx)))). }
  destruct there; [exact (Eq _ _ _ Go)|]. destruct (serve E' (next s) 0 (row_need T)); [exact (Eq _ _ _ Go)|].
  destruct Go as (M & As & Go). exists M. split; [exact As | exact (Eq _ _ _ Go)].
Qed.
(* t.try_emplace(key, y). *)
Theorem try_emplace_value_agrees : forall T h cq gq t keys ks v x g s p q, alike E E' -> natural_table T h cq gq t keys ->
  index_at h ks v -> typed (i_value T) x -> coerce kernel_layout conversion_depth (i_value T) x = Some x ->
  map_at T (rows t) g s p -> own_object p -> next s = next (client h) -> key_at s q v ->
  does (code_136 false T (kernel_ops false T) (Slot (at_cell cq)) (HLoc ks) [HVal x]) h
    (agrees T cq gq (rows t) s p
      (key <- obtain (RLoc q) ; w <- obtain (RVal x) ; map_emplace kernel_layout natural_order p key (done w))).
Proof.
  intros T h cq gq t keys ks v x g s p q Al Nt Ks Tx Cx Mp Own Ck Kq. pose proof Ks as (_ & _ & Fv & _). pose proof Nt as (_ & Ek & _ & (Ix & _) & _).
  eapply twp_mono; [exact (try_emplace_value E T h cq gq t keys ks v x Nt Ks Tx)|]. intros ns h' r Put.
  refine (put_agrees T h cq gq t keys v x _ _ g s p _ put_answer ns h' r Al Nt Fv Mp Own Ck Put _ put_handed).
  intros i there St. pose proof (emplace_arrives E' enter open T (rows t) keys g s p v x x Mp Own Ek Fv Ix Cx i there St) as Go. cbv zeta in Go |- *.
  assert (Eq : forall rs s' r', arrives (map_emplace kernel_layout natural_order p (V_index v) (done x)) s rs s' r' ->
            arrives (key <- obtain (RLoc q) ; w <- obtain (RVal x) ; map_emplace kernel_layout natural_order p key (done w)) s rs s' r').
  { intros rs s' r' G. apply (key_obtained s q v _ _ _ _ _ Kq). apply (value_obtained s x). exact G. }
  destruct there; [exact (Eq _ _ _ Go)|]. destruct (serve E' (next s) 0 (row_need T)); [exact (Eq _ _ _ Go)|].
  destruct Go as (M & As & Go). exists M. split; [exact As | exact (Eq _ _ _ Go)].
Qed.
(* t.try_emplace(key, x, y): the mapped value is a pair of the two. *)
Theorem try_emplace_pair_agrees : forall T h cq gq t keys ks v a u x y g s p q, alike E E' -> natural_table T h cq gq t keys ->
  index_at h ks v -> i_value T = RPair a u -> typed a x -> typed u y -> whole x = true ->
  coerce kernel_layout conversion_depth (i_value T) (VInit [x; y]) = Some (VPair x y) ->
  map_at T (rows t) g s p -> own_object p -> next s = next (client h) -> key_at s q v ->
  does (code_136 false T (kernel_ops false T) (Slot (at_cell cq)) (HLoc ks) [HVal x; HVal y]) h
    (agrees T cq gq (rows t) s p
      (key <- obtain (RLoc q) ; w1 <- obtain (RVal x) ; w2 <- obtain (RVal y) ;
       map_emplace kernel_layout natural_order p key (done (VInit [w1; w2])))).
Proof.
  intros T h cq gq t keys ks v a u x y g s p q Al Nt Ks Ev Tx Ty Wx Cx Mp Own Ck Kq. pose proof Ks as (_ & _ & Fv & _).
  pose proof Nt as (_ & Ek & _ & (Ix & _) & _).
  eapply twp_mono; [exact (try_emplace_pair E T h cq gq t keys ks v a u x y Nt Ks Ev Tx Ty Wx)|]. intros ns h' r Put.
  refine (put_agrees T h cq gq t keys v (VPair x y) _ _ g s p _ put_answer ns h' r Al Nt Fv Mp Own Ck Put _ put_handed).
  intros i there St. pose proof (emplace_arrives E' enter open T (rows t) keys g s p v (VPair x y) (VInit [x; y]) Mp Own Ek Fv Ix Cx i there St) as Go.
  cbv zeta in Go |- *.
  assert (Eq : forall rs s' r', arrives (map_emplace kernel_layout natural_order p (V_index v) (done (VInit [x; y]))) s rs s' r' ->
            arrives (key <- obtain (RLoc q) ; w1 <- obtain (RVal x) ; w2 <- obtain (RVal y) ;
                     map_emplace kernel_layout natural_order p key (done (VInit [w1; w2]))) s rs s' r').
  { intros rs s' r' G. apply (key_obtained s q v _ _ _ _ _ Kq). apply (value_obtained s x). apply (value_obtained s y). exact G. }
  destruct there; [exact (Eq _ _ _ Go)|]. destruct (serve E' (next s) 0 (row_need T)); [exact (Eq _ _ _ Go)|].
  destruct Go as (M & As & Go). exists M. split; [exact As | exact (Eq _ _ _ Go)].
Qed.
(* t[key]. *)
Theorem subscript_agrees : forall T h cq gq t keys ks v x g s p q, alike E E' -> natural_table T h cq gq t keys ->
  index_at h ks v -> blank kernel_layout 8 (i_value T) = Some x ->
  map_at T (rows t) g s p -> own_object p -> next s = next (client h) -> key_at s q v ->
  does (code_138 false T (kernel_ops false T) (Slot (at_cell cq)) ks) h
    (agrees T cq gq (rows t) s p (key <- obtain (RLoc q) ; map_subscript kernel_layout natural_order p key)).
Proof.
  intros T h cq gq t keys ks v x g s p q Al Nt Ks Bx Mp Own Ck Kq. pose proof Ks as (_ & _ & Fv & _). pose proof Nt as (_ & Ek & _ & (Ix & _) & _).
  eapply twp_mono; [exact (subscript_blank E T h cq gq t keys ks v x Nt Ks Bx)|]. intros ns h' r Put.
  refine (put_agrees T h cq gq t keys v x _ _ g s p _ (fun q0 i _ => RLoc (member (row_at q0 i) s_second)) ns h' r Al Nt Fv Mp Own Ck Put _
            (fun q0 i a u At => conj (HandedMapped u q0 i a At) (HandedMapped u q0 i a At))).
  intros i there St. pose proof (subscript_arrives E' enter open T (rows t) keys g s p v x Mp Own Ek Fv Ix Bx i there St) as Go. cbv zeta in Go |- *.
  assert (Eq : forall rs s' r', arrives (map_subscript kernel_layout natural_order p (V_index v)) s rs s' r' ->
            arrives (key <- obtain (RLoc q) ; map_subscript kernel_layout natural_order p key) s rs s' r').
  { intros rs s' r' G. exact (key_obtained s q v _ _ _ _ _ Kq G). }
  destruct there; [exact (Eq _ _ _ Go)|]. destruct (serve E' (next s) 0 (row_need T)); [exact (Eq _ _ _ Go)|].
  destruct Go as (M & As & Go). exists M. split; [exact As | exact (Eq _ _ _ Go)].
Qed.
(* t.find(key). *)
Theorem find_agrees : forall T h cq gq t keys ks v g s p q, natural_table T h cq gq t keys -> index_at h ks v ->
  map_at T (rows t) g s p -> next s = next (client h) -> key_at s q v ->
  does (code_135 false T (kernel_ops false T) (Slot (at_cell cq)) ks) h
    (agrees T cq gq (rows t) s p (key <- obtain (RLoc q) ; map_find kernel_layout natural_order p key)).
Proof.
  intros T h cq gq t keys ks v g s p q Nt Ks Mp Ck Kq. pose proof Ks as (_ & _ & Fv & _). pose proof Nt as (_ & Ek & _ & (Ix & _) & _).
  eapply twp_mono; [exact (find_natural E T h cq gq t keys ks v Nt Ks)|]. intros ns h' r (-> & (Ec & Eb & _) & i & f & St & At & ->).
  eexists s, _. split; [exact (key_obtained s q v _ _ _ _ _ Kq (find_arrives E' enter open T (rows t) keys g s p v i _ Mp Ek Fv Ix St))|].
  split; [rewrite Ec; exact Ck|]. exists t, keys, g. split; [exact (natural_blocks _ _ _ _ _ _ _ Eb Nt)|]. split; [exact Mp|].
  split; [apply left_alone|]. cbv beta iota. rewrite rows_cells. destruct f as [a|].
  - rewrite <- (At a eq_refl). apply HandedIterator. apply Nat.lt_le_incl, nth_error_Some. rewrite (At a eq_refl). discriminate.
  - rewrite <- (proj2 (nth_error_None (cells t) (List.length (cells t))) (le_n _)). apply HandedIterator, le_n.
Qed.
(* t.erase(key). *)
Theorem erase_agrees : forall T h cq gq t keys ks v g s p q, natural_table T h cq gq t keys -> index_at h ks v ->
  rows_inert E t -> map_at T (rows t) g s p -> own_object p -> next s = next (client h) -> key_at s q v ->
  does (code_139 false T (kernel_ops false T) (Slot (at_cell cq)) ks) h
    (agrees T cq gq (rows t) s p (key <- obtain (RLoc q) ; map_erase kernel_layout natural_order p key)).
Proof.
  intros T h cq gq t keys ks v g s p q Nt Ks In0 Mp Own Ck Kq. pose proof Ks as (_ & _ & Fv & _). pose proof Nt as (_ & Ek & _ & (Ix & _) & _).
  eapply twp_mono; [exact (erase_natural E T h cq gq t keys ks v Nt Ks In0)|].
  intros ns h' r (-> & Ec & _ & _ & _ & _ & Nx & i & [(St & -> & Eb)|(a & t' & St & At & -> & Nt' & Rw & _)]).
  - pose proof (erase_arrives E' enter open T (rows t) keys g s p v i false Mp Own Ek Fv Ix St) as Go. cbv iota in Go.
    eexists s, _. split; [exact (key_obtained s q v _ _ _ _ _ Kq Go)|]. split; [rewrite Ec; exact Ck|].
    exists t, keys, g. split.
    { apply (natural_blocks T h h' cq gq t keys); [|exact Nt]. destruct (blocks h') as [B' m'], (blocks h) as [B m]. cbn in Eb, Nx. subst. reflexivity. }
    split; [exact Mp|]. split; [apply left_alone | exact (HandedErased t (stamped g p) false)].
  - pose proof (erase_arrives E' enter open T (rows t) keys g s p v i true Mp Own Ek Fv Ix St) as Go. cbv iota in Go.
    destruct Go as (M & As & Go). exists (State M (next s)), (Normal (RVal (VSize 1))).
    split; [exact (key_obtained s q v _ _ _ _ _ Kq Go)|]. split; [cbn [next]; rewrite Ec; exact Ck|].
    exists t', (remove_at i keys), (S g). split; [exact Nt'|]. rewrite Rw. split.
    { destruct (map_written T (rows t) g s p Mp Own (remove_at i (rows t))) as (M' & As' & Mp'). rewrite As in As'. injection As' as <-. exact (Mp' _). }
    split; [right; exists M; split; [exact As | reflexivity] | exact (HandedErased t' (stamped (S g) p) true)].
Qed.

(* ------------------------------------------------------------------------ *)
(* Reading: the same for every table, whatever orders it. The map has a row for
   each node of the tree; what the rows hold is not asked, since the rows of
   values_ differ on the two sides (NativeUnrTableCompared.shown). *)
Definition ranked (T : instance) (t : tree) (g : nat) (s : state) (p : place) : Prop :=
  exists rs, map_at T rs g s p /\ List.length rs = List.length (cells t).
Lemma ranked_rows : forall T t g s p, map_at T (rows t) g s p -> ranked T t g s p.
Proof. intros T t g s p Mp. exists (rows t). split; [exact Mp | apply rows_cells]. Qed.

(* t.empty(). *)
Theorem empty_agrees : forall T h cq gq t g s p, table_in (memory (blocks h)) cq gq t -> ranked T t g s p ->
  does (code_132 false T (kernel_ops false T) (Slot (at_cell cq))) h (fun ns h' r => ns = [] /\ h' = h /\ exists b,
    r = Normal (HVal (VBool b)) /\ arrives (call_method kernel_layout MEmpty (RLoc p) []) s [] s (Normal (RVal (VBool b)))).
Proof.
  intros T h cq gq t g s p (Lq & _) (rs & Mp & El). eapply twp_mono; [exact (empty_does E false T h cq gq t Lq)|].
  intros ns h' r (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|]. eexists. split; [reflexivity|].
  pose proof (empty_arrives E' enter open T rs g s p Mp) as Go.
  replace (Nat.eqb (List.length rs) 0) with (match t with Leaf => true | Branch _ _ _ _ _ _ => false end) in Go; [exact Go|].
  rewrite El. destruct t; [reflexivity|]. cbn [cells]. rewrite length_app. cbn [List.length]. rewrite Nat.add_succ_r. reflexivity.
Qed.
(* t.begin() and t.end(): the ranks 0 and the number of rows. *)
Theorem begin_agrees : forall T h cq gq t g s p, table_in (memory (blocks h)) cq gq t -> ranked T t g s p ->
  does (code_133 false T (kernel_ops false T) (Slot (at_cell cq))) h (fun ns h' r => ns = [] /\ aged h h' /\ exists a b,
    r = Normal a /\ handed t (stamped g p) a b /\ arrives (call_method kernel_layout MBegin (RLoc p) []) s [] s (Normal b)).
Proof.
  intros T [C [A n] [B m] op q] cq gq t g s p (Lq & Nd & _) (rs & Mp & _). eapply twp_mono; [exact (begin_does E false T C A n B m op q cq gq t Lq Nd)|].
  intros ns h' r (-> & Ag & ->). split; [reflexivity|]. split; [exact Ag|]. eexists _, _. split; [reflexivity|].
  split; [|exact (begin_arrives E' enter open T rs g s p Mp)]. rewrite leftmost_first. apply HandedIterator, Nat.le_0_l.
Qed.
Theorem end_agrees : forall T h l t g s p, ranked T t g s p ->
  does (code_134 false T (kernel_ops false T) l) h (fun ns h' r => ns = [] /\ aged h h' /\ exists a b,
    r = Normal a /\ handed t (stamped g p) a b /\ arrives (call_method kernel_layout MEnd (RLoc p) []) s [] s (Normal b)).
Proof.
  intros T [C [A n] B op q] l t g s p (rs & Mp & El). eapply twp_mono; [exact (end_does E false T C A n B op q l)|].
  intros ns h' r (-> & Ag & ->). split; [reflexivity|]. split; [exact Ag|]. eexists _, _. split; [reflexivity|].
  split; [|exact (end_arrives E' enter open T rs g s p Mp)]. rewrite El.
  rewrite <- (proj2 (nth_error_None (cells t) (List.length (cells t))) (le_n _)). apply HandedIterator, le_n.
Qed.
(* i == j, for the iterators of the ranks i and j of one table. *)
Lemma same_rank : forall (cs : list nat) i j, NoDup cs -> i <= List.length cs -> j <= List.length cs ->
  same_node (nth_error cs i) (nth_error cs j) = Nat.eqb i j.
Proof.
  intros cs i j Nd Li Lj. unfold same_node. destruct (nth_error cs i) as [a|] eqn:Ni, (nth_error cs j) as [b|] eqn:Nj.
  - destruct (Nat.eqb_spec a b) as [->|N].
    + symmetry. apply Nat.eqb_eq. apply (proj1 (NoDup_nth_error cs) Nd); [apply nth_error_Some; rewrite Ni; discriminate | rewrite Ni, Nj; reflexivity].
    + symmetry. apply Nat.eqb_neq. intros ->. rewrite Ni in Nj. injection Nj as ->. contradiction N. reflexivity.
  - symmetry. apply Nat.eqb_neq. apply nth_error_None in Nj. assert (i < List.length cs) by (apply nth_error_Some; rewrite Ni; discriminate). lia.
  - symmetry. apply Nat.eqb_neq. apply nth_error_None in Ni. assert (j < List.length cs) by (apply nth_error_Some; rewrite Nj; discriminate). lia.
  - symmetry. apply Nat.eqb_eq. apply nth_error_None in Ni, Nj. lia.
Qed.
Theorem equal_agrees : forall T h cq gq t g s p i j, table_in (memory (blocks h)) cq gq t -> ranked T t g s p ->
  i <= List.length (cells t) -> j <= List.length (cells t) ->
  does (code_126 false T (kernel_ops false T) (HVal (iterator (nth_error (cells t) i))) (HVal (iterator (nth_error (cells t) j)))) h
    (fun ns h' r => ns = [] /\ h' = h /\ r = Normal (HVal (VBool (Nat.eqb i j))) /\
       arrives (equality (VIter (stamped g p) i) (VIter (stamped g p) j)) s [] s (Normal (Nat.eqb i j))).
Proof.
  intros T h cq gq t g s p i j (_ & Nd & Du & _) (rs & Mp & _) Li Lj. inversion Du as [|x xs _ Du']; subst.
  eapply twp_mono; [apply (equal_does E false T h); intros a Ea; apply (nodes_in_cells _ _ _ _ Nd); exact (nth_error_In _ _ Ea)|].
  intros ns h' r (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|]. rewrite (same_rank (cells t) i j Du' Li Lj).
  split; [reflexivity | exact (equality_arrives E' enter open T rs g s p i j Mp)].
Qed.
(* *it, it->, and ++it for the iterator of the rank i, in its object ci. *)
Theorem deref_agrees : forall T h ci gi t g s p i a, nth_error (cells t) i = Some a ->
  lookup ci (memory (blocks h)) = Some (Cell gi (iterator (nth_error (cells t) i))) -> ranked T t g s p ->
  does (code_123 false T (kernel_ops false T) (Slot (at_cell ci))) h (fun ns h' r => ns = [] /\ h' = h /\ exists x e,
    r = Normal x /\ handed t (stamped g p) x (RLoc e) /\ arrives (pointee (RVal (VIter (stamped g p) i))) s [] s (Normal e)) /\
  does (code_124 false T (kernel_ops false T) (Slot (at_cell ci))) h (fun ns h' r => ns = [] /\ h' = h /\
    r = Normal (HVal (VPtr (Some (member (at_cell a) s_row))))).
Proof.
  intros T h ci gi t g s p i a At Li (rs & Mp & _). rewrite At in Li. split; [|exact (arrow_does E false T h ci gi a Li)].
  eapply twp_mono; [exact (deref_does E false T h ci gi a Li)|]. intros ns h' r (-> & -> & ->). split; [reflexivity|]. split; [reflexivity|].
  eexists _, _. split; [reflexivity|]. split; [exact (HandedRow t (stamped g p) i a At) | exact (pointee_arrives E' enter open T rs g s p i Mp)].
Qed.
Theorem next_agrees : forall T h ci gi cq gq t i a, table_in (memory (blocks h)) cq gq t -> nth_error (cells t) i = Some a ->
  lookup ci (memory (blocks h)) = Some (Cell gi (iterator (nth_error (cells t) i))) ->
  does (code_125 false T (kernel_ops false T) (Slot (at_cell ci))) h (fun ns h' r => ns = [] /\
    r = Normal (HLoc (Slot (at_cell ci))) /\ client h' = client h /\ memory (autos h') = memory (autos h) /\
    memory (blocks h') = update ci (Cell gi (iterator (nth_error (cells t) (S i)))) (memory (blocks h)) /\ next (blocks h') = next (blocks h)).
Proof.
  intros T [C [A n] [B m] op q] ci gi cq gq t i a (_ & Nd & Du & _) At Li. inversion Du as [|x xs _ Du']; subst. rewrite At in Li.
  eapply twp_mono; [exact (next_does E false T C A n B m op q ci gi t i a Li Nd Du' At)|].
  intros ns h' r (-> & -> & n' & _ & ->). repeat split.
Qed.
(* A range-for: the library goes over the rows of the map from the first to
   the last, the text from begin() by ++ to end(); the i-th place of either
   is that of the row of rank i. *)
Theorem range_agrees : forall T t g s p, ranked T t g s p -> exists es,
  arrives (elements (RLoc p)) s [] s (Normal es) /\ List.length es = List.length (cells t) /\
  forall i a, nth_error (cells t) i = Some a ->
    exists e, nth_error es i = Some e /\ handed t (stamped g p) (HLoc (Slot (member (at_cell a) s_row))) (RLoc e).
Proof.
  intros T t g s p (rs & Mp & El). eexists. split; [exact (elements_arrives E' enter open T rs g s p Mp)|]. rewrite length_map, length_seq.
  split; [exact El|]. intros i a At. exists (row_at (stamped g p) i). split; [|exact (HandedRow t (stamped g p) i a At)].
  assert (Lt : i < List.length rs) by (rewrite El; apply nth_error_Some; rewrite At; discriminate).
  rewrite nth_error_map, (nth_error_nth' _ 0) by (rewrite length_seq; exact Lt). rewrite seq_nth by exact Lt. reflexivity.
Qed.
End Agreement.

(* ------------------------------------------------------------------------ *)
(* A write of client code through the reference `[]` gave: `mapped_spot a` in
   the text, the mapped value of the row of the same rank in the map. *)
Fixpoint remapped (a : nat) (w : value) (t : tree) : tree :=
  match t with
  | Leaf => Leaf
  | Branch l b k v h r => if Nat.eqb a b then Branch l b k w h r else Branch (remapped a w l) b k v h (remapped a w r)
  end.
Definition row_set (i : nat) (w : value) (rs : list (value * value)) : list (value * value) :=
  match nth_error rs i with Some (k, _) => firstn i rs ++ (k, w) :: skipn (S i) rs | None => rs end.
Lemma remapped_cells : forall a w t, cells (remapped a w t) = cells t.
Proof.
  intros a w t. induction t as [|l IHl b k v h r IHr]; [reflexivity|]. cbn [remapped]. destruct (Nat.eqb a b); [reflexivity|].
  cbn [cells]. rewrite IHl, IHr. reflexivity.
Qed.
Lemma remapped_out : forall a w t, ~ In a (cells t) -> remapped a w t = t.
Proof.
  intros a w t. induction t as [|l IHl b k v h r IHr]; intros Out; [reflexivity|]. cbn [remapped cells] in *.
  destruct (Nat.eqb_spec a b) as [->|N]; [contradiction Out; apply in_or_app; right; left; reflexivity|].
  rewrite IHl, IHr; [reflexivity | |]; intros I; apply Out; apply in_or_app; [right; right | left]; exact I.
Qed.
Lemma remapped_owner : forall a w t, owner_of (remapped a w t) = owner_of t.
Proof. intros a w [|l b k v h r]; [reflexivity|]. cbn [remapped]. destruct (Nat.eqb a b); reflexivity. Qed.
Lemma remapped_depth : forall a w t, depth (remapped a w t) = depth t.
Proof. intros a w [|l b k v h r]; [reflexivity|]. cbn [remapped]. destruct (Nat.eqb a b); reflexivity. Qed.
Lemma remapped_heights : forall a w t, heights_ok t -> heights_ok (remapped a w t).
Proof.
  intros a w t. induction t as [|l IHl b k v h r IHr]; intros H; [exact H|]. cbn [remapped]. destruct (Nat.eqb a b); [exact H|].
  destruct H as (Hl & Hr & ->). split; [exact (IHl Hl)|]. split; [exact (IHr Hr)|]. unfold refreshed. rewrite !remapped_depth. reflexivity.
Qed.
Lemma remapped_height : forall a w t, tree_height (tshape (remapped a w t)) = tree_height (tshape t).
Proof.
  intros a w t. induction t as [|l IHl b k v h r IHr]; [reflexivity|]. cbn [remapped]. destruct (Nat.eqb a b); [reflexivity|].
  cbn. rewrite IHl, IHr. reflexivity.
Qed.
Lemma remapped_balanced : forall a w t, avl_balanced (tshape t) -> avl_balanced (tshape (remapped a w t)).
Proof.
  intros a w t. induction t as [|l IHl b k v h r IHr]; intros H; [exact H|]. cbn [remapped]. destruct (Nat.eqb a b); [exact H|].
  destruct H as (Hl & Hr & Ga). split; [exact (IHl Hl)|]. split; [exact (IHr Hr)|]. unfold height_gap in *. rewrite !remapped_height. exact Ga.
Qed.
Lemma remapped_rows : forall a w t i, NoDup (cells t) -> nth_error (cells t) i = Some a ->
  rows (remapped a w t) = row_set i w (rows t).
Proof.
  intros a w t. induction t as [|l IHl b k v h r IHr]; intros i Nd At; [destruct i; discriminate At|].
  cbn [cells rows remapped] in *. pose proof (rows_cells l) as El. unfold row_set.
  destruct (Nat.lt_trichotomy i (List.length (cells l))) as [Lt|[Eq|Gt]].
  - rewrite nth_error_app1 in At by exact Lt. assert (In a (cells l)) as Ia by exact (nth_error_In _ _ At).
    destruct (Nat.eqb_spec a b) as [->|N].
    { exfalso. apply (NoDup_remove_2 _ _ _ Nd). apply in_or_app. left. exact Ia. }
    assert (Ndl : NoDup (cells l)) by exact (NoDup_app_remove_r _ _ Nd).
    assert (Er : remapped a w r = r) by (apply remapped_out; intros Ir; exact (nodup_apart _ _ a Nd Ia (or_intror Ir))).
    cbn [rows]. rewrite Er, (IHl i Ndl At). unfold row_set. rewrite nth_error_app1 by lia.
    destruct (nth_error (rows l) i) as [[k0 v0]|] eqn:Nr; [|apply nth_error_None in Nr; lia].
    rewrite firstn_app, skipn_app. replace (i - List.length (rows l)) with 0 by lia. replace (S i - List.length (rows l)) with 0 by lia.
    cbn [firstn skipn]. rewrite app_nil_r, <- app_assoc. reflexivity.
  - subst i. rewrite nth_error_app2, Nat.sub_diag in At by lia. injection At as <-. rewrite Nat.eqb_refl. cbn [rows].
    rewrite <- El. rewrite nth_error_app2, Nat.sub_diag by lia. cbn [nth_error].
    rewrite firstn_app, Nat.sub_diag, firstn_all, skipn_app, skipn_all2 by lia. replace (S (List.length (rows l)) - List.length (rows l)) with 1 by lia.
    cbn [firstn skipn]. rewrite app_nil_r. reflexivity.
  - rewrite nth_error_app2 in At by lia. destruct (i - List.length (cells l)) as [|j] eqn:Ej; [lia|]. cbn [nth_error] in At.
    assert (In a (cells r)) as Ia by exact (nth_error_In _ _ At).
    destruct (Nat.eqb_spec a b) as [->|N].
    { exfalso. apply (NoDup_remove_2 _ _ _ Nd). apply in_or_app. right. exact Ia. }
    assert (Ndr : NoDup (cells r)) by exact (proj2 (proj1 (NoDup_cons_iff _ _) (NoDup_app_remove_l _ _ Nd))).
    assert (El' : remapped a w l = l) by (apply remapped_out; intros Il; exact (nodup_apart _ _ a Nd Il (or_intror Ia))).
    cbn [rows]. rewrite El', (IHr j Ndr At). unfold row_set. rewrite nth_error_app2 by lia. rewrite El, Ej. cbn [nth_error].
    assert (Lj : j < List.length (cells r)) by (apply nth_error_Some; rewrite At; discriminate). rewrite <- rows_cells in Lj.
    destruct (nth_error (rows r) j) as [[k0 v0]|] eqn:Nr; [|apply nth_error_None in Nr; lia].
    rewrite firstn_app, skipn_app, El, Ej. replace (S i - List.length (cells l)) with (S (S j)) by lia.
    rewrite (firstn_all2 (rows l)) by lia. rewrite (skipn_all2 (rows l)) by lia. cbn [firstn skipn app]. rewrite <- app_assoc. reflexivity.
Qed.
Lemma remapped_nodes : forall M w a t p, nodes_in M p t -> NoDup (cells t) -> In a (cells t) -> exists g k v l r par h,
  lookup a M = Some (Cell g (node k v l r par h)) /\ nodes_in (update a (Cell g (node k w l r par h)) M) p (remapped a w t).
Proof.
  intros M w a t. induction t as [|l IHl b k v h r IHr]; intros p N Nd Ia; [contradiction|].
  cbn [cells nodes_in remapped] in *. destruct N as ((gb & Lb) & Nl & Nr). pose proof (NoDup_remove_2 _ _ _ Nd) as Nb.
  assert (Fr : forall x u q, ~ In a (cells u) -> nodes_in M q u -> nodes_in (update a x M) q u).
  { intros x u q Out Nu. eapply nodes_in_frame; [|exact Nu]. intros c Ic. apply lookup_update_other. intros ->. exact (Out Ic). }
  apply in_app_or in Ia. destruct Ia as [Ia|[->|Ia]].
  - destruct (Nat.eqb_spec a b) as [->|N0]; [contradiction Nb; apply in_or_app; left; exact Ia|].
    assert (Out : ~ In a (cells r)) by (intros Ir; exact (nodup_apart _ _ a Nd Ia (or_intror Ir))).
    destruct (IHl (Some b) Nl (NoDup_app_remove_r _ _ Nd) Ia) as (g & k0 & v0 & l0 & r0 & par & h0 & La & Nl'). exists g, k0, v0, l0, r0, par, h0.
    split; [exact La|]. cbn [nodes_in]. split.
    + exists gb. rewrite lookup_update_other by (intros E; exact (N0 (eq_sym E))). unfold node. rewrite !remapped_owner. exact Lb.
    + split; [exact Nl'|]. rewrite (remapped_out a w r Out). exact (Fr _ r _ Out Nr).
  - rewrite Nat.eqb_refl. exists gb, k, v, l, r, p, h. split; [exact Lb|]. cbn [nodes_in]. split.
    + exists gb. exact (lookup_update_same _ _ _ _ Lb).
    + split; apply Fr; try assumption; intros I; apply Nb; apply in_or_app; [left | right]; exact I.
  - destruct (Nat.eqb_spec a b) as [->|N0]; [contradiction Nb; apply in_or_app; right; exact Ia|].
    assert (Out : ~ In a (cells l)) by (intros Il; exact (nodup_apart _ _ a Nd Il (or_intror Ia))).
    destruct (IHr (Some b) Nr (proj2 (proj1 (NoDup_cons_iff _ _) (NoDup_app_remove_l _ _ Nd))) Ia) as (g & k0 & v0 & l0 & r0 & par & h0 & La & Nr').
    exists g, k0, v0, l0, r0, par, h0. split; [exact La|]. cbn [nodes_in]. split.
    + exists gb. rewrite lookup_update_other by (intros E; exact (N0 (eq_sym E))). unfold node. rewrite !remapped_owner. exact Lb.
    + split; [|exact Nr']. rewrite (remapped_out a w l Out). exact (Fr _ l _ Out Nl).
Qed.
Lemma list_set_at : forall A (l : list A) i x a, nth_error l i = Some x -> list_set i a l = Some (firstn i l ++ a :: skipn (S i) l).
Proof.
  intros A l. induction l as [|y l IH]; intros [|i] x a H; try discriminate H; [reflexivity|]. cbn [nth_error list_set firstn skipn app] in *.
  rewrite (IH i x a H). reflexivity.
Qed.
Lemma row_set_keys : forall i w rs, map fst (row_set i w rs) = map fst rs.
Proof.
  intros i w rs. unfold row_set. destruct (nth_error rs i) as [[k v]|] eqn:Nr; [|reflexivity]. rewrite map_app. cbn [map fst].
  rewrite <- (firstn_skipn i rs) at 3. rewrite map_app. f_equal.
  assert (Es : skipn i rs = (k, v) :: skipn (S i) rs).
  { clear - Nr. revert i Nr. induction rs as [|r rs IH]; intros [|i] Nr; try discriminate Nr; [injection Nr as ->; reflexivity|]. exact (IH i Nr). }
  rewrite Es. reflexivity.
Qed.
Theorem mapped_write_agrees : forall T h cq gq t keys g s p i a w, natural_table T h cq gq t keys ->
  map_at T (rows t) g s p -> own_object p -> nth_error (cells t) i = Some a -> exists h' M,
    spot_assign false h (mapped_spot a) w = Some h' /\ client h' = client h /\ autos h' = autos h /\
    natural_table T h' cq gq (remapped a w t) keys /\ cells (remapped a w t) = cells t /\
    assign false (memory s) (member (row_at (stamped g p) i) s_second) w = Some M /\
    map_at T (rows (remapped a w t)) g (State M (next s)) p.
Proof.
  intros T [C A [B m] op q] cq gq t keys g s p i a w (Or & Ek & (Lq & Nd & Du & Hh & Av) & (Ix & St & Fit) & Bl) Mp Own At.
  cbn [blocks memory next] in *. inversion Du as [|x xs Nq Du']; subst. pose proof (nth_error_In _ _ At) as Ia.
  destruct (remapped_nodes B w a t None Nd Du' Ia) as (ga & k & v & l & r & par & hh & La & Nd').
  assert (Ne : cq <> a) by (intros ->; exact (Nq Ia)).
  destruct (nodes_row B None t i a Nd At) as (k1 & v1 & Nr & Fa).
  exists (HStore C A (State (update a (Cell ga (node k w l r par hh)) B) m) op q).
  destruct Mp as (v0 & L & _ & G). destruct Own as [V F].
  assert (Ps : path_set [PRow i; PField s_second] w (map_value T (rows t)) = Some (map_value T (row_set i w (rows t)))).
  { unfold row_set. rewrite Nr. cbn [path_set step_get map_value]. rewrite Nr. cbn [option_map fst snd]. cbn.
    rewrite (list_set_at _ _ i _ (k1, w) Nr). reflexivity. }
  destruct (members_written w [PRow i; PField s_second] _ _ v0 _ F G Ps) as (v0' & Ps' & Pg).
  exists (update (root p) (Cell g v0') (memory s)). split.
  { unfold mapped_spot. cbn [spot_assign blocks memory next client autos operation asked]. unfold assign. cbn. rewrite La. reflexivity. }
  split; [reflexivity|]. split; [reflexivity|]. split.
  { split; [exact Or|]. split; [exact Ek|]. split; [|split].
    - cbn [blocks memory]. unfold table_in, table_object. rewrite remapped_owner, remapped_cells, lookup_update_other by exact Ne.
      split; [exact Lq|]. split; [exact Nd'|]. split; [exact Du|]. split; [exact (remapped_heights a w t Hh) | exact (remapped_balanced a w t Av)].
    - split; [|split; assumption]. unfold indexed in *. rewrite (remapped_rows a w t i Du' At), row_set_keys. exact Ix.
    - cbn [blocks memory next]. intros b c Lb. destruct (Nat.eq_dec b a) as [->|Nb]; [exact (Bl _ _ La)|].
      rewrite lookup_update_other in Lb by exact Nb. exact (Bl _ _ Lb). }
  split; [apply remapped_cells|]. split.
  { unfold assign, current, row_at, stamped, member. cbn [root version NativeCxxValue.path]. rewrite L. cbn [generation contents]. rewrite Nat.eqb_refl, <- app_assoc.
    cbn [app]. rewrite Ps'. reflexivity. }
  exists v0'. split; [exact (lookup_update_same _ _ _ _ L)|]. split; [left; exact V|]. rewrite (remapped_rows a w t i Du' At). exact Pg.
Qed.

(* The mapped values of these tables, as the library's conversions take them. *)
Lemma wide_coerces : forall z, fits_wide z -> coerce kernel_layout conversion_depth (RInt (KI 128)) (V_wide z) = Some (V_wide z).
Proof. intros z Fz. exact (coerce_int (KI 128) z (proj2 (NativeKernelLinear.wide_in_kind z) Fz)). Qed.
Lemma range_coerces : forall a b, coerce kernel_layout conversion_depth (RPair (RInt (KI 128)) (RInt (KI 128))) (VPair (V_wide a) (V_wide b))
  = Some (VPair (V_wide a) (V_wide b)).
Proof. intros a b. reflexivity. Qed.
Lemma bounds_coerce : forall a b, fits_wide a -> fits_wide b ->
  coerce kernel_layout conversion_depth (RPair (RInt (KI 128)) (RInt (KI 128))) (VInit [V_wide a; V_wide b]) = Some (VPair (V_wide a) (V_wide b)).
Proof.
  intros a b Fa Fb. pose proof (proj2 (NativeKernelLinear.wide_in_kind a) Fa) as Ka. pose proof (proj2 (NativeKernelLinear.wide_in_kind b) Fb) as Kb.
  change (Some (VPair (VInt (KI 128) (convert (KI 128) a)) (VInt (KI 128) (convert (KI 128) b))) = Some (VPair (V_wide a) (V_wide b))).
  rewrite (convert_in_kind _ _ Ka), (convert_in_kind _ _ Kb). reflexivity.
Qed.
