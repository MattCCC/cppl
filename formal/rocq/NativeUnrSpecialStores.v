(* Writes to objects of a store, as functions on it, and how two of them and
   the end of a row of cells pass each other.

   A program of NativeUnrSpecialLibrary moves an object member by member, and
   its contract speaks of the whole object: `put_at l w h h'`. `putting n l w h`
   is that write as a function (n is what it adds to the version of the cell),
   and the lemmas here say that a write to a part is a write of the whole
   (`putting_part`), that the second of two writes to one place is what counts
   (`putting_again`), and that writes to two places that are not in each other,
   the end of cells no write touches, and the names that automatic objects use
   up can be taken in either order (`putting_swap`, `putting_without`,
   `putting_later`). `distinct` says of two places what NativeUnrSpecialGoals.
   apart says by its effect; for two objects that are there it follows
   (`apart_distinct`). *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxLogic
  NativeCxxHeap NativeCxxHeapLogic NativeKernelSlotReplacement NativeKernelSelectorReplacement
  NativeKernelPathReplacement NativeKernelPathOrder NativeKernelProjectionApart NativeKernelSelectorExchange
  NativeKernelWritableProjection NativeKernelPathExchange
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine.
From CppL Require Import NativeUnrTableLibrary NativeUnrTableLogic NativeUnrTableNames NativeUnrTableTree.
From CppL Require Import NativeUnrSpecialLibrary NativeUnrSpecialSource NativeUnrSpecialGoals.
Import ListNotations.
Local Open Scope list_scope.
Local Abbreviation path := NativeCxxValue.path.

(* ------------------------------------------------------------------------ *)
(* A write inside a value. *)
Lemma path_set_last : forall p st u x v, path_get p x = Some v -> step_get st v <> None ->
  path_set (p ++ [st]) u x = match step_set st u v with Some w => path_set p w x | None => None end.
Proof.
  induction p as [|a p IH]; intros st u x v G S.
  - injection G as ->. cbn [app path_set]. destruct (step_get st v); [|contradiction]. destruct (step_set st u v); reflexivity.
  - cbn [path_get] in G. cbn [app path_set]. destruct (step_get a x) as [y|]; [|discriminate].
    rewrite (IH st u y v G S). destruct (step_set st u v); reflexivity.
Qed.
Lemma path_get_last : forall p st x v, path_get p x = Some v -> path_get (p ++ [st]) x = step_get st v.
Proof. intros p st x v G. rewrite path_get_app, G. cbn [path_get]. destruct (step_get st v); reflexivity. Qed.
Lemma path_set_again : forall p u w x y, path_set p u x = Some y -> path_set p w y = path_set p w x.
Proof.
  induction p as [|a p IH]; intros u w x y S; [reflexivity|].
  apply path_write_parts in S as (x1 & y1 & G & S & W). destruct p as [|b p].
  - injection S as <-. cbn [path_set]. rewrite (selector_readback _ _ _ _ W), G. exact (selector_overwrite _ _ _ _ W w).
  - assert (Ne : b :: p <> []) by discriminate.
    change (match step_get a y with Some v => match path_set (b :: p) w v with Some v' => step_set a v' y | None => None end
            | None => None end =
            match step_get a x with Some v => match path_set (b :: p) w v with Some v' => step_set a v' x | None => None end
            | None => None end).
    rewrite (written_child _ _ _ _ _ _ _ Ne G S W), G, (IH _ w _ _ S).
    destruct (path_set (b :: p) w x1) as [v|]; [|reflexivity]. exact (selector_overwrite _ _ _ _ W v).
Qed.

(* A value that can take the place of another: an object of the same class with
   the same members. Only the entry of a map, a pair, asks for it. *)
Definition fits (o u : value) : Prop :=
  match o with VObj c olds => exists news, u = VObj c news /\ map fst news = map fst olds | _ => True end.
Lemma fits_row : forall i v o u, step_get (PRow i) v = Some o -> fits o u -> exists a b, u = VPair a b.
Proof.
  intros i v o u G F. apply selector_row_shape in G as (a & b & ->). destruct F as (news & -> & N).
  destruct news as [|[f x] [|[g y] [|z zs]]]; try discriminate N. injection N as -> ->. exists x, y. reflexivity.
Qed.
Lemma settable : forall p x o u, path_get p x = Some o -> fits o u ->
  exists y, path_set p u x = Some y /\ path_get p y = Some u.
Proof.
  intros p x o u G F. assert (W : path_payload p u /\ path_written p u = u).
  { destruct p as [|st p _] using rev_ind; [split; [exact I | reflexivity]|].
    destruct (path_get p x) as [v|] eqn:G1; [|rewrite path_get_app, G1 in G; discriminate].
    rewrite (path_get_last _ _ _ _ G1) in G. rewrite leaf_written.
    assert (R : forall i, st = PRow i -> exists a b, u = VPair a b) by (intros i ->; exact (fits_row _ _ _ _ G F)). split.
    - clear G1. induction p as [|a p IH]; [|destruct p; exact IH]. cbn [app path_payload]. intros i E.
      destruct (R i E) as (a & b & ->). eexists _, _, _, _, _. reflexivity.
    - destruct st; try reflexivity. destruct (R i eq_refl) as (a & b & ->). reflexivity. }
  destruct W as [W1 W2]. destruct (path_payload_sufficient _ _ _ _ G W1) as [y S]. exists y. split; [exact S|].
  rewrite (path_readback _ _ _ _ S), W2. reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* A write in a heap that adds n to the version of the cell. *)
Definition rewritten (n : nat) (p : place) (u : value) (M : heap) : option heap :=
  match lookup (root p) M with
  | Some c => if current p c then
      match path_set (path p) u (contents c) with
      | Some v => Some (update (root p) (Cell (n + generation c) v) M) | None => None end
      else None
  | None => None
  end.
Lemma assign_rewritten : forall (b : bool) M p u, assign b M p u = rewritten (if b then 1 else 0) p u M.
Proof.
  intros b M p u. unfold assign, rewritten. destruct (lookup (root p) M) as [c|]; [|reflexivity].
  destruct (current p c); [|reflexivity]. destruct (path_set (path p) u (contents c)); [|reflexivity]. destruct b; reflexivity.
Qed.
Lemma rewritten_inv : forall n p u M M', rewritten n p u M = Some M' -> version p = None ->
  exists g x y, lookup (root p) M = Some (Cell g x) /\ path_set (path p) u x = Some y /\
    M' = update (root p) (Cell (n + g) y) M.
Proof.
  intros n p u M M' R V. unfold rewritten in R. destruct (lookup (root p) M) as [[g x]|]; [|discriminate].
  unfold current in R. rewrite V in R. cbn [contents generation] in R.
  destruct (path_set (path p) u x) as [y|] eqn:S; [|discriminate]. injection R as <-. exists g, x, y. auto.
Qed.
Lemma rewritten_intro : forall n p u M g x y, lookup (root p) M = Some (Cell g x) -> version p = None ->
  path_set (path p) u x = Some y -> rewritten n p u M = Some (update (root p) (Cell (n + g) y) M).
Proof. intros n p u M g x y L V S. unfold rewritten, current. rewrite L, V. cbn [contents generation]. rewrite S. reflexivity. Qed.
Lemma fetch_open : forall M p g x, lookup (root p) M = Some (Cell g x) -> version p = None -> fetch M p = path_get (path p) x.
Proof. intros M p g x L V. unfold fetch, current. rewrite L, V. reflexivity. Qed.
Lemma fetch_inv : forall M p v, fetch M p = Some v -> version p = None ->
  exists g x, lookup (root p) M = Some (Cell g x) /\ path_get (path p) x = Some v.
Proof.
  intros M p v F V. destruct (lookup (root p) M) as [[g x]|] eqn:L; [|unfold fetch in F; rewrite L in F; discriminate].
  exists g, x. split; [reflexivity|]. rewrite (fetch_open _ _ _ _ L V) in F. exact F.
Qed.
Lemma rewritten_names : forall n p u M M', rewritten n p u M = Some M' -> map fst M' = map fst M.
Proof.
  intros n p u M M' R. unfold rewritten in R. destruct (lookup (root p) M) as [c|]; [|discriminate].
  destruct (current p c); [|discriminate]. destruct (path_set (path p) u (contents c)) as [v|]; [|discriminate].
  injection R as <-. generalize (Cell (n + generation c) v). intros d. clear c.
  induction M as [|[b e] M IH]; [reflexivity|]. cbn [update]. destruct (Nat.eqb (root p) b); cbn [map fst];
    [reflexivity | rewrite IH; reflexivity].
Qed.
Lemma rewritten_some : forall n p u o M, fetch M p = Some o -> version p = None -> fits o u ->
  exists M', rewritten n p u M = Some M' /\ fetch M' p = Some u.
Proof.
  intros n p u o M F V Ft. destruct (fetch_inv _ _ _ F V) as (g & x & L & G). destruct (settable _ _ _ _ G Ft) as (y & S & G').
  eexists. split; [exact (rewritten_intro n _ _ _ _ _ _ L V S)|].
  rewrite (fetch_open _ _ (n + g) y (lookup_update_same _ _ _ _ L) V). exact G'.
Qed.
Lemma rewritten_fetch : forall n p u o M M', rewritten n p u M = Some M' -> fetch M p = Some o -> version p = None ->
  fits o u -> fetch M' p = Some u.
Proof.
  intros n p u o M M' R F V Ft. destruct (rewritten_some n _ _ _ _ F V Ft) as (M1 & R1 & F1). congruence.
Qed.
Lemma rewritten_again : forall n m p u w M M1, version p = None -> rewritten n p u M = Some M1 ->
  rewritten m p w M1 = rewritten (m + n) p w M.
Proof.
  intros n m p u w M M1 V R. destruct (rewritten_inv _ _ _ _ _ R V) as (g & x & y & L & S & ->).
  unfold rewritten at 1. rewrite (lookup_update_same _ _ _ _ L). unfold current at 1. rewrite V. cbn [contents generation].
  rewrite (path_set_again _ _ w _ _ S). unfold rewritten, current. rewrite L, V. cbn [contents generation].
  destruct (path_set (path p) w x) as [z|]; [|reflexivity]. rewrite update_update, Nat.add_assoc. reflexivity.
Qed.
Definition part_place (p : place) (st : step) : place := Place (root p) (version p) (path p ++ [st]).
Lemma rewritten_part : forall n p st u v M, fetch M p = Some v -> version p = None -> step_get st v <> None ->
  rewritten n (part_place p st) u M = match step_set st u v with Some w => rewritten n p w M | None => None end.
Proof.
  intros n p st u v M F V S. destruct (fetch_inv _ _ _ F V) as (g & x & L & G).
  unfold rewritten, current, part_place. cbn [root version path]. rewrite L, V. cbn [contents generation].
  rewrite (path_set_last _ _ _ _ _ G S). destruct (step_set st u v); reflexivity.
Qed.
Lemma fetch_part : forall M p st v, fetch M p = Some v -> version p = None -> fetch M (part_place p st) = step_get st v.
Proof.
  intros M p st v F V. destruct (fetch_inv _ _ _ F V) as (g & x & L & G).
  rewrite (fetch_open M (part_place p st) g x L V). exact (path_get_last _ _ _ _ G).
Qed.

(* Two places of one heap that are not in each other. *)
Definition beside (p q : place) : Prop := root p <> root q \/ divergent (path p) (path q) = true.
Lemma beside_sym : forall p q, beside p q -> beside q p.
Proof. intros p q [H|H]; [left; auto | right; rewrite divergent_symmetry; exact H]. Qed.
Lemma beside_part : forall p q a b, beside p q -> beside (part_place p a) (part_place q b).
Proof. intros p q a b [H|H]; [left; exact H | right; apply divergent_extension; exact H]. Qed.
Lemma rewritten_other : forall n p q u M M', rewritten n p u M = Some M' -> version p = None -> version q = None ->
  beside p q -> fetch M' q = fetch M q.
Proof.
  intros n p q u M M' R V W B. destruct (rewritten_inv _ _ _ _ _ R V) as (g & x & y & L & S & ->).
  unfold fetch. destruct (Nat.eq_dec (root q) (root p)) as [E|Ne].
  - rewrite E, (lookup_update_same _ _ _ _ L), L. unfold current. rewrite W. cbn [contents].
    destruct B as [B|B]; [congruence|]. exact (path_write_frame _ _ _ _ S _ B).
  - rewrite (lookup_update_other _ _ _ _ Ne). reflexivity.
Qed.
Lemma rewritten_swap : forall n m p q u w M M1 M2, version p = None -> version q = None -> beside p q ->
  rewritten n p u M = Some M1 -> rewritten m q w M1 = Some M2 ->
  exists M1', rewritten m q w M = Some M1' /\ rewritten n p u M1' = Some M2.
Proof.
  intros n m p q u w M M1 M2 V W B R1 R2.
  destruct (rewritten_inv _ _ _ _ _ R1 V) as (g & x & y & L & S & ->).
  destruct (rewritten_inv _ _ _ _ _ R2 W) as (g' & x' & y' & L' & S' & ->).
  destruct (Nat.eq_dec (root q) (root p)) as [E|Ne].
  - rewrite E in L'. rewrite (lookup_update_same _ _ _ _ L) in L'. injection L' as <- <-.
    destruct B as [B|B]; [congruence|]. destruct (path_exchange _ _ _ _ _ _ _ B S S') as (z & Sz & Sy).
    exists (update (root q) (Cell (m + g) z) M). split; [apply (rewritten_intro m q w M g x z); [rewrite E; exact L | exact W | exact Sz]|].
    rewrite E. rewrite (rewritten_intro n p u _ (m + g) z y'); [| exact (lookup_update_same _ _ _ _ L) | exact V | exact Sy].
    rewrite !update_update. do 3 f_equal. lia.
  - rewrite (lookup_update_other _ _ _ _ Ne) in L'.
    exists (update (root q) (Cell (m + g') y') M). split; [exact (rewritten_intro m q w M g' x' y' L' W S')|].
    rewrite (rewritten_intro n p u _ g x y); [| rewrite lookup_update_other by auto; exact L | exact V | exact S].
    rewrite update_swap by auto. reflexivity.
Qed.

(* The heap without some cells. *)
Definition cleared (X : list nat) (M : heap) : heap := filter (fun c => negb (existsb (Nat.eqb (fst c)) X)) M.
Lemma in_cells : forall a X, existsb (Nat.eqb a) X = true <-> In a X.
Proof.
  intros a X. rewrite existsb_exists. split; [intros (b & I0 & E); apply Nat.eqb_eq in E; subst; exact I0|].
  intros I0. exists a. split; [exact I0 | apply Nat.eqb_refl].
Qed.
Lemma lookup_cleared : forall a X M, ~ In a X -> lookup a (cleared X M) = lookup a M.
Proof.
  intros a X M N. induction M as [|[b c] M IH]; [reflexivity|]. cbn [cleared filter fst lookup].
  destruct (existsb (Nat.eqb b) X) eqn:E; cbn [negb].
  - apply in_cells in E. destruct (Nat.eqb_spec a b) as [->|_]; [contradiction | exact IH].
  - cbn [lookup]. destruct (Nat.eqb a b); [reflexivity | exact IH].
Qed.
Lemma lookup_cleared_in : forall a X M, In a X -> lookup a (cleared X M) = None.
Proof.
  intros a X M I0. induction M as [|[b c] M IH]; [reflexivity|]. cbn [cleared filter fst].
  destruct (existsb (Nat.eqb b) X) eqn:E; cbn [negb]; [exact IH|]. cbn [lookup].
  destruct (Nat.eqb_spec a b) as [->|_]; [|exact IH]. apply in_cells in I0. congruence.
Qed.
Lemma update_cleared : forall a c X M, ~ In a X -> update a c (cleared X M) = cleared X (update a c M).
Proof.
  intros a c X M N. induction M as [|[b d] M IH]; [reflexivity|]. cbn [cleared filter fst update].
  destruct (Nat.eqb_spec a b) as [->|Ne].
  - cbn [filter fst]. destruct (existsb (Nat.eqb b) X) eqn:E; [apply in_cells in E; contradiction|].
    cbn [negb update]. rewrite Nat.eqb_refl. reflexivity.
  - cbn [filter fst]. destruct (existsb (Nat.eqb b) X) eqn:E; cbn [negb]; [exact IH|]. cbn [update].
    destruct (Nat.eqb_spec a b) as [->|_]; [contradiction|]. f_equal. exact IH.
Qed.
Lemma cleared_app : forall X Y M, cleared Y (cleared X M) = cleared (X ++ Y) M.
Proof.
  intros X Y M. induction M as [|[b c] M IH]; [reflexivity|]. cbn [cleared filter fst]. rewrite existsb_app.
  destruct (existsb (Nat.eqb b) X); cbn [negb orb]; [exact IH|]. cbn [filter fst].
  destruct (existsb (Nat.eqb b) Y); cbn [negb]; [exact IH | f_equal; exact IH].
Qed.
Lemma cleared_same : forall X Y M, (forall a, In a X <-> In a Y) -> cleared X M = cleared Y M.
Proof.
  intros X Y M S. unfold cleared. induction M as [|[b c] M IH]; [reflexivity|]. cbn [filter fst].
  replace (existsb (Nat.eqb b) X) with (existsb (Nat.eqb b) Y); [destruct (existsb (Nat.eqb b) Y); cbn [negb]; [exact IH | f_equal; exact IH]|].
  apply Bool.eq_true_iff_eq. rewrite !in_cells. symmetry. apply S.
Qed.
Lemma cleared_none : forall X M, (forall a, In a X -> lookup a M = None) -> cleared X M = M.
Proof.
  intros X M. induction M as [|[b c] M IH]; intros N; [reflexivity|]. cbn [cleared filter fst].
  destruct (existsb (Nat.eqb b) X) eqn:E.
  - apply in_cells in E. specialize (N b E). cbn [lookup] in N. rewrite Nat.eqb_refl in N. discriminate.
  - cbn [negb]. f_equal. apply IH. intros a I0. specialize (N a I0). cbn [lookup] in N.
    destruct (Nat.eqb a b); [discriminate | exact N].
Qed.
Lemma cleared_nil : forall M, cleared [] M = M.
Proof. intros M. apply cleared_none. intros a []. Qed.
Lemma cleared_names : forall X M a, In a (map fst (cleared X M)) -> In a (map fst M).
Proof.
  intros X M a. induction M as [|[b c] M IH]; intros I0; [exact I0|]. cbn [cleared filter fst] in I0.
  destruct (existsb (Nat.eqb b) X); cbn [negb] in I0; [right; exact (IH I0)|].
  destruct I0 as [<-|I0]; [left; reflexivity | right; exact (IH I0)].
Qed.
Lemma cleared_apart : forall X (M : heap), NoDup (map fst M) -> NoDup (map fst (cleared X M)).
Proof.
  intros X M. induction M as [|[b c] M IH]; intros N; [exact N|]. cbn [map fst] in N. apply NoDup_cons_iff in N.
  destruct N as [N1 N2]. cbn [cleared filter fst]. destruct (existsb (Nat.eqb b) X); cbn [negb]; [exact (IH N2)|].
  cbn [map fst]. constructor; [intros I0; exact (N1 (cleared_names _ _ _ I0)) | exact (IH N2)].
Qed.
(* One cell given back. *)
Lemma drop_cleared : forall a (M : heap), NoDup (map fst M) -> drop a M = cleared [a] M.
Proof.
  intros a M. induction M as [|[b c] M IH]; intros N; [reflexivity|]. cbn [map fst] in N. apply NoDup_cons_iff in N.
  destruct N as [N1 N2]. cbn [drop].
  change (cleared [a] ((b, c) :: M)) with (if negb (Nat.eqb b a || false) then (b, c) :: cleared [a] M else cleared [a] M).
  rewrite orb_false_r, (Nat.eqb_sym b a). destruct (Nat.eqb_spec a b) as [->|Ne]; cbn [negb]; [|f_equal; exact (IH N2)].
  symmetry. apply cleared_none. intros d [<-|[]]. destruct (lookup b M) as [e|] eqn:L; [|reflexivity].
  exfalso. apply N1. clear -L. induction M as [|[d f] M IH]; [discriminate|]. cbn [lookup] in L.
  destruct (Nat.eqb_spec b d) as [->|_]; [left; reflexivity | right; exact (IH L)].
Qed.
Lemma rewritten_cleared : forall n p u X M, ~ In (root p) X ->
  rewritten n p u (cleared X M) = option_map (cleared X) (rewritten n p u M).
Proof.
  intros n p u X M N. unfold rewritten. rewrite (lookup_cleared _ _ _ N). destruct (lookup (root p) M) as [c|]; [|reflexivity].
  destruct (current p c); [|reflexivity]. destruct (path_set (path p) u (contents c)); [|reflexivity]. cbn [option_map].
  rewrite (update_cleared _ _ _ _ N). reflexivity.
Qed.

(* ------------------------------------------------------------------------ *)
(* The three parts of a store. *)
Inductive part : Type := Autos | Blocks | Clients.
Fixpoint kind (l : spot) : part := match l with Auto _ => Autos | Slot _ => Blocks | Raw _ => Clients | Seen l => kind l end.
Definition heap_of (k : part) (h : hstore) : heap :=
  match k with Autos => memory (autos h) | Blocks => memory (blocks h) | Clients => memory (client h) end.
Definition with_heap (k : part) (M : heap) (h : hstore) : hstore :=
  match k with
  | Autos => HStore (client h) (State M (next (autos h))) (blocks h) (operation h) (asked h)
  | Blocks => HStore (client h) (autos h) (State M (next (blocks h))) (operation h) (asked h)
  | Clients => HStore (State M (next (client h))) (autos h) (blocks h) (operation h) (asked h)
  end.
Definition part_eq_dec (a b : part) : {a = b} + {a <> b}.
Proof. decide equality. Defined.
Lemma heap_with_same : forall k M h, heap_of k (with_heap k M h) = M.
Proof. intros [] M h; reflexivity. Qed.
Lemma heap_with_other : forall k j M h, j <> k -> heap_of j (with_heap k M h) = heap_of j h.
Proof. intros [] [] M h N; try reflexivity; contradiction. Qed.
Lemma with_with_same : forall k M N h, with_heap k M (with_heap k N h) = with_heap k M h.
Proof. intros [] M N h; reflexivity. Qed.
Lemma with_with_other : forall k j M N h, j <> k -> with_heap k M (with_heap j N h) = with_heap j N (with_heap k M h).
Proof. intros [] [] M N h Ne; try reflexivity; contradiction. Qed.
Lemma with_same : forall k h, with_heap k (heap_of k h) h = h.
Proof. intros [] [[C c] [A n] [B m] op q]; reflexivity. Qed.

Lemma fetch_is : forall h l, spot_fetch h l = fetch (heap_of (kind l) h) (spot_place l).
Proof. intros h l. induction l as [p|p|p|l IH]; [reflexivity | reflexivity | reflexivity | exact IH]. Qed.
Definition putting (n : nat) (l : spot) (u : value) (h : hstore) : option hstore :=
  match rewritten n (spot_place l) u (heap_of (kind l) h) with Some M => Some (with_heap (kind l) M h) | None => None end.
Lemma assign_is : forall (b : bool) h l u, spot_assign b h l u = putting (if b then 1 else 0) l u h.
Proof.
  intros b h l u. induction l as [p|p|p|l IH]; [ | | | exact IH]; unfold putting; cbn [spot_assign kind spot_place heap_of];
    rewrite assign_rewritten; destruct (rewritten _ _ _ _); reflexivity.
Qed.
Lemma put_at_is : forall l w h h', version (spot_place l) = None -> put_at l w h h' <-> exists n, putting n l w h = Some h'.
Proof.
  intros l w h h' V. unfold put_at.
  assert (R : forall n h1, spot_assign false h l w = Some h1 -> putting n l w h = Some (revised n l h1)).
  { intros n h1 As. rewrite assign_is in As. unfold putting in *.
    destruct (rewritten 0 (spot_place l) w (heap_of (kind l) h)) as [M|] eqn:E; [|discriminate]. injection As as <-.
    destruct (rewritten_inv _ _ _ _ _ E V) as (g & x & y & L & S & ->).
    rewrite (rewritten_intro n _ _ _ _ _ _ L V S). f_equal. cbn [Nat.add]. revert L. clear -h. intros L.
    assert (Mo : moved_on n (root (spot_place l)) (update (root (spot_place l)) (Cell g y) (heap_of (kind l) h)) =
                 update (root (spot_place l)) (Cell (n + g) y) (heap_of (kind l) h)).
    { unfold moved_on. rewrite (lookup_update_same _ _ _ _ L), update_update. reflexivity. }
    rewrite <- Mo. clear L Mo. induction l as [p|p|p|l IH]; [reflexivity | reflexivity | reflexivity | exact IH]. }
  split.
  - intros (h1 & n & As & ->). exists n. exact (R n h1 As).
  - intros (n & P). destruct (spot_assign false h l w) as [h1|] eqn:As.
    + exists h1, n. split; [reflexivity|]. rewrite (R n h1 eq_refl) in P. injection P as <-. reflexivity.
    + rewrite assign_is in As. unfold putting in *. destruct (rewritten n (spot_place l) w (heap_of (kind l) h)) as [M|] eqn:E; [|discriminate].
      destruct (rewritten_inv _ _ _ _ _ E V) as (g & x & y & L & S & _). rewrite (rewritten_intro 0 _ _ _ _ _ _ L V S) in As. discriminate.
Qed.

(* A write leaves the clocks and the names. *)
Lemma putting_some : forall n l u h h', putting n l u h = Some h' ->
  exists M, rewritten n (spot_place l) u (heap_of (kind l) h) = Some M /\ h' = with_heap (kind l) M h.
Proof.
  intros n l u h h' P. unfold putting in P. destruct (rewritten _ _ _ _) as [M|]; [|discriminate]. injection P as <-.
  exists M. auto.
Qed.
Lemma putting_ready : forall n l u o h, spot_fetch h l = Some o -> version (spot_place l) = None -> fits o u ->
  exists h', putting n l u h = Some h' /\ spot_fetch h' l = Some u.
Proof.
  intros n l u o h F V Ft. rewrite fetch_is in F. destruct (rewritten_some n _ _ _ _ F V Ft) as (M & R & F').
  exists (with_heap (kind l) M h). unfold putting. rewrite R. split; [reflexivity|].
  rewrite fetch_is, heap_with_same. exact F'.
Qed.
Lemma putting_fetch : forall n l u o h h', putting n l u h = Some h' -> spot_fetch h l = Some o ->
  version (spot_place l) = None -> fits o u -> spot_fetch h' l = Some u.
Proof. intros n l u o h h' P F V Ft. destruct (putting_ready n _ _ _ _ F V Ft) as (h1 & P1 & F1). congruence. Qed.
Lemma putting_again : forall n m l u w h h1, version (spot_place l) = None -> putting n l u h = Some h1 ->
  putting m l w h1 = putting (m + n) l w h.
Proof.
  intros n m l u w h h1 V P. destruct (putting_some _ _ _ _ _ P) as (M & R & ->). unfold putting.
  rewrite heap_with_same, (rewritten_again _ m _ _ w _ _ V R).
  destruct (rewritten (m + n) (spot_place l) w (heap_of (kind l) h)); [|reflexivity].
  rewrite with_with_same. reflexivity.
Qed.

(* A part of an object. *)
Lemma place_part : forall l st, spot_place (part_spot l st) = part_place (spot_place l) st.
Proof. intros l st. induction l as [p|p|p|l IH]; [reflexivity | reflexivity | reflexivity | exact IH]. Qed.
Lemma kind_part : forall l st, kind (part_spot l st) = kind l.
Proof. intros l st. induction l as [p|p|p|l IH]; [reflexivity | reflexivity | reflexivity | exact IH]. Qed.
Lemma member_part : forall l f, member_spot l f = part_spot l (PField f).
Proof. intros l f. induction l as [p|p|p|l IH]; [reflexivity | reflexivity | reflexivity | cbn; rewrite IH; reflexivity]. Qed.
Lemma seen_part : forall l st, is_seen (part_spot l st) = is_seen l.
Proof. intros [] st; reflexivity. Qed.
Lemma outer_part : forall n l st, outer n (part_spot l st) = outer n l.
Proof. intros n l st. induction l as [p|p|p|l IH]; [reflexivity | reflexivity | reflexivity | exact IH]. Qed.
Lemma aside_part : forall l st X, aside (part_spot l st) X = aside l X.
Proof. intros l st X. induction l as [p|p|p|l IH]; [reflexivity | reflexivity | reflexivity | exact IH]. Qed.
Lemma fetch_part_spot : forall h l st v, spot_fetch h l = Some v -> version (spot_place l) = None ->
  spot_fetch h (part_spot l st) = step_get st v.
Proof. intros h l st v F V. rewrite fetch_is in *. rewrite kind_part, place_part. exact (fetch_part _ _ _ _ F V). Qed.
Theorem putting_part : forall n l st u v h, spot_fetch h l = Some v -> version (spot_place l) = None ->
  step_get st v <> None ->
  putting n (part_spot l st) u h = match step_set st u v with Some w => putting n l w h | None => None end.
Proof.
  intros n l st u v h F V S. rewrite fetch_is in F. unfold putting. rewrite kind_part, place_part.
  rewrite (rewritten_part _ _ _ _ _ _ F V S). destruct (step_set st u v); reflexivity.
Qed.
Lemma settled_part : forall h l st v w, settled_at h l v -> step_get st v = Some w -> settled_at h (part_spot l st) w.
Proof.
  intros h l st v w (F & S & O & V) G. split; [rewrite (fetch_part_spot _ _ _ _ F V); exact G|].
  split; [rewrite seen_part; exact S|]. split; [rewrite outer_part; exact O|]. rewrite place_part. exact V.
Qed.

(* Two objects that are not in each other. *)
Definition distinct (l m : spot) : Prop := kind l <> kind m \/ beside (spot_place l) (spot_place m).
Lemma distinct_sym : forall l m, distinct l m -> distinct m l.
Proof. intros l m [H|H]; [left; auto | right; apply beside_sym; exact H]. Qed.
Lemma distinct_part : forall l m a b, distinct l m -> distinct (part_spot l a) (part_spot m b).
Proof.
  intros l m a b [H|H]; [left; rewrite !kind_part; exact H | right; rewrite !place_part; apply beside_part; exact H].
Qed.
Lemma putting_other : forall n l m u h h', putting n l u h = Some h' -> version (spot_place l) = None ->
  version (spot_place m) = None -> distinct l m -> spot_fetch h' m = spot_fetch h m.
Proof.
  intros n l m u h h' P V W D. destruct (putting_some _ _ _ _ _ P) as (M & R & ->). rewrite !fetch_is.
  destruct (part_eq_dec (kind m) (kind l)) as [E|Ne]; [|rewrite heap_with_other by exact Ne; reflexivity].
  rewrite E, heap_with_same. destruct D as [D|D]; [congruence|]. exact (rewritten_other _ _ _ _ _ _ R V W D).
Qed.
Theorem putting_swap : forall n k l m u w h h1 h2, version (spot_place l) = None -> version (spot_place m) = None ->
  distinct l m -> putting n l u h = Some h1 -> putting k m w h1 = Some h2 ->
  exists h1', putting k m w h = Some h1' /\ putting n l u h1' = Some h2.
Proof.
  intros n k l m u w h h1 h2 V W D P1 P2. destruct (putting_some _ _ _ _ _ P1) as (M & R1 & ->).
  destruct (putting_some _ _ _ _ _ P2) as (N & R2 & ->). unfold putting.
  destruct (part_eq_dec (kind m) (kind l)) as [E|Ne].
  - rewrite E, heap_with_same in R2. destruct D as [D|D]; [congruence|].
    destruct (rewritten_swap _ _ _ _ _ _ _ _ _ V W D R1 R2) as (M' & R1' & R2').
    exists (with_heap (kind m) M' h). rewrite E, R1'. split; [reflexivity|]. rewrite heap_with_same, R2', !with_with_same. reflexivity.
  - rewrite heap_with_other in R2 by exact Ne. exists (with_heap (kind m) N h). rewrite R2. split; [reflexivity|].
    rewrite heap_with_other by auto. rewrite R1. rewrite (with_with_other _ _ _ _ _ Ne). reflexivity.
Qed.

(* Cells that no write touches end before it or after it. *)
Lemma without_is : forall X h, without X h = with_heap Blocks (cleared X (heap_of Blocks h)) h.
Proof. reflexivity. Qed.
Lemma aside_root : forall l X, aside l X -> kind l = Blocks -> ~ In (root (spot_place l)) X.
Proof. intros l X A K. induction l as [p|p|p|l IH]; try discriminate K; [exact A | exact (IH A K)]. Qed.
Lemma aside_split : forall l X Y, aside l (X ++ Y) -> aside l X /\ aside l Y.
Proof.
  intros l X Y A. induction l as [p|p|p|l IH]; [split; exact I | | split; exact I | exact (IH A)].
  split; intros H; apply A, in_or_app; auto.
Qed.
Lemma aside_nil : forall l, aside l [].
Proof. intros l. induction l as [p|p|p|l IH]; [exact I | intros [] | exact I | exact IH]. Qed.
Lemma fetch_without : forall X h l, aside l X -> spot_fetch (without X h) l = spot_fetch h l.
Proof.
  intros X h l A. rewrite !fetch_is, without_is. destruct (part_eq_dec (kind l) Blocks) as [E|Ne];
    [|rewrite heap_with_other by exact Ne; reflexivity].
  rewrite E, heap_with_same. unfold fetch. rewrite (lookup_cleared _ _ _ (aside_root _ _ A E)). reflexivity.
Qed.
Theorem putting_without : forall n l u X h, aside l X ->
  putting n l u (without X h) = option_map (without X) (putting n l u h).
Proof.
  intros n l u X h A. unfold putting. rewrite !without_is. destruct (part_eq_dec (kind l) Blocks) as [E|Ne].
  - rewrite E, heap_with_same, (rewritten_cleared _ _ _ _ _ (aside_root _ _ A E)).
    destruct (rewritten _ _ _ _) as [M|]; [|reflexivity]. cbn [option_map]. rewrite without_is, heap_with_same, !with_with_same. reflexivity.
  - rewrite heap_with_other by exact Ne. destruct (rewritten _ _ _ _) as [M|]; [|reflexivity]. cbn [option_map].
    rewrite without_is, heap_with_other by auto. rewrite (with_with_other _ _ _ _ _ (fun H => Ne (eq_sym H))). reflexivity.
Qed.
Lemma without_without : forall X Y h, without Y (without X h) = without (X ++ Y) h.
Proof. intros X Y h. rewrite !without_is, heap_with_same, with_with_same, cleared_app. reflexivity. Qed.
Lemma without_same : forall X Y h, (forall a, In a X <-> In a Y) -> without X h = without Y h.
Proof. intros X Y h S. rewrite !without_is, (cleared_same X Y _ S). reflexivity. Qed.
Lemma without_nil : forall h, without [] h = h.
Proof. intros h. rewrite without_is, cleared_nil. apply with_same. Qed.
Lemma without_none : forall X h, (forall a, In a X -> lookup a (memory (blocks h)) = None) -> without X h = h.
Proof. intros X h N. rewrite without_is, cleared_none by exact N. apply with_same. Qed.
Lemma numbered_without : forall X h, numbered h -> numbered (without X h).
Proof.
  intros X h [N B]. split; [exact (cleared_apart X _ N)|]. intros a c L.
  cbn [without blocks memory next] in *. fold (cleared X (memory (blocks h))) in L.
  destruct (in_dec Nat.eq_dec a X) as [I0|I0]; [rewrite lookup_cleared_in in L by exact I0; discriminate|].
  rewrite lookup_cleared in L by exact I0. exact (B a c L).
Qed.
Lemma numbered_putting : forall n l u h h', putting n l u h = Some h' -> version (spot_place l) = None ->
  numbered h -> numbered h'.
Proof.
  intros n l u h h' P V N. destruct (putting_some _ _ _ _ _ P) as (M & R & ->).
  destruct (kind l) eqn:K; try exact N. destruct N as [N B]. cbn [heap_of] in R. split; cbn [with_heap blocks memory next].
  - rewrite (rewritten_names _ _ _ _ _ R). exact N.
  - destruct (rewritten_inv _ _ _ _ _ R V) as (g & x & y & L & _ & ->). apply below_update. exact B.
Qed.

(* The names of automatic objects that are used up. *)
Definition later (k : nat) (h : hstore) : hstore :=
  HStore (client h) (State (memory (autos h)) (k + next (autos h))) (blocks h) (operation h) (asked h).
Lemma aged_later : forall h h', aged h h' <-> exists k, h' = later k h.
Proof.
  intros [C [A n] B op q] h'. split.
  - intros Ag. destruct (aged_inv _ _ _ _ _ _ _ Ag) as (n' & Le & ->). exists (n' - n). unfold later. cbn [client autos blocks memory next operation asked].
    replace (n' - n + n) with n' by lia. reflexivity.
  - intros (k & ->). apply aged_store. cbn. lia.
Qed.
Lemma later_later : forall j k h, later j (later k h) = later (j + k) h.
Proof. intros j k h. unfold later. cbn [client autos blocks memory next operation asked]. rewrite Nat.add_assoc. reflexivity. Qed.
Lemma fetch_later : forall k h l, spot_fetch (later k h) l = spot_fetch h l.
Proof. intros k h l. rewrite !fetch_is. destruct (kind l); reflexivity. Qed.
Theorem putting_later : forall n l u k h, putting n l u (later k h) = option_map (later k) (putting n l u h).
Proof.
  intros n l u k h. unfold putting. replace (heap_of (kind l) (later k h)) with (heap_of (kind l) h) by (destruct (kind l); reflexivity).
  destruct (rewritten _ _ _ _) as [M|]; [|reflexivity]. cbn [option_map]. destruct (kind l); reflexivity.
Qed.
Lemma later_without : forall k X h, later k (without X h) = without X (later k h).
Proof. reflexivity. Qed.
Lemma numbered_later : forall k h, numbered (later k h) <-> numbered h.
Proof. intros k h. reflexivity. Qed.
Lemma aged_trans : forall h1 h2 h3, aged h1 h2 -> aged h2 h3 -> aged h1 h3.
Proof.
  intros h1 h2 h3 A1 A2. apply aged_later in A1 as (j & ->). apply aged_later in A2 as (k & ->).
  apply aged_later. exists (k + j). apply later_later.
Qed.
Lemma aged_numbered : forall h h', aged h h' -> numbered h -> numbered h'.
Proof. intros h h' A N. apply aged_later in A as (k & ->). exact N. Qed.
Lemma aged_fetch : forall h h' l, aged h h' -> spot_fetch h' l = spot_fetch h l.
Proof. intros h h' l A. apply aged_later in A as (k & ->). apply fetch_later. Qed.
Lemma outer_le : forall n m l, n <= m -> outer n l -> outer m l.
Proof. intros n m l Le O. induction l as [p|p|p|l IH]; [cbn in *; lia | exact I | exact I | exact (IH O)]. Qed.
Lemma aged_settled : forall h h' l v, aged h h' -> settled_at h l v -> settled_at h' l v.
Proof.
  intros h h' l v A (F & S & O & V). split; [rewrite (aged_fetch _ _ _ A); exact F|]. split; [exact S|]. split; [|exact V].
  apply (outer_le (next (autos h))); [apply A | exact O].
Qed.

(* A new automatic object lies in no older place. *)
Lemma fetch_pushed : forall v h l, outer (next (autos h)) l -> spot_fetch (pushed v h) l = spot_fetch h l.
Proof. intros v [C [A n] B op q] l O. exact (fetch_outer_pushed C A B op q n (S n) n (Cell 0 v) l O (le_n n)). Qed.
Lemma outer_root : forall n l, outer n l -> kind l = Autos -> root (spot_place l) < n.
Proof. intros n l O K. induction l as [p|p|p|l IH]; try discriminate K; [exact O | exact (IH O K)]. Qed.
Theorem putting_pushed : forall n l u v h, outer (next (autos h)) l ->
  putting n l u (pushed v h) = option_map (pushed v) (putting n l u h).
Proof.
  intros n l u v h O. unfold putting. destruct (kind l) eqn:K; cbn [heap_of pushed autos blocks client memory].
  - pose proof (outer_root _ _ O K) as Lt. unfold rewritten. rewrite lookup_cons_ne by lia.
    destruct (lookup (root (spot_place l)) (memory (autos h))) as [c|]; [|reflexivity].
    destruct (current (spot_place l) c); [|reflexivity]. destruct (path_set _ _ _); [|reflexivity].
    rewrite update_cons_ne by lia. reflexivity.
  - destruct (rewritten _ _ _ _); reflexivity.
  - destruct (rewritten _ _ _ _); reflexivity.
Qed.
Lemma settled_pushed : forall v h l w, settled_at h l w -> settled_at (pushed v h) l w.
Proof.
  intros v h l w (F & S & O & V). split; [rewrite (fetch_pushed _ _ _ O); exact F|]. split; [exact S|]. split; [|exact V].
  apply (outer_le (next (autos h))); [cbn; lia | exact O].
Qed.
(* The newest automatic object. *)
Definition newest (h : hstore) : spot := Auto (at_cell (next (autos h))).
Lemma settled_newest : forall v h, settled_at (pushed v h) (newest h) v.
Proof.
  intros v h. split; [apply NativeUnrBufferLogic.fetch_auto_top|]. split; [reflexivity|]. split; [cbn; lia | reflexivity].
Qed.
Lemma newest_distinct : forall h l, outer (next (autos h)) l -> distinct l (newest h).
Proof.
  intros h l O. destruct (part_eq_dec (kind l) Autos) as [E|Ne]; [right; left | left; exact Ne].
  pose proof (outer_root _ _ O E). cbn. lia.
Qed.
Lemma putting_newest : forall n u v h, putting n (newest h) u (pushed v h) =
  Some (HStore (client h) (State ((next (autos h), Cell n u) :: memory (autos h)) (S (next (autos h)))) (blocks h) (operation h) (asked h)).
Proof.
  intros n u v h. unfold putting, newest, rewritten. cbn [kind spot_place heap_of pushed autos memory at_cell root path version].
  rewrite lookup_cons_eq. cbn [current version path_set contents generation]. rewrite update_cons_eq, Nat.add_0_r. reflexivity.
Qed.
Lemma popped_pushed : forall n u h, popped (next (autos h))
  (HStore (client h) (State ((next (autos h), Cell n u) :: memory (autos h)) (S (next (autos h)))) (blocks h) (operation h) (asked h)) =
  Some (later 1 h).
Proof. intros n u h. apply NativeUnrBufferLogic.popped_top. Qed.

(* ------------------------------------------------------------------------ *)
(* Two objects that are there and in none of each other's places are distinct. *)
Lemma not_divergent : forall p q, divergent p q = false -> (exists r, q = p ++ r) \/ (exists r, p = q ++ r).
Proof.
  induction p as [|a p IH]; intros q D; [left; exists q; reflexivity|]. destruct q as [|b q]; [right; exists (a :: p); reflexivity|].
  cbn [divergent] in D. destruct (NativeCxxOperands.step_same a b) eqn:S; [|discriminate].
  apply NativeCxxOperands.step_same_iff in S. subst b. destruct (IH q D) as [(r & ->)|(r & ->)]; [left | right]; exists r; reflexivity.
Qed.
Lemma prefix_seen : forall h l m r w, spot_fetch h m = Some w -> version (spot_place l) = None -> version (spot_place m) = None ->
  kind l = kind m -> root (spot_place l) = root (spot_place m) -> path (spot_place m) = path (spot_place l) ++ r -> untouched l m -> False.
Proof.
  intros h l m r w F V W K R P U. rewrite fetch_is in F. destruct (fetch_inv _ _ _ F W) as (g & x & L & G).
  rewrite P, path_get_app in G. destruct (path_get (path (spot_place l)) x) as [y|] eqn:Gl; [|discriminate].
  (* two pairs that have no value in common at any place *)
  assert (T : forall u, (exists a b, u = VPair a b) -> path_get r u = Some w).
  { intros u (a & b & ->).
    assert (Py : path_payload (path (spot_place l)) (VPair a b)).
    { generalize (path (spot_place l)). intros p. induction p as [|st p IH]; [exact I|].
      destruct p; [intros i _; eexists _, _, _, _, _; reflexivity | exact IH]. }
    destruct (path_payload_sufficient _ _ _ _ Gl Py) as [z S].
    assert (As : spot_assign false h l (VPair a b) =
                 Some (with_heap (kind l) (update (root (spot_place l)) (Cell g z) (heap_of (kind l) h)) h)).
    { rewrite assign_is. unfold putting. rewrite K, R. rewrite (rewritten_intro 0 (spot_place l) (VPair a b) _ g x z);
        [rewrite R; reflexivity | rewrite R; exact L | exact V | exact S]. }
    specialize (U _ _ _ _ As). rewrite !fetch_is, <- K, heap_with_same in U.
    assert (L' : lookup (root (spot_place m)) (update (root (spot_place l)) (Cell g z) (heap_of (kind l) h)) = Some (Cell g z)).
    { rewrite R. apply (lookup_update_same _ _ _ (Cell g x)). rewrite K. exact L. }
    rewrite (fetch_open _ (spot_place m) g z L' W) in U. rewrite <- K in F. rewrite F in U.
    rewrite P, path_get_app, (pair_path_readback _ _ _ _ _ S) in U. exact U. }
  pose proof (T (VPair VUnit VUnit) ltac:(eexists _, _; reflexivity)) as T1.
  pose proof (T (VPair VMoved VMoved) ltac:(eexists _, _; reflexivity)) as T2.
  destruct r as [|st r]; [rewrite <- T2 in T1; discriminate T1|]. cbn [path_get] in T1, T2.
  destruct st; try discriminate T1. cbn [step_get VPair field_get] in T1, T2.
  destruct (Pos.eqb f s_first); [|destruct (Pos.eqb f s_second); [|discriminate T1]];
    (destruct r as [|st r]; [cbn in T1, T2; congruence | destruct st; discriminate T1]).
Qed.
Theorem apart_distinct : forall h l m v w, settled_at h l v -> settled_at h m w -> apart l m -> distinct l m.
Proof.
  intros h l m v w (Fl & _ & _ & Vl) (Fm & _ & _ & Vm) [U1 U2]. unfold distinct, beside.
  destruct (part_eq_dec (kind l) (kind m)) as [K|K]; [|left; exact K].
  destruct (Nat.eq_dec (root (spot_place l)) (root (spot_place m))) as [R|R]; [|right; left; exact R].
  destruct (divergent (path (spot_place l)) (path (spot_place m))) eqn:D; [right; right; reflexivity|]. exfalso.
  destruct (not_divergent _ _ D) as [(r & P)|(r & P)].
  - exact (prefix_seen h l m r w Fm Vl Vm K R P U1).
  - exact (prefix_seen h m l r v Fl Vm Vl (eq_sym K) (eq_sym R) P U2).
Qed.
