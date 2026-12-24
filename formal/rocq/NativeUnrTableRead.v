(* The members of ordered_table.hpp that read the tree and change nothing:
   the comparison of two iterators, first and begin, successor and ++, find.

   Each contract is proved by stepping the program computed from the text
   (NativeUnrTableCode) on a store whose blocks hold the corpus's tree
   (NativeKernelOrderedTable.nodes_in). The walks are inductions on the tree:
   `first` goes down the left spine; `successor` goes down the right child's
   left spine or climbs while it comes from a right child, which is why it
   needs the whole tree, with a root that has no parent and cells that are
   all different; `find` goes down by the answers to its comparisons, which
   are on record (NativeUnrTableTree.descent) and of which nothing is assumed
   under an order of the program.

   Place under the M7 theorem: with NativeUnrTableTree's empty, end, * and ->
   these are the members a host runs for NativeUnrLibrary.map_find and for
   an iteration over a map; none of them asks for storage or writes outside
   the automatic objects of its own call (`aged`). *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree.
From CppL Require NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

(* The steps of NativeUnrTableTree with the owners of a tree opened where the
   tree is known, and the flags of a test computed. *)
Ltac tidy ::=
  cbn [owner_of top];
  cbv beta iota zeta delta [lands same_class s_table s_node s_iterator s_root s_row s_left s_right
    s_parent s_height s_position owner VBool with_client table_object];
  cbn [looked peeked wrote is_seen app option_map noting map Pos.eqb negb Z.eqb Z.b2z
       autos blocks client operation asked].

Lemma same_place_cells : forall a b, same_place (at_cell a) (at_cell b) = Nat.eqb a b.
Proof. intros a b. unfold same_place, at_cell. cbn. apply andb_true_r. Qed.

(* An argument that is a value, or an object that is read without a note. *)
Definition yields (h : hstore) (r : hrv) (v : value) : Prop :=
  r = HVal v \/ exists l, r = HLoc l /\ is_seen l = false /\ spot_fetch h l = Some v.

Section Rules.
Variable E : platform.
Variable enter : bool -> instance -> positive -> list hrv -> tcommand.
Variable F : shape.
Variable L : sym -> option (list (sym * rty * option value)).
Variable batch : bool.

Lemma reach_into_arg : forall h r p k K (R : list note -> tconfig -> Prop), yields h r (VPtr p) ->
  reach E enter (TRunning (k (VPtr p)) K h) R -> reach E enter (TRunning (into_own F L batch RPtr r k) K h) R.
Proof.
  intros h r p k K R [->|(l & -> & Unseen & Fe)] H.
  - rewrite into_own_pointer. exact H.
  - eapply reach_into_pointer_loc; [exact Fe|]. unfold looked. rewrite Unseen. exact H.
Qed.

(* A pointer assigned from a pointer that is read. *)
Lemma reach_assign_pointer_from : forall l s p q k K h h' (R : list note -> tconfig -> Prop),
  spot_fetch h s = Some (VPtr q) -> spot_fetch h l = Some (VPtr p) -> spot_assign false h l (VPtr q) = Some h' ->
  reach E enter (TRunning (k (HLoc l)) K h')
    (fun ns => R (looked s (VPtr q) ++ peeked l (VPtr p) ++ peeked l (VPtr p) ++ wrote false l (VPtr q) ++ ns)) ->
  reach E enter (TRunning (assign_to F L batch l (HLoc s) k) K h) R.
Proof.
  intros l s p q k K h h' R Fs Fl As H.
  cbv beta iota delta [assign_to sequel obtain_own load].
  eapply reach_load; [exact Fs | reflexivity |].
  destruct batch; cbv beta iota zeta delta [holds_unique_ptr copy duplicate duplicable stores done sequel peek];
    (eapply reach_peek; [exact Fl|]; cbv beta iota delta [store_converted sequel peek];
     eapply reach_peek; [exact Fl|]; cbv beta iota delta [adapt given done store sequel is_scalar negb];
     eapply reach_write; [exact As|]; exact H).
Qed.

(* A call of a member that asks nothing, inside one that compares. *)
Lemma opens_called_twp : forall T b T' i args (m : tprog hrv) k K h Q (R : list mark -> tconfig -> Prop),
  enter b T' i args = m TReturn -> twp E enter m h Q ->
  (forall ns h' r, Q ns h' r -> opens E enter T (lands k K h' r) (fun ms' => R (noting ns ++ ms'))) ->
  opens E enter T (TRunning (TCall b T' i args k) K h) R.
Proof.
  intros T b T' i args m k K h Q R Is W Next. eapply opens_called; [exact Is | apply twp_otwp; exact W |].
  intros ms h' r (ns & -> & HQ). exact (Next ns h' r HQ).
Qed.
End Rules.

Lemma nodup_apart : forall (xs ys : list nat) a, NoDup (xs ++ ys) -> In a xs -> In a ys -> False.
Proof.
  induction xs as [|x xs IH]; intros ys a ND Ix Iy; [contradiction|].
  cbn in ND. inversion ND as [|x0 l0 Nin ND']; subst. destruct Ix as [->|Ix].
  - apply Nin. apply in_or_app. right. exact Iy.
  - exact (IH ys a ND' Ix Iy).
Qed.
Lemma top_in : forall u a, top u = Some a -> In a (cells u).
Proof.
  intros [|l b k v h r] a H; [discriminate|]. injection H as ->. cbn [cells]. apply in_or_app. right. left. reflexivity.
Qed.
Lemma top_live : forall M p u z, nodes_in M p u -> top u = Some z -> exists c, lookup z M = Some c.
Proof. intros M p [|l b k v h r] z N H; [discriminate|]. injection H as ->. destruct N as [[g L] _]. eexists. exact L. Qed.

(* Whether two iterators are at the same node, or both past the last row. *)
Definition same_node (x y : option nat) : bool :=
  match x, y with Some a, Some b => Nat.eqb a b | None, None => true | _, _ => false end.

Section Read.
Variable E : platform.
Local Abbreviation does := (twp E kernel_table).
Local Abbreviation reaches := (reach E kernel_table).

(* a == b on iterators: the two pointers, each looked at where it points. *)
Theorem equal_does : forall batch T h x y,
  (forall a, x = Some a -> exists c, lookup a (memory (blocks h)) = Some c) ->
  (forall b, y = Some b -> exists c, lookup b (memory (blocks h)) = Some c) ->
  does (code_126 batch T (kernel_ops batch T) (HVal (iterator x)) (HVal (iterator y))) h
    (fun ns h' r => ns = [] /\ h' = h /\ r = Normal (HVal (VBool (same_node x y)))).
Proof.
  intros batch T [C [A n] [B m] op q] x y Lx Ly k K. cbn [blocks memory] in Lx, Ly.
  unfold code_126, iterator, iterator_at. open.
  destruct x as [a|], y as [b|]; cbn [option_map];
    cbv beta iota delta [combine pointer_members binary s_iterator s_position]; cbn [Pos.eqb andb];
    cbv beta iota delta [binary equality same_pointer sequel done peek].
  - destruct (Lx a eq_refl) as [[ga va] La]. destruct (Ly b eq_refl) as [[gb vb] Lb].
    eapply reach_peek; [cbn [spot_fetch blocks memory]; eapply fetch_cell; exact La|]. tidy.
    eapply reach_peek; [cbn [spot_fetch blocks memory]; eapply fetch_cell; exact Lb|]. tidy.
    returns. split; [reflexivity|]. split; [reflexivity|]. cbn [same_node]. rewrite same_place_cells. reflexivity.
  - returns. auto.
  - returns. auto.
  - returns. auto.
Qed.

(* first(n): down the left spine from n. *)
Theorem first_does : forall batch T C A n B m op q t parent,
  nodes_in B parent t ->
  does (code_114 batch T (kernel_ops batch T) (HVal (VPtr (option_map at_cell (top t)))))
    (HStore C (State A n) (State B m) op q)
    (fun ns h' x => ns = [] /\ aged (HStore C (State A n) (State B m) op q) h' /\
       x = Normal (HVal (VPtr (option_map at_cell (leftmost t))))).
Proof.
  intros batch T C A n B m op q t parent N k K. unfold code_114. open.
  apply reach_enter. tidy. rewrite into_own_pointer. rewrite local_pointer. apply reach_begin. stores. tidy.
  lazymatch goal with |- reach _ _ (TRunning (TLoop ?turn ?after) _ _) _ => set (body := turn); set (rest := after) end.
  apply reach_loop.
  assert (Walk : forall u pu, nodes_in B pu u -> forall R : list note -> tconfig -> Prop,
    reaches (TRunning (rest HNext) (TAutomatic n :: TNoexcept :: K)
      (HStore C (State ((n, Cell 0 (VPtr (option_map at_cell (leftmost u)))) :: A) (S n)) (State B m) op q)) R ->
    reaches (TRunning body (TTurns body rest :: TAutomatic n :: TNoexcept :: K)
      (HStore C (State ((n, Cell 0 (VPtr (option_map at_cell (top u)))) :: A) (S n)) (State B m) op q)) R).
  { induction u as [|l IHl a kk v hh r IHr]; intros pu Nu R H.
    - unfold body at 1. go. exact H.
    - destruct Nu as [[g La] [Nl Nr]]. unfold body at 1. go.
      destruct l as [|l1 a1 k1 v1 h1 r1]; tidy; go.
      + exact H.
      + apply (IHl (Some a) Nl). exact H. }
  apply (Walk t parent N). unfold rest. tidy. go.
  returns. split; [reflexivity|]. split; [apply aged_store; lia | reflexivity].
Qed.

(* begin(): the iterator at the first row. *)
Theorem begin_does : forall batch T C A n B m op q cq gq t,
  lookup cq B = Some (Cell gq (table_object t)) -> nodes_in B None t ->
  does (code_133 batch T (kernel_ops batch T) (Slot (at_cell cq))) (HStore C (State A n) (State B m) op q)
    (fun ns h' x => ns = [] /\ aged (HStore C (State A n) (State B m) op q) h' /\
       x = Normal (HVal (iterator (leftmost t)))).
Proof.
  intros batch T C A n B m op q cq gq t Lq N k K. unfold code_133. open. go.
  destruct t as [|l a kk v hh r]; tidy;
    (eapply reach_called; [apply enters_114 | apply (first_does batch T C A n B m op q _ None N) |];
     intros ns h' x (-> & Ag & ->); destruct (aged_inv _ _ _ _ _ _ _ Ag) as (n' & Le & ->); tidy;
     eapply reach_called; [apply enters_121 | eapply (iterator_does E batch T C A n' (State B m) op q); left; reflexivity |];
     intros ns h' x (-> & Ag' & ->); destruct (aged_inv _ _ _ _ _ _ _ Ag') as (n'' & Le' & ->); unfold iterator_at; tidy; go;
     returns; split; [reflexivity|]; split; [apply aged_store; lia | reflexivity]).
Qed.

(* successor(n): the node after n in the order of the rows, or none after the
   last. From a node with a right child it is that child's first node. From
   one without, the loop climbs while it comes from a right child and the
   answer is the parent it stops under: for the last node of a subtree that
   is what follows the subtree, which is how the induction on the tree goes
   (`Main`: a node of u whose successor is in u is answered inside u; the
   last node of u reaches the head of the loop at the root of u). *)
Theorem successor_does : forall batch T C A n B m op q t i a r,
  nodes_in B None t -> NoDup (cells t) -> nth_error (cells t) i = Some a ->
  yields (HStore C (State A n) (State B m) op q) r (VPtr (Some (at_cell a))) ->
  does (code_115 batch T (kernel_ops batch T) r) (HStore C (State A n) (State B m) op q)
    (fun ns h' x => ns = [] /\ aged (HStore C (State A n) (State B m) op q) h' /\
       x = Normal (HVal (VPtr (option_map at_cell (nth_error (cells t) (S i)))))).
Proof.
  intros batch T C A n B m op q t i a r N ND Ia Arg k K. unfold code_115. open.
  apply reach_enter. tidy. eapply reach_into_arg; [exact Arg|]. rewrite local_pointer. apply reach_begin. stores. tidy.
  lazymatch goal with |- context [TLoop ?turn _] => set (body := turn) end.
  set (Kf := TAutomatic n :: TNoexcept :: K).
  lazymatch goal with |- reach _ _ (TRunning ?c _ _) _ => set (prog := c) end.
  pose (at_ := fun c : nat => HStore C (State ((n, Cell 0 (VPtr (Some (at_cell c)))) :: A) (S n)) (State B m) op q).
  pose (Ret := fun (p : option nat) (R : list note -> tconfig -> Prop) => forall n', S n <= n' ->
    reaches (TRunning (k (HVal (VPtr (option_map at_cell p)))) K (HStore C (State A n') (State B m) op q)) R).
  evar (rest : hcontrol -> tcommand).
  (* A node without a right child: the loop is entered. *)
  assert (Enter : forall c g kc vc lc pc hc (R : list note -> tconfig -> Prop),
    lookup c B = Some (Cell g (node kc vc lc Leaf pc hc)) ->
    reaches (TRunning body (TTurns body rest :: Kf) (at_ c)) R -> reaches (TRunning prog Kf (at_ c)) R).
  { intros c g kc vc lc pc hc R Lc H. unfold prog, at_, Kf. go. exact H. }
  (* After the loop: the parent of the node it stopped at. *)
  assert (Out : forall c g kc vc lc rc pc hc (R : list note -> tconfig -> Prop),
    lookup c B = Some (Cell g (node kc vc lc rc pc hc)) -> Ret pc R ->
    reaches (TRunning (rest HNext) Kf (at_ c)) R).
  { intros c g kc vc lc rc pc hc R Lc H. unfold rest, at_, Kf. tidy. go. apply H. lia. }
  (* A turn at the right child of its parent goes on at the parent. *)
  assert (Up : forall c g kc vc lc rc hc y gy ky vy ly ry py hy (R : list note -> tconfig -> Prop),
    lookup c B = Some (Cell g (node kc vc lc rc (Some y) hc)) ->
    lookup y B = Some (Cell gy (node ky vy ly ry py hy)) -> top ry = Some c ->
    reaches (TRunning body (TTurns body rest :: Kf) (at_ y)) R ->
    reaches (TRunning body (TTurns body rest :: Kf) (at_ c)) R).
  { intros c g kc vc lc rc hc y gy ky vy ly ry py hy R Lc Ly Top H.
    destruct ry as [|l1 z k1 v1 h1 r1]; [discriminate|]. cbn [top] in Top. injection Top as ->.
    unfold body at 1, at_, Kf. go.
    cbv beta iota delta [combine pointer_members binary equality same_pointer sequel done peek]. go.
    rewrite same_place_cells, Nat.eqb_refl. tidy. go.
    eapply reach_assign_pointer_from; [fetches | fetches | assigns |]. updates. tidy. go. exact H. }
  (* A turn at the root, or at a node that is not the right child of its parent, is the last. *)
  assert (Leave : forall c g kc vc lc rc pc hc (R : list note -> tconfig -> Prop),
    lookup c B = Some (Cell g (node kc vc lc rc pc hc)) ->
    (pc = None \/ exists y gy ky vy ly ry py hy, pc = Some y /\
       lookup y B = Some (Cell gy (node ky vy ly ry py hy)) /\ top ry <> Some c /\
       (forall z, top ry = Some z -> exists cz, lookup z B = Some cz)) ->
    reaches (TRunning (rest HNext) Kf (at_ c)) R ->
    reaches (TRunning body (TTurns body rest :: Kf) (at_ c)) R).
  { intros c g kc vc lc rc pc hc R Lc [->|(y & gy & ky & vy & ly & ry & py & hy & -> & Ly & Ne & Live)] H.
    - unfold body at 1, at_, Kf. go. exact H.
    - destruct ry as [|l1 z k1 v1 h1 r1].
      + unfold body at 1, at_, Kf. go.
        cbv beta iota delta [combine pointer_members binary equality same_pointer sequel done peek]. tidy. go. exact H.
      + destruct (Live z eq_refl) as [[gz vz] Lz]. assert (Nz : c <> z) by (intros ->; apply Ne; reflexivity).
        unfold body at 1, at_, Kf. go.
        cbv beta iota delta [combine pointer_members binary equality same_pointer sequel done peek]. go.
        rewrite same_place_cells. replace (Nat.eqb c z) with false by (symmetry; apply Nat.eqb_neq; exact Nz).
        tidy. go. exact H. }
  (* A node with a right child: the first node of that child. *)
  assert (Right : forall c g kc vc lc rc pc hc (R : list note -> tconfig -> Prop),
    lookup c B = Some (Cell g (node kc vc lc rc pc hc)) -> rc <> Leaf -> nodes_in B (Some c) rc ->
    Ret (leftmost rc) R -> reaches (TRunning prog Kf (at_ c)) R).
  { intros c g kc vc lc rc pc hc R Lc Nz Nr H. destruct rc as [|l1 z k1 v1 h1 r1]; [contradiction|].
    unfold prog, at_, Kf. go.
    eapply reach_called; [apply enters_114 | apply (first_does batch T C _ (S n) B m op q _ (Some c) Nr) |].
    intros ns h' x (-> & Ag & ->). destruct (aged_inv _ _ _ _ _ _ _ Ag) as (n' & Le & ->). tidy. go. apply H. lia. }
  assert (Main : forall u pu, nodes_in B pu u -> NoDup (cells u) -> forall j c, nth_error (cells u) j = Some c ->
    forall R : list note -> tconfig -> Prop,
      (forall b, nth_error (cells u) (S j) = Some b -> Ret (Some b) R -> reaches (TRunning prog Kf (at_ c)) R) /\
      (nth_error (cells u) (S j) = None -> forall x, top u = Some x ->
         reaches (TRunning body (TTurns body rest :: Kf) (at_ x)) R -> reaches (TRunning prog Kf (at_ c)) R)).
  { induction u as [|l IHl x kx vx hx rr IHr]; intros pu Nu NDu j c Ic R.
    - destruct j; discriminate.
    - destruct Nu as [[g Lx] [Nl Nr]]. cbn [cells] in *.
      assert (NDl : NoDup (cells l)) by (apply NoDup_app_remove_r in NDu; exact NDu).
      assert (NDr : NoDup (cells rr)) by (apply NoDup_app_remove_l in NDu; inversion NDu; assumption).
      destruct (Nat.lt_trichotomy j (List.length (cells l))) as [Lt|[Eq|Gt]].
      + rewrite nth_error_app1 in Ic by exact Lt.
        destruct (IHl (Some x) Nl NDl j c Ic R) as [In Last]. split.
        * intros b Sb Hret. destruct (Nat.eq_dec (S j) (List.length (cells l))) as [Eq|Ne].
          -- rewrite nth_error_app2 in Sb by lia. replace (S j - List.length (cells l)) with 0 in Sb by lia.
             cbn [nth_error] in Sb. injection Sb as <-.
             destruct l as [|l1 y ky vy hy r1]; [cbn in Lt; lia|].
             eapply Last; [apply nth_error_None; lia | reflexivity |].
             destruct Nl as [[gy Ly] _].
             eapply Leave; [exact Ly | right; do 8 eexists; split; [reflexivity|]; split; [exact Lx|]; split |].
             ++ intros Tr. apply (nodup_apart _ _ y NDu); [apply top_in; reflexivity | right; apply top_in; exact Tr].
             ++ intros z Tz. exact (top_live _ _ _ _ Nr Tz).
             ++ eapply Out; [exact Ly | exact Hret].
          -- rewrite nth_error_app1 in Sb by lia. exact (In b Sb Hret).
        * intros Nn. exfalso. apply nth_error_None in Nn. rewrite length_app in Nn. cbn [List.length] in Nn. lia.
      + subst j. rewrite nth_error_app2 in Ic by lia. rewrite Nat.sub_diag in Ic. cbn [nth_error] in Ic.
        injection Ic as <-. split.
        * intros b Sb Hret. rewrite nth_error_app2 in Sb by lia.
          replace (S (List.length (cells l)) - List.length (cells l)) with 1 in Sb by lia.
          change (nth_error (x :: cells rr) 1) with (nth_error (cells rr) 0) in Sb.
          rewrite <- leftmost_first in Sb.
          eapply Right; [exact Lx | | exact Nr |].
          -- intros ->. discriminate Sb.
          -- rewrite Sb. exact Hret.
        * intros Nn x' Tx H. cbn [top] in Tx. injection Tx as <-. rewrite nth_error_app2 in Nn by lia.
          replace (S (List.length (cells l)) - List.length (cells l)) with 1 in Nn by lia.
          change (nth_error (x :: cells rr) 1) with (nth_error (cells rr) 0) in Nn.
          destruct rr as [|l1 z k1 v1 h1 r1].
          -- eapply Enter; [exact Lx | exact H].
          -- exfalso. apply nth_error_None in Nn. cbn [cells] in Nn. rewrite length_app in Nn.
             cbn [List.length] in Nn. lia.
      + rewrite nth_error_app2 in Ic by lia.
        destruct (j - List.length (cells l)) as [|j'] eqn:Ej; [lia|]. cbn [nth_error] in Ic.
        destruct (IHr (Some x) Nr NDr j' c Ic R) as [In Last].
        assert (Sj : nth_error (cells l ++ x :: cells rr) (S j) = nth_error (cells rr) (S j')).
        { rewrite nth_error_app2 by lia. replace (S j - List.length (cells l)) with (S (S j')) by lia. reflexivity. }
        split.
        * intros b Sb Hret. rewrite Sj in Sb. exact (In b Sb Hret).
        * intros Nn x' Tx H. cbn [top] in Tx. injection Tx as <-. rewrite Sj in Nn.
          destruct rr as [|l1 z k1 v1 h1 r1]; [destruct j'; discriminate Ic|].
          eapply Last; [exact Nn | reflexivity |]. destruct Nr as [[gz Lz] _].
          eapply Up; [exact Lz | exact Lx | reflexivity | exact H]. }
  assert (Done : forall p (R : list note -> tconfig -> Prop), nth_error (cells t) (S i) = p -> Ret p R ->
    reaches (TRunning prog Kf (at_ a)) R).
  { intros p R Sp Hret. destruct (Main t None N ND i a Ia R) as [In Last]. destruct p as [b|].
    - exact (In b Sp Hret).
    - destruct t as [|l x kx vx hx rr]; [destruct i; discriminate Ia|].
      eapply Last; [exact Sp | reflexivity |]. destruct N as [[g Lx] _].
      eapply Leave; [exact Lx | left; reflexivity |]. eapply Out; [exact Lx | exact Hret]. }
  apply (Done _ _ eq_refl). intros n' Le. returns. split; [reflexivity|]. split; [apply aged_store; lia | reflexivity].
Qed.

(* ++it: the iterator is at the node after the one it was at. *)
Theorem next_does : forall batch T C A n B m op q ci gi t i a,
  lookup ci B = Some (Cell gi (iterator (Some a))) ->
  nodes_in B None t -> NoDup (cells t) -> nth_error (cells t) i = Some a ->
  does (code_125 batch T (kernel_ops batch T) (Slot (at_cell ci))) (HStore C (State A n) (State B m) op q)
    (fun ns h' x => ns = [] /\ x = Normal (HLoc (Slot (at_cell ci))) /\ exists n', n <= n' /\
       h' = HStore C (State A n')
              (State (update ci (Cell gi (iterator (nth_error (cells t) (S i)))) B) m) op q).
Proof.
  intros batch T C A n B m op q ci gi t i a Li N ND Ia k K. unfold code_125. open. go.
  eapply reach_called; [apply enters_115 | apply (successor_does batch T C A n B m op q t i a _ N ND Ia) |].
  - right. eexists. split; [reflexivity|]. split; [reflexivity|]. fetches.
  - intros ns h' x (-> & Ag & ->). destruct (aged_inv _ _ _ _ _ _ _ Ag) as (n' & Le & ->). tidy. go.
    returns. split; [reflexivity|]. split; [reflexivity|]. exists n'. split; [exact Le | reflexivity].
Qed.

(* find(key): down the tree by the answers of `Less{}`. Nothing is assumed
   of an order of the program: after each of its comparisons client code's
   part of the store is any, and the member is followed for every answer and
   for an exception. What the key's place holds is known only as far as X
   says, for every such part. Under std::less nothing runs between the reads
   of the key: the part of client code stays the one the member began with,
   so the key may lie in an object of the caller, and it is asked only there
   that the place holds one integer; the keys of the tree are integers of
   its kind. *)
Theorem find_does : forall batch T C A n B m op q cq gq t pt key (X : option value -> Prop),
  lookup cq B = Some (Cell gq (table_object t)) -> nodes_in B pt t -> outer n key ->
  (forall C', (i_order T = None -> C' = C) -> X (spot_fetch (HStore C' (State A n) (State B m) op q) key)) ->
  (i_order T = None -> exists c z,
     spot_fetch (HStore C (State A n) (State B m) op q) key = Some (VInt c z) /\
     is_seen key = false /\ kinded c t) ->
  otwp E kernel_table T (code_135 batch T (kernel_ops batch T) (Slot (at_cell cq)) key)
    (HStore C (State A n) (State B m) op q)
    (fun ms h' x =>
       blocks h' = State B m /\ memory (autos h') = A /\ n <= next (autos h') /\ operation h' = op /\
       asked h' = q /\ (i_order T = None -> client h' = C) /\
       match x with
       | Normal r => exists i f, descent key X t ms i f /\ r = HVal (iterator f)
       | Thrown e => refused key X t ms e
       end).
Proof.
  intros batch T C A n B m op q cq gq t pt key X Lq N Out HX Ord k K. unfold code_135. open.
  ogo1.
  lazymatch goal with |- opens _ _ _ (TRunning (?f ?k') _ _) _ =>
    replace (f k') with (k' (HVal (VPtr (option_map at_cell (top t))))) by (destruct t; reflexivity) end.
  tidy. ogo1. ogo1. ogo1.
  lazymatch goal with |- opens _ _ _ (TRunning (TLoop ?turn ?after) _ _) _ => set (body := turn); set (rest := after) end.
  ogo1. set (Kf := TAutomatic n :: K).
  assert (NatK : exists c z, i_order T = None ->
    spot_fetch (HStore C (State A n) (State B m) op q) key = Some (VInt c z) /\
    is_seen key = false /\ kinded c t).
  { destruct (i_order T) as [o|] eqn:Eo.
    - exists KBool, 0%Z. intros Hn. discriminate Hn.
    - destruct (Ord eq_refl) as (c & z & H). exists c, z. intros _. exact H. }
  destruct NatK as (c & z & NatK).
  assert (Key : forall C1 p n1, spot_fetch (HStore C1 (State ((n, Cell 0 (VPtr p)) :: A) n1) (State B m) op q) key
                               = spot_fetch (HStore C1 (State A n) (State B m) op q) key).
  { intros C1 p n1. exact (fetch_outer_pushed C1 A (State B m) op q n n1 n _ key Out (le_n n)). }
  assert (Walk : forall u pu, nodes_in B pu u -> (i_order T = None -> kinded c u) ->
    forall C1 (R : list mark -> tconfig -> Prop), (i_order T = None -> C1 = C) ->
    (forall ms i f C2 n2, descent key X u ms i f -> (i_order T = None -> C2 = C) -> S n <= n2 ->
       opens E kernel_table T
         (TRunning (rest match f with None => HNext | Some _ => HReturn (HVal (iterator f)) end) Kf
            (HStore C2 (State ((n, Cell 0 (VPtr (option_map at_cell f))) :: A) n2) (State B m) op q))
         (fun ms' => R (ms ++ ms'))) ->
    (forall ms e C2 p, refused key X u ms e -> i_order T <> None ->
       opens E kernel_table T
         (TUnwound e (TTurns body rest :: Kf)
            (HStore C2 (State ((n, Cell 0 (VPtr p)) :: A) (S n)) (State B m) op q))
         (fun ms' => R (ms ++ ms'))) ->
    opens E kernel_table T
      (TRunning body (TTurns body rest :: Kf)
         (HStore C1 (State ((n, Cell 0 (VPtr (option_map at_cell (top u)))) :: A) (S n)) (State B m) op q)) R).
  { induction u as [|l IHl x kx vx hx r IHr]; intros pu Nu Ku C1 R HC Fin Thr.
    - unfold body at 1, Kf. ogo. exact (Fin [] 0 None C1 (S n) (DLeaf key X) HC (le_n _)).
    - destruct Nu as [[g Lx] [Nl Nr]].
      assert (Kl : i_order T = None -> kinded c l /\ (exists zx, kx = VInt c zx) /\ kinded c r).
      { intros Hn. exact (kinded_branch _ _ _ _ _ _ _ (Ku Hn)). }
      unfold body at 1, Kf. ogo.
      lazymatch goal with |- opens _ _ _ (TRunning (order _ (HLoc _) (HLoc ?b) _) _ ?h) _ =>
        assert (Fb : spot_fetch h b = Some kx) by fetches end.
      apply opens_compare.
      + intros Hn. destruct (NatK Hn) as (Kc & Unseen & _). destruct (Kl Hn) as (_ & (zx & Ek) & _).
        exists c, z, zx. split; [rewrite Key, (HC Hn); exact Kc|]. split; [rewrite Fb, Ek; reflexivity|].
        split; [exact Unseen | reflexivity].
      + intros C2 answer HC2. rewrite Fb, Key. destruct answer; tidy; ogo.
        * lazymatch goal with |- opens _ _ _ (TRunning (?f ?k') _ _) _ =>
            replace (f k') with (k' (HVal (VPtr (option_map at_cell (top l))))) by (destruct l; reflexivity) end.
          tidy. ogo.
          apply (IHl (Some x) Nl (fun Hn => proj1 (Kl Hn)) C2 _ (fun Hn => eq_trans (HC2 Hn) (HC Hn))).
          -- intros ms i f C3 n3 D HC3 Le.
             apply (Fin (_ :: ms) i f C3 n3); [apply DLeft; [apply HX; same | exact D] | exact HC3 | exact Le].
          -- intros ms e C3 p Rf Hn.
             apply (Thr (_ :: ms) e C3 p); [apply RLeft; [apply HX; same | exact Rf] | exact Hn].
        * lazymatch goal with |- opens _ _ _ (TRunning (order _ (HLoc ?b) (HLoc _) _) _ ?h) _ =>
            assert (Fb2 : spot_fetch h b = Some kx) by fetches end.
          apply opens_compare.
          -- intros Hn. destruct (NatK Hn) as (Kc & Unseen & _). destruct (Kl Hn) as (_ & (zx & Ek) & _).
             exists c, zx, z. split; [rewrite Fb2, Ek; reflexivity|].
             split; [rewrite Key, (HC2 Hn), (HC Hn); exact Kc|].
             split; [reflexivity | exact Unseen].
          -- intros C3 answer HC3. rewrite Fb2, Key. destruct answer; tidy; ogo.
             ++ lazymatch goal with |- opens _ _ _ (TRunning (?f ?k') _ _) _ =>
                  replace (f k') with (k' (HVal (VPtr (option_map at_cell (top r))))) by (destruct r; reflexivity) end.
                tidy. ogo.
                apply (IHr (Some x) Nr (fun Hn => proj2 (proj2 (Kl Hn))) C3 _
                         (fun Hn => eq_trans (HC3 Hn) (eq_trans (HC2 Hn) (HC Hn)))).
                ** intros ms i f C4 n4 D HC4 Le.
                   apply (Fin (_ :: _ :: ms) (S (List.length (cells l)) + i) f C4 n4);
                     [apply DRight; [apply HX; same | apply HX; same | exact D] | exact HC4 | exact Le].
                ** intros ms e C4 p Rf Hn.
                   apply (Thr (_ :: _ :: ms) e C4 p);
                     [apply RRight; [apply HX; same | apply HX; same | exact Rf] | exact Hn].
             ++ eapply opens_called_twp;
                  [apply enters_121
                  | eapply (iterator_does E batch T C3 _ (S n) (State B m) op q); right; eexists;
                    split; [reflexivity|]; split; [cbn; lia|]; split; [reflexivity | fetches] |].
                intros ns h' xx (-> & Ag & ->). destruct (aged_inv _ _ _ _ _ _ _ Ag) as (n' & Le & ->).
                unfold iterator_at. tidy. ogo.
                apply (Fin [_; _] (List.length (cells l)) (Some x) C3 n');
                  [apply DHere; apply HX; same | exact (fun Hn => eq_trans (HC3 Hn) (eq_trans (HC2 Hn) (HC Hn))) | exact Le].
          -- intros C3 e Hn. apply (Thr [_; _] e C3 _); [apply RSecond; apply HX; same | exact Hn].
      + intros C2 e Hn. apply (Thr [_] e C2 _); [apply RFirst | exact Hn]. }
  apply (Walk t pt N (fun Hn => proj2 (proj2 (NatK Hn))) C _ (fun _ => eq_refl)).
  - intros ms i f C2 n2 D HC2 Le. destruct f as [x|].
    + unfold rest, Kf. tidy. ogo. oreturns. rewrite app_nil_r.
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn [autos next]; lia|]. split; [reflexivity|].
      split; [reflexivity|]. split; [exact HC2|]. exists i, (Some x). split; [exact D | reflexivity].
    + unfold rest, Kf. tidy. ogo.
      eapply opens_called_twp; [apply enters_134 | apply (end_does E batch T C2 _ n2 (State B m) op q) |].
      intros ns h' xx (-> & Ag & ->). destruct (aged_inv _ _ _ _ _ _ _ Ag) as (n' & Le' & ->).
      unfold iterator, iterator_at. tidy. ogo. oreturns. rewrite app_nil_r.
      split; [reflexivity|]. split; [reflexivity|]. split; [cbn [autos next]; lia|]. split; [reflexivity|].
      split; [reflexivity|]. split; [exact HC2|]. exists i, None. split; [exact D | reflexivity].
  - intros ms e C2 p Rf Hn. unfold Kf. ogo. apply OHere. eexists _, (Thrown e). split; [reflexivity|]. rewrite app_nil_r.
    split; [reflexivity|]. split; [reflexivity|]. split; [cbn [autos next]; lia|]. split; [reflexivity|].
    split; [reflexivity|]. split; [intros Hn'; contradiction|]. exact Rf.
Qed.
End Read.
