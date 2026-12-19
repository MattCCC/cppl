(* detail::OrderedTable from its source, run by NativeCxxHeap on the trees of
   ordered_table.hpp in kernel_program: the representation of a sorted row list
   by an AVL tree of nodes, each in a cell of its own, and the members proved
   against it. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer.
Import ListNotations.
Local Open Scope exec_scope.

Definition table_file : string := "kernel/include/cppl/kernel/ordered_table.hpp"%string.
Definition table_function (name : string) : positive := kernel_named table_file name 0.

Definition tb_height := Eval vm_compute in table_function "detail::OrderedTable::height".
Definition tb_iterator := Eval vm_compute in table_function "detail::OrderedTable::const_iterator::constructor".
Definition tb_empty := Eval vm_compute in table_function "detail::OrderedTable::empty".
Definition tb_end := Eval vm_compute in table_function "detail::OrderedTable::end".
Definition tb_tree_height := Eval vm_compute in table_function "detail::OrderedTable::tree_height".

Definition s_table := Eval vm_compute in kernel_sym "detail::OrderedTable".
Definition s_node := Eval vm_compute in kernel_sym "detail::OrderedTable::Node".
Definition s_iterator := Eval vm_compute in kernel_sym "detail::OrderedTable::const_iterator".
Definition s_root := Eval vm_compute in kernel_sym "root_".
Definition s_row := Eval vm_compute in kernel_sym "row".
Definition s_left := Eval vm_compute in kernel_sym "left".
Definition s_right := Eval vm_compute in kernel_sym "right".
Definition s_parent := Eval vm_compute in kernel_sym "parent".
Definition s_height := Eval vm_compute in kernel_sym "height".
Definition s_position := Eval vm_compute in kernel_sym "node_".

(* OrderedTable<Key, Value, Less> for key type tk, value type tv and Less{} = less. *)
Definition table_run (refuse : platform) (tk tv : rty) (less : precedes) : positive -> list rv -> exec rv :=
  heap_run kernel_names kernel_layout refuse [("Key"%string, tk); ("Value"%string, tv)] 1 less
    kernel_functions.
(* Less{} reaches at a larger depth what it reaches at a smaller one. *)
Definition steady (less : precedes) : Prop :=
  forall near far, near <= far -> forall a b, follows (fun _ => True) near far (less a b) (less a b).
(* A member function runs as its body, for a steady Less{} in the context. *)
Ltac table_enter i :=
  unfold table_run; match goal with S : steady ?less |- _ =>
    eapply (wp_heap_enter kernel_names kernel_layout _ _ _ less S kernel_functions i) end;
  [vm_compute; reflexivity|].
(* The same with the body c, a constant defined as Eval vm_compute in function_of i. *)
Ltac table_enter_as i c :=
  unfold table_run; match goal with S : steady ?less |- _ =>
    apply (wp_heap_enter kernel_names kernel_layout _ _ _ less S kernel_functions i c) end;
  [vm_compute; reflexivity|].

#[local] Arguments wp : simpl never.
#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments raise : simpl never.
#[local] Arguments undefined : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments peek : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments quiet : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments catching : simpl never.
#[local] Arguments with_cell : simpl never.
#[local] Arguments NativeCxxMachine.repeat : simpl never.
#[local] Arguments acquire : simpl never.
#[local] Arguments new_cell : simpl never.
#[local] Arguments free_cell : simpl never.
#[local] Arguments heap_run : simpl never.
#[local] Arguments binary : simpl never.
#[local] Arguments copy : simpl never.
#[local] Arguments into : simpl never.
#[local] Arguments truthy : simpl never.
#[local] Arguments local : simpl never.
#[local] Arguments htruth : simpl never.
#[local] Arguments hinto : simpl never.
#[local] Arguments put : simpl never.
#[local] Arguments drop : simpl never.
#[local] Arguments pointed : simpl never.
#[local] Arguments call_member : simpl never.
#[local] Arguments hmethod : simpl never.

(* The tree: each node has the cell a, the row (k, v) and its recorded height h. *)
Inductive tree : Type :=
| Leaf
| Branch (l : tree) (a : nat) (k v : value) (h : Z) (r : tree).

Definition owner_of (t : tree) : value := match t with Leaf => VUniq None | Branch _ a _ _ _ _ => owner a end.
Definition node (k v : value) (l r : tree) (parent : option nat) (h : Z) : value :=
  VObj s_node [(s_row, VPair k v); (s_left, owner_of l); (s_right, owner_of r);
               (s_parent, VPtr (option_map at_cell parent)); (s_height, VInt (KI 32) h)].
Fixpoint nodes_in (M : heap) (parent : option nat) (t : tree) : Prop :=
  match t with
  | Leaf => True
  | Branch l a k v h r =>
      (exists g, lookup a M = Some (Cell g (node k v l r parent h))) /\ nodes_in M (Some a) l /\ nodes_in M (Some a) r
  end.
Fixpoint cells (t : tree) : list nat := match t with Leaf => [] | Branch l a _ _ _ r => cells l ++ a :: cells r end.
Fixpoint rows (t : tree) : list (value * value) :=
  match t with Leaf => [] | Branch l _ k v _ r => rows l ++ (k, v) :: rows r end.
(* The levels of nodes in a tree: the depth delete needs. *)
Fixpoint levels (t : tree) : nat := match t with Leaf => 0 | Branch l _ _ _ _ r => S (Nat.max (levels l) (levels r)) end.
Lemma levels_left : forall l a k v h r, levels l < levels (Branch l a k v h r).
Proof. intros. cbn [levels]. lia. Qed.
Lemma levels_right : forall l a k v h r, levels r < levels (Branch l a k v h r).
Proof. intros. cbn [levels]. lia. Qed.
Definition depth (t : tree) : Z := match t with Leaf => 0 | Branch _ _ _ _ h _ => h end.
Fixpoint balanced (t : tree) : Prop :=
  match t with
  | Leaf => True
  | Branch l _ _ _ h r => balanced l /\ balanced r /\ h = (1 + Z.max (depth l) (depth r))%Z /\
                          (-1 <= depth l - depth r <= 1)%Z /\ (h < 2 ^ 31)%Z
  end.

(* Less{} decides a strict weak order ltb on the keys of dom, which are live values, without effects. *)
Record strict_weak (dom : value -> Prop) (less : precedes) (ltb : value -> value -> bool) : Prop := {
  order_proper : forall x, dom x -> proper x = true;
  order_pure : forall x y s, dom x -> dom y -> ends (less x y) s (Returned s (ltb x y));
  order_irreflexive : forall x, dom x -> ltb x x = false;
  order_transitive : forall x y z, dom x -> dom y -> dom z -> ltb x y = true -> ltb y z = true -> ltb x z = true;
  order_incomparable : forall x y z, dom x -> dom y -> dom z ->
    ltb x y = false -> ltb y x = false -> ltb y z = false -> ltb z y = false -> ltb x z = false /\ ltb z x = false }.

(* The table in cell a holds the rows of t: sorted by key, balanced, each node owned once. *)
Record table_holds (dom : value -> Prop) (ltb : value -> value -> bool) (M : heap) (a : nat) (t : tree) : Prop := {
  table_object : exists g, lookup a M = Some (Cell g (VObj s_table [(s_root, owner_of t)]));
  table_nodes : nodes_in M None t;
  table_owned : NoDup (a :: cells t);
  table_keys : Forall (fun row => dom (fst row)) (rows t);
  table_sorted : Sorted (fun x y => ltb (fst x) (fst y) = true) (rows t);
  table_balanced : balanced t }.

(* empty(): whether the root owns no node. *)
Theorem table_empty_spec : forall refuse tk tv less, steady less -> forall M n a t dom ltb,
  table_holds dom ltb M a t ->
  wp (table_run refuse tk tv less tb_empty [RLoc (at_cell a)])
     (fun s r => s = State M n /\ r = RVal (VBool match t with Leaf => true | Branch _ _ _ _ _ _ => false end))
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb H.
  destruct (table_object _ _ _ _ _ H) as [g L].
  table_enter tb_empty. cbn. go.
  unfold htruth. cbn. go. unfold truthy. destruct t as [|l b k v h r]; cbn; go; apply wp_hinto_value; cbn; go; auto.
Qed.

(* height(n): the recorded height of the node n owns, or 0. *)
Theorem table_height_spec : forall refuse tk tv less, steady less -> forall M n q t parent,
  fetch M q = Some (owner_of t) -> nodes_in M parent t -> (0 <= depth t < 2 ^ 31)%Z ->
  wp (table_run refuse tk tv less tb_height [RLoc q])
     (fun s r => s = State M n /\ r = RVal (VInt (KI 32) (depth t))) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n q t parent F N D.
  table_enter tb_height. cbn. go.
  unfold htruth. cbn. go. destruct t as [|l b k v h r]; (eapply wp_load; [exact F | reflexivity |]); unfold truthy; cbn; go.
  - try apply wp_hinto_value. cbn. go. auto.
  - destruct N as [[g L] _]. eapply wp_load; [exact F | reflexivity |]. cbn. go.
    unfold pointed. cbn. go. try (apply wp_copy_any; unfold copied; cbn); go. try apply wp_hinto_value. cbn. go.
    rewrite convert_in_kind by (apply in_range; cbn in D |- *; lia). auto.
Qed.

Lemma depth_nonneg : forall t, balanced t -> (0 <= depth t)%Z.
Proof.
  induction t as [|l IHl a k v h r IHr]; intros B; [cbn; lia|]. destruct B as [Bl [_ [E _]]].
  specialize (IHl Bl). change (0 <= h)%Z. rewrite E. pose proof (Z.le_max_l (depth l) (depth r)). lia.
Qed.
Lemma depth_word : forall t, balanced t -> (0 <= depth t < 2 ^ 31)%Z.
Proof. intros t B. split; [exact (depth_nonneg t B)|]. destruct t; [cbn; lia | destruct B as [_ [_ [_ [_ Hh]]]]; exact Hh]. Qed.

(* tree_height(): height(root_). *)
Theorem table_tree_height_spec : forall refuse tk tv less, steady less -> forall M n a t dom ltb,
  table_holds dom ltb M a t ->
  wp (table_run refuse tk tv less tb_tree_height [RLoc (at_cell a)])
     (fun s r => s = State M n /\ r = RVal (VInt (KI 32) (depth t))) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb H.
  destruct (table_object _ _ _ _ _ H) as [g L]. pose proof (table_nodes _ _ _ _ _ H) as N.
  pose proof (depth_word _ (table_balanced _ _ _ _ _ H)) as D.
  table_enter tb_tree_height. cbn. go.
  eapply wp_mono; [exact (table_height_spec refuse tk tv less St M n (member (at_cell a) s_root) t None
                            ltac:(rewrite (fetch_field _ _ _ _ _ _ L); reflexivity) N D) | | intros ? ? []].
  intros s r [-> ->]. go. try apply wp_hinto_value. cbn. go. rewrite convert_in_kind by (apply in_range; cbn in D |- *; lia). auto.
Qed.

(* const_iterator(n): the iterator at n. *)
Theorem table_iterator_spec : forall refuse tk tv less, steady less -> forall M n o,
  wp (table_run refuse tk tv less tb_iterator [RVal (VPtr o)])
     (fun s r => memory s = M /\ r = RVal (VObj s_iterator [(s_position, VPtr o)])) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n o.
  table_enter tb_iterator. cbn. go.
  apply wp_cell. cbn. go.
  eapply wp_hinto_pointer; [fetch_tac|]. cbn. go.
  eapply wp_store; [eapply assign_field; [look; reflexivity | reflexivity]|].
  rewrite update_cons_ne by lia. rewrite update_cons_eq. cbn. go. apply wp_unwinding. go. cbn. go.
  eapply wp_peek; [fetch_tac|]. go. cbn. repeat split.
Qed.

(* end(): the iterator past the last row. *)
Theorem table_end_spec : forall refuse tk tv less, steady less -> forall M n a,
  wp (table_run refuse tk tv less tb_end [RLoc (at_cell a)])
     (fun s r => memory s = M /\ r = RVal (VObj s_iterator [(s_position, VPtr None)])) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a.
  table_enter tb_end. cbn. go.
  eapply wp_mono; [exact (table_iterator_spec refuse tk tv less St M n None) | | intros ? ? []].
  intros [M1 n1] r [E ->]. cbn in E. subst M1. go. try apply wp_hinto_value. cbn. go. auto.
Qed.

(* const_iterator(n) from a pointer held in q. *)
Lemma fetch_below : forall n M q v, below n M -> fetch M q = Some v -> root q < n.
Proof.
  intros n M q v B F. unfold fetch in F. destruct (lookup (root q) M) as [c|] eqn:E; [|discriminate].
  exact (lookup_below _ _ _ _ B E).
Qed.

Theorem table_iterator_at_spec : forall refuse tk tv less, steady less -> forall M n q o,
  fetch M q = Some (VPtr o) -> below n M ->
  wp (table_run refuse tk tv less tb_iterator [RLoc q])
     (fun s r => memory s = M /\ r = RVal (VObj s_iterator [(s_position, VPtr o)])) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n q o F B. pose proof (fetch_below _ _ _ _ B F) as Bq.
  table_enter tb_iterator. cbn. go.
  apply wp_cell. cbn. go.
  eapply wp_hinto_pointer; [rewrite fetch_cons_other by lia; exact F|]. cbn. go.
  eapply wp_hinto_pointer; [fetch_tac|]. cbn. go.
  eapply wp_store; [eapply assign_field; [look; reflexivity | reflexivity]|].
  rewrite update_cons_ne by lia. rewrite update_cons_eq. cbn. go. apply wp_unwinding. go. cbn. go.
  eapply wp_peek; [fetch_tac|]. go. cbn. repeat split.
Qed.

Definition tb_find := Eval vm_compute in table_function "detail::OrderedTable::find".

Definition top (t : tree) : option nat := match t with Leaf => None | Branch _ a _ _ _ _ => Some a end.
(* The descent of find: left while the key is before the node's, right while after. *)
Fixpoint search (ltb : value -> value -> bool) (x : value) (t : tree) : option nat :=
  match t with
  | Leaf => None
  | Branch l a k _ _ r => if ltb x k then search ltb x l else if ltb k x then search ltb x r else Some a
  end.

Lemma wp_get : forall M q t (Q : state -> rv -> Prop) E n,
  fetch M q = Some (owner_of t) -> Q (State M n) (RVal (VPtr (option_map at_cell (top t)))) ->
  wp (hmethod "get" (RLoc q) []) Q E (State M n).
Proof.
  intros. unfold hmethod. apply wp_chain. eapply wp_read_place; [exact H | destruct t; reflexivity |].
  destruct t; cbn; apply wp_ret; exact H0.
Qed.
Lemma wp_less : forall dom less ltb x y (Q : state -> bool -> Prop) E s,
  strict_weak dom less ltb -> dom x -> dom y -> Q s (ltb x y) -> wp (less x y) Q E s.
Proof. intros. exists (Returned s (ltb x y)). split; [exact (order_pure _ _ _ H x y s H0 H1) | exact H2]. Qed.
Lemma wp_hassign_pointer_value : forall layout refuse M p v o M' (Q : state -> rv -> Prop) E n,
  fetch M p = Some (VPtr o) -> assign false M p (VPtr v) = Some M' ->
  Q (State M' n) (RLoc p) -> wp (hassign layout refuse p (RVal (VPtr v))) Q E (State M n).
Proof.
  intros. unfold hassign, hobtain, obtain. apply wp_chain_ret. apply wp_chain. eapply wp_peek; [exact H |].
  cbv beta iota. apply wp_chain. eapply wp_store_pointer; [exact H | exact H0 |]. apply wp_ret. exact H1.
Qed.
Lemma wp_pointed_cell : forall c (Q : state -> place -> Prop) E s, Q s (at_cell c) -> wp (pointed (VPtr (Some (at_cell c)))) Q E s.
Proof. intros. unfold pointed, at_cell. apply wp_ret. exact H. Qed.
Lemma wp_htruth_pointer : forall M p o (Q : state -> bool -> Prop) E n,
  fetch M p = Some (VPtr o) -> Q (State M n) (match o with Some _ => true | None => false end) ->
  wp (htruth (RLoc p)) Q E (State M n).
Proof. intros. unfold htruth. apply wp_chain. eapply wp_read_place; [exact H | reflexivity |]. apply wp_ret. exact H0. Qed.
Ltac tgo1 :=
  lazymatch goal with
  | |- wp (pointed (VPtr (Some (at_cell _)))) _ _ _ => apply wp_pointed_cell
  | |- wp (htruth (RLoc _)) _ _ _ => eapply wp_htruth_pointer; [fetch_tac |]
  | _ => go1
  end.
Ltac tgo := repeat (tgo1; cbn).

Theorem table_find_search : forall refuse tk tv less, steady less -> forall M n a t dom ltb q x,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> fetch M q = Some x -> dom x -> below n M ->
  wp (table_run refuse tk tv less tb_find [RLoc (at_cell a); RLoc q])
     (fun s r => memory s = M /\ r = RVal (VObj s_iterator [(s_position, VPtr (option_map at_cell (search ltb x t)))]))
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb q x SW H F Dx B. pose proof (fetch_below _ _ _ _ B F) as Bq.
 
  destruct (table_object _ _ _ _ _ H) as [g L].
  table_enter tb_find. cbn. tgo.
  eapply wp_get; [rewrite (fetch_field _ _ _ _ _ _ L); reflexivity |]. cbn. tgo.
  apply wp_repeat with (k := levels t) (I := fun k s => exists u par, k = levels u /\ s = State ((n, Cell 0 (VPtr (option_map at_cell (top u)))) :: M) (S n) /\
     nodes_in M par u /\ Forall (fun row => dom (fst row)) (rows u) /\ search ltb x u = search ltb x t).
  - exists t, None. split; [reflexivity|]. split; [reflexivity|]. split; [exact (table_nodes _ _ _ _ _ H)|].
    split; [exact (table_keys _ _ _ _ _ H) | reflexivity].
  - intros k s [u [par [-> [-> [Nu [Ku Su]]]]]]. tgo. destruct u as [|l c k v h r]; cbn; tgo.
    + cbn in Su. assert (An : a < n) by exact (lookup_below _ _ _ _ B L).
      eapply wp_member; [fetch_tac |]. cbn.
      eapply wp_mono; [exact (table_end_spec refuse tk tv less St _ (S n) a) | | intros ? ? []].
      intros [M1 n1] r [E ->]. cbn in E. subst M1. tgo. apply wp_hinto_value. cbn. tgo.
      split; [reflexivity|]. tgo. cbn. split; [reflexivity|]. rewrite <- Su. reflexivity.
    + assert (Dk : dom k) by (rewrite Forall_forall in Ku; apply (Ku (k, v)); cbn; apply in_or_app; right; left; reflexivity).
      cbn in Ku. apply Forall_app in Ku. destruct Ku as [Kl Kr]. inversion Kr as [|? ? _ Kr']. subst.
      destruct Nu as [[gc Lc] [Nl Nr]]. assert (Cn : c < n) by exact (lookup_below _ _ _ _ B Lc).
      cbn in Su.
      eapply wp_load; [cbn [memory]; rewrite fetch_cons_other by lia; exact F | exact (order_proper _ _ _ SW x Dx) |]. cbn. tgo.
      eapply wp_load; [fetch_tac | exact (order_proper _ _ _ SW k Dk) |]. cbn. tgo.
      eapply (wp_less dom); [exact SW | exact Dx | exact Dk |]. cbn. tgo.
      destruct (ltb x k) eqn:E1; cbn; tgo.
      * eapply (wp_get _ _ l); [fetch_tac |]. cbn. tgo.
        eapply wp_hassign_pointer_value; [fetch_tac | apply assign_cell_here |]. cbn. tgo.
        exists (levels l). split; [lia|]. exists l, (Some c). split; [reflexivity|]. split; [reflexivity|]. split; [exact Nl|]. split; [exact Kl|]. rewrite <- Su; cbn; rewrite ?E1; reflexivity.
      * eapply wp_load; [fetch_tac | exact (order_proper _ _ _ SW k Dk) |]. cbn. tgo.
        eapply wp_load; [cbn [memory]; rewrite fetch_cons_other by lia; exact F | exact (order_proper _ _ _ SW x Dx) |]. cbn. tgo.
        eapply (wp_less dom); [exact SW | exact Dk | exact Dx |]. cbn. tgo.
        destruct (ltb k x) eqn:E2; cbn; tgo.
        -- eapply (wp_get _ _ r); [fetch_tac |]. cbn. tgo.
           eapply wp_hassign_pointer_value; [fetch_tac | apply assign_cell_here |]. cbn. tgo.
           exists (levels r). split; [lia|]. exists r, (Some c). split; [reflexivity|]. split; [reflexivity|]. split; [exact Nr|]. split; [exact Kr'|]. rewrite <- Su; cbn; rewrite ?E1, ?E2; reflexivity.
        -- assert (Fn : fetch ((n, Cell 0 (VPtr (Some (at_cell c)))) :: M) (at_cell n) = Some (VPtr (Some (at_cell c))))
             by fetch_tac.
           assert (Bn : below (S n) ((n, Cell 0 (VPtr (Some (at_cell c)))) :: M))
             by (apply below_cons; [eapply below_later; [exact B | lia] | lia]).
           eapply wp_mono; [exact (table_iterator_at_spec refuse tk tv less St _ (S n) _ _ Fn Bn) | | intros ? ? []].
           intros [M1 n1] r0 [E ->]. cbn in E. subst M1. tgo. apply wp_hinto_value. cbn. tgo.
           split; [reflexivity|]. tgo. split; [reflexivity|]. rewrite <- Su; cbn; rewrite ?E1, ?E2; reflexivity.
Qed.

(* position of NativeCxxMachine, for a Less{} that decides ltb. *)
Fixpoint locate (ltb : value -> value -> bool) (x : value) (rs : list (value * value)) (i : nat) : nat * bool :=
  match rs with
  | [] => (i, false)
  | (k, _) :: rs => if ltb k x then locate ltb x rs (S i) else (i, negb (ltb x k))
  end.
Definition before (ltb : value -> value -> bool) (a b : value * value) : Prop := ltb (fst a) (fst b) = true.

Lemma wp_position : forall dom less ltb x rs i s, strict_weak dom less ltb -> dom x ->
  Forall (fun row => dom (fst row)) rs ->
  wp (position less x rs i) (fun t r => t = s /\ r = locate ltb x rs i) (fun _ _ => False) s.
Proof.
  intros dom less ltb x rs. induction rs as [|[k v] rs IH]; intros i s SW Dx D; [apply wp_ret; split; reflexivity|].
  inversion D as [|? ? Dk D']; subst. cbn in Dk. cbn [position locate].
  apply wp_chain. eapply (wp_less dom); [exact SW | exact Dk | exact Dx |]. destruct (ltb k x); [exact (IH (S i) s SW Dx D')|].
  apply wp_chain. eapply (wp_less dom); [exact SW | exact Dx | exact Dk |]. apply wp_ret. split; reflexivity.
Qed.
Lemma position_locate : forall dom less ltb x rs i s, strict_weak dom less ltb -> dom x ->
  Forall (fun row => dom (fst row)) rs -> ends (position less x rs i) s (Returned s (locate ltb x rs i)).
Proof.
  intros dom less ltb x rs i s SW Dx D.
  destruct (wp_position dom less ltb x rs i s SW Dx D) as [[t r| | |] [R H]]; try contradiction.
  destruct H as [-> ->]. exact R.
Qed.

Lemma order_asymmetric : forall dom less ltb a b, strict_weak dom less ltb -> dom a -> dom b ->
  ltb a b = true -> ltb b a = false.
Proof.
  intros dom less ltb a b SW Da Db E. destruct (ltb b a) eqn:F; [|reflexivity].
  pose proof (order_transitive _ _ _ SW a b a Da Db Da E F). rewrite (order_irreflexive _ _ _ SW a Da) in H. discriminate.
Qed.
(* Before a key equivalent to x is before x. *)
Lemma order_before_equivalent : forall dom less ltb a k x, strict_weak dom less ltb -> dom a -> dom k -> dom x ->
  ltb a k = true -> ltb x k = false -> ltb k x = false -> ltb a x = true.
Proof.
  intros dom less ltb a k x SW Da Dk Dx Ak Xk Kx. destruct (ltb a x) eqn:Ax; [reflexivity|].
  destruct (ltb x a) eqn:Xa.
  - rewrite (order_transitive _ _ _ SW x a k Dx Da Dk Xa Ak) in Xk. discriminate.
  - destruct (order_incomparable _ _ _ SW a x k Da Dx Dk Ax Xa Xk Kx) as [F _]. rewrite F in Ak. discriminate.
Qed.

Lemma sorted_head : forall dom less ltb L a, strict_weak dom less ltb -> dom (fst a) ->
  Forall (fun row => dom (fst row)) L -> Sorted (before ltb) L -> HdRel (before ltb) a L -> Forall (before ltb a) L.
Proof.
  intros dom less ltb L. induction L as [|b L IH]; intros a SW Da D S Hd; [constructor|].
  inversion D as [|? ? Db D']; subst. apply HdRel_inv in Hd. apply Sorted_inv in S. destruct S as [S Hb].
  constructor; [exact Hd|]. pose proof (IH b SW Db D' S Hb) as F.
  rewrite Forall_forall in F, D' |- *. intros c Hc. exact (order_transitive _ _ _ SW _ _ _ Da Db (D' c Hc) Hd (F c Hc)).
Qed.
Lemma sorted_strongly : forall dom less ltb L, strict_weak dom less ltb ->
  Forall (fun row => dom (fst row)) L -> Sorted (before ltb) L -> StronglySorted (before ltb) L.
Proof.
  intros dom less ltb L SW. induction L as [|a L IH]; intros D S; [constructor|].
  inversion D as [|? ? Da D']; subst. apply Sorted_inv in S. destruct S as [S Hd].
  constructor; [exact (IH D' S) | exact (sorted_head _ _ _ _ _ SW Da D' S Hd)].
Qed.
Lemma strongly_app : forall (R : value * value -> value * value -> Prop) L1 L2, StronglySorted R (L1 ++ L2) ->
  StronglySorted R L1 /\ StronglySorted R L2 /\ Forall (fun a => Forall (R a) L2) L1.
Proof.
  intros R L1. induction L1 as [|a L1 IH]; intros L2 S; [split; [constructor | split; [exact S | constructor]]|].
  apply StronglySorted_inv in S. destruct S as [S F]. destruct (IH L2 S) as [S1 [S2 F2]].
  apply Forall_app in F. destruct F as [F1 F3]. split; [constructor; assumption|]. split; [exact S2|]. constructor; assumption.
Qed.

Lemma locate_app : forall ltb x L1 L2 i, locate ltb x (L1 ++ L2) i =
  if Nat.eqb (fst (locate ltb x L1 i)) (i + List.length L1) then locate ltb x L2 (i + List.length L1) else locate ltb x L1 i.
Proof.
  intros ltb x L1. induction L1 as [|[k v] L1 IH]; intros L2 i.
  - cbn. rewrite Nat.add_0_r, Nat.eqb_refl. reflexivity.
  - cbn. destruct (ltb k x).
    + rewrite IH. replace (S i + List.length L1) with (i + S (List.length L1)) by lia. reflexivity.
    + cbn. replace (Nat.eqb i (i + S (List.length L1))) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
Qed.
Lemma locate_all_before : forall ltb x L i, Forall (fun row => ltb (fst row) x = true) L ->
  locate ltb x L i = (i + List.length L, false).
Proof.
  intros ltb x L. induction L as [|[k v] L IH]; intros i F; [cbn; rewrite Nat.add_0_r; reflexivity|].
  inversion F as [|? ? Fk F']; subst. cbn in Fk. cbn. rewrite Fk, IH by exact F'. f_equal. lia.
Qed.
Lemma cells_length : forall t, List.length (cells t) = List.length (rows t).
Proof. induction t as [|l IHl a k v h r IHr]; [reflexivity|]. cbn. rewrite !length_app. cbn. lia. Qed.

(* The node find reaches is the one at the position of the key's row. *)
Lemma search_locate : forall dom less ltb x t i, strict_weak dom less ltb -> dom x ->
  Forall (fun row => dom (fst row)) (rows t) -> StronglySorted (before ltb) (rows t) ->
  match search ltb x t with
  | Some c => exists m, locate ltb x (rows t) i = (i + m, true) /\ nth_error (cells t) m = Some c
  | None => snd (locate ltb x (rows t) i) = false
  end.
Proof.
  intros dom less ltb x t. induction t as [|l IHl c k v h r IHr]; intros i SW Dx D So; [reflexivity|].
  cbn [rows] in D, So. apply Forall_app in D. destruct D as [Dl Dkr]. inversion Dkr as [|? ? Dk Dr]; subst. cbn in Dk.
  destruct (strongly_app _ _ _ So) as [Sl [Skr Fl]]. apply StronglySorted_inv in Skr. destruct Skr as [Sr Fr].
  assert (Lk : Forall (fun row => ltb (fst row) k = true) (rows l)).
  { rewrite Forall_forall in Fl, Dl |- *. intros row Hr. specialize (Fl row Hr). inversion Fl. assumption. }
  pose proof (cells_length l) as Cl.
  cbn [search rows cells]. rewrite locate_app.
  destruct (ltb x k) eqn:E1.
  - specialize (IHl i SW Dx Dl Sl). destruct (search ltb x l) as [c'|].
    + destruct IHl as [m [Lm Nm]]. assert (Mm : m < List.length (rows l)) by (rewrite <- Cl; apply nth_error_Some; congruence).
      rewrite Lm. cbn [fst]. replace (Nat.eqb (i + m) (i + List.length (rows l))) with false by (symmetry; apply Nat.eqb_neq; lia).
      exists m. split; [reflexivity|]. rewrite nth_error_app1 by lia. exact Nm.
    + destruct (locate ltb x (rows l) i) as [j b] eqn:Ej. cbn in IHl |- *. subst b.
      destruct (Nat.eqb j (i + List.length (rows l))); [|reflexivity].
      cbn. rewrite (order_asymmetric _ _ _ _ _ SW Dx Dk E1), E1. reflexivity.
  - assert (Bl : forall row, In row (rows l) -> dom (fst row)) by (rewrite Forall_forall in Dl; exact Dl).
    destruct (ltb k x) eqn:E2.
    + rewrite locate_all_before.
      2: { rewrite Forall_forall in Lk |- *. intros row Hr. exact (order_transitive _ _ _ SW _ _ _ (Bl row Hr) Dk Dx (Lk row Hr) E2). }
      cbn [fst]. rewrite Nat.eqb_refl. cbn. rewrite E2. specialize (IHr (S (i + List.length (rows l))) SW Dx Dr Sr).
      destruct (search ltb x r) as [c'|].
      * destruct IHr as [m [Lm Nm]]. exists (List.length (rows l) + S m). split; [rewrite Lm; f_equal; lia|].
        rewrite nth_error_app2 by lia. rewrite Cl, Nat.add_comm, Nat.add_sub. exact Nm.
      * exact IHr.
    + rewrite locate_all_before.
      2: { rewrite Forall_forall in Lk |- *. intros row Hr. exact (order_before_equivalent _ _ _ _ _ _ SW (Bl row Hr) Dk Dx (Lk row Hr) E1 E2). }
      cbn [fst]. rewrite Nat.eqb_refl. cbn. rewrite E2, E1. exists (List.length (rows l)). split; [reflexivity|].
      rewrite nth_error_app2 by lia. rewrite Cl, Nat.sub_diag. reflexivity.
Qed.

(* find(key) is map_find on the rows: the node of the row at the key's position, else end(). *)
Theorem table_find_spec : forall refuse tk tv less, steady less -> forall M n a t dom ltb q x,
  strict_weak dom less ltb -> table_holds dom ltb M a t -> fetch M q = Some x -> dom x -> below n M ->
  wp (table_run refuse tk tv less tb_find [RLoc (at_cell a); RLoc q])
     (fun s r => memory s = M /\ forall s0, exists i found,
        ends (position less x (rows t) 0) s0 (Returned s0 (i, found)) /\
        r = RVal (VObj s_iterator [(s_position, VPtr (if found then option_map at_cell (nth_error (cells t) i) else None))]))
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb q x SW H F Dx B.
  eapply wp_mono; [exact (table_find_search refuse tk tv less St M n a t dom ltb q x SW H F Dx B) | | auto].
  intros s r [Ms ->]. split; [exact Ms|]. intros s0.
  pose proof (table_keys _ _ _ _ _ H) as D.
  pose proof (search_locate dom less ltb x t 0 SW Dx D (sorted_strongly _ _ _ _ SW D (table_sorted _ _ _ _ _ H))) as E.
  pose proof (position_locate dom less ltb x (rows t) 0 s0 SW Dx D) as Ps.
  destruct (search ltb x t) as [c|].
  - destruct E as [m [Lm Nm]]. exists m, true. rewrite Lm in Ps. split; [exact Ps|]. rewrite Nm. reflexivity.
  - destruct (locate ltb x (rows t) 0) as [i found] eqn:El. cbn in E. subst found. exists i, false. split; [exact Ps | reflexivity].
Qed.

(* The cells left when the nodes of t are freed in the order ~Node runs: right, left, then the node. *)
Fixpoint dropped (t : tree) (M : heap) : heap :=
  match t with Leaf => M | Branch l a _ _ _ r => drop a (dropped l (dropped r M)) end.

Lemma lookup_dropped_other : forall t M c, ~ In c (cells t) -> lookup c (dropped t M) = lookup c M.
Proof.
  induction t as [|l IHl a k v h r IHr]; intros M c N; [reflexivity|]. cbn in N |- *.
  rewrite lookup_drop_other by (intros ->; apply N; apply in_or_app; right; left; reflexivity).
  rewrite IHl by (intros I; apply N; apply in_or_app; left; exact I).
  apply IHr. intros I. apply N. apply in_or_app. right. right. exact I.
Qed.
Lemma nodes_in_frame : forall t M M' p, (forall c, In c (cells t) -> lookup c M' = lookup c M) ->
  nodes_in M p t -> nodes_in M' p t.
Proof.
  induction t as [|l IHl a k v h r IHr]; intros M M' p F N; [exact I|]. cbn in N |- *.
  destruct N as [[g L] [Nl Nr]]. split; [|split].
  - exists g. rewrite F by (apply in_or_app; right; left; reflexivity). exact L.
  - eapply IHl; [|exact Nl]. intros c I. apply F. apply in_or_app. left. exact I.
  - eapply IHr; [|exact Nr]. intros c I. apply F. apply in_or_app. right. right. exact I.
Qed.
Lemma nodup_app_left : forall (l1 l2 : list nat), NoDup (l1 ++ l2) -> NoDup l1.
Proof.
  induction l1 as [|x l1 IH]; intros l2 U; [constructor|]. inversion U as [|? ? Nx U']; subst.
  constructor; [intros I; apply Nx; apply in_or_app; left; exact I | exact (IH l2 U')].
Qed.
Lemma nodup_app_right : forall (l1 l2 : list nat), NoDup (l1 ++ l2) -> NoDup l2.
Proof. induction l1 as [|x l1 IH]; intros l2 U; [exact U|]. inversion U; subst. eauto. Qed.
Lemma nodup_app_apart : forall (l1 l2 : list nat) c, NoDup (l1 ++ l2) -> In c l1 -> ~ In c l2.
Proof.
  induction l1 as [|x l1 IH]; intros l2 c U I J; [destruct I|]. inversion U as [|? ? Nx U']; subst.
  destruct I as [<-|I]; [apply Nx; apply in_or_app; right; exact J | exact (IH l2 c U' I J)].
Qed.
Lemma delete_plain : forall d v, (forall o, v <> VUniq o) -> delete d v = ret tt.
Proof. intros d v H. destruct v; try (destruct d; reflexivity). exfalso. eapply H. reflexivity. Qed.
Lemma delete_none : forall d, delete d (VUniq None) = ret tt.
Proof. destruct d; reflexivity. Qed.

(* Deleting at a depth past the tree's levels frees each node once and nothing else. *)
Lemma delete_tree_at : forall t d M n parent (Q : state -> unit -> Prop) E,
  levels t <= d -> nodes_in M parent t -> NoDup (cells t) -> Q (State (dropped t M) n) tt ->
  wp (delete d (owner_of t)) Q E (State M n).
Proof.
  induction t as [|l IHl a k v h r IHr]; intros d M n parent Q E Lv N U HQ.
  - cbn [owner_of]. rewrite delete_none. apply wp_ret. exact HQ.
  - destruct d as [|d]; [cbn [levels] in Lv; lia|]. cbn [levels] in Lv.
    assert (Lvl : levels l <= d) by lia. assert (Lvr : levels r <= d) by lia.
    destruct N as [[g L] [Nl Nr]]. cbn [cells] in U.
    pose proof (NoDup_remove_1 _ _ _ U) as U'. pose proof (NoDup_remove_2 _ _ _ U) as Na. rewrite in_app_iff in Na.
    pose proof (nodup_app_left _ _ U') as Ul. pose proof (nodup_app_right _ _ U') as Ur.
    change (owner_of (Branch l a k v h r)) with (VUniq (Some (VPtr (Some (Place a None []))))).
    cbn [delete]. apply wp_chain. eapply wp_load; [exact (fetch_cell _ _ _ _ L) | reflexivity |].
    unfold node. cbn [rev app].
    rewrite (delete_plain d (VInt (KI 32) h)), (delete_plain d (VPtr (option_map at_cell parent))),
      (delete_plain d (VPair k v)) by (intros ? ?; discriminate).
    go. eapply (IHr d M n (Some a)); [exact Lvr | exact Nr | exact Ur |]. go.
    eapply (IHl d (dropped r M) n (Some a)); [exact Lvl | | exact Ul |].
    { eapply nodes_in_frame; [|exact Nl]. intros c I. apply lookup_dropped_other. exact (nodup_app_apart _ _ _ U' I). }
    go. eapply wp_free_drop; [| exact HQ].
    rewrite lookup_dropped_other by (intros I; apply Na; left; exact I).
    rewrite lookup_dropped_other by (intros I; apply Na; right; exact I). exact L.
Qed.
(* Destroying a unique_ptr to the tree, as ~OrderedTable does with root_, frees each node once and nothing else. *)
Theorem delete_tree_spec : forall t M n parent (Q : state -> unit -> Prop) E,
  nodes_in M parent t -> NoDup (cells t) -> Q (State (dropped t M) n) tt ->
  wp (deleting (owner_of t)) Q E (State M n).
Proof.
  intros t M n parent Q E N U HQ.
  destruct (delete_tree_at t (levels t) M n parent Q E (le_n _) N U HQ) as [o [[m R] H]].
  exists o. split; [|exact H]. exists (Nat.max (levels t) m). intros d L. unfold deleting.
  pose proof (follows_delete_at (fun _ => True) d d (le_n d) (levels t) d (owner_of t) ltac:(lia) (State M n)) as F.
  rewrite (R d ltac:(lia)) in F. destruct o; [exact F | exact (proj1 F) | exact F | exact F].
Qed.

Definition tb_move_assign := Eval vm_compute in kernel_named table_file "detail::OrderedTable::operator=" 1.

(* Comparing two non-null pointers checks each address in the calling
   store. The table object supplies its own cell at assignment sites. *)
Definition cell_present (s : state) (a : nat) : Prop := exists c, lookup a (memory s) = Some c.
Lemma compare_cells : forall s a b d, cell_present s a -> cell_present s b ->
  same_pointer (Some (at_cell a)) (Some (at_cell b)) d s = Some (Returned s (Nat.eqb a b)).
Proof.
  intros s a b d [[ga va] A] [[gb vb] B].
  unfold same_pointer, chain, peek. rewrite (fetch_cell _ _ _ _ A), (fetch_cell _ _ _ _ B).
  unfold ret, same_place, at_cell. cbn. rewrite andb_true_r. reflexivity.
Qed.
Lemma wp_compare_cells : forall refuse a b (Q : state -> value -> Prop) E s,
  cell_present s a -> cell_present s b ->
  Q s (VBool (negb (Nat.eqb a b))) -> wp (binary refuse BNe (VPtr (Some (at_cell a))) (VPtr (Some (at_cell b)))) Q E s.
Proof.
  intros refuse a b Q E s A B H. apply (wp_now _ _ s (VBool (negb (Nat.eqb a b)))); [|exact H]. intros d.
  change (chain (same_pointer (Some (at_cell a)) (Some (at_cell b))) (fun x => ret (VBool (negb x))) d s = Some (Returned s (VBool (negb (Nat.eqb a b))))).
  unfold chain. rewrite (compare_cells _ _ _ d A B). reflexivity.
Qed.
Lemma wp_this : forall a (Q : state -> rv -> Prop) E s,
  Q s (RLoc (at_cell a)) -> wp (dereference_heap (RVal (VPtr (Some (at_cell a))))) Q E s.
Proof. intros. unfold dereference_heap. apply wp_chain_ret. cbn. apply wp_chain. apply wp_pointed_cell. apply wp_ret. exact H. Qed.

(* The memory after root_ = std::move(other.root_): other's root emptied, this one's replaced, the old nodes freed. *)
Definition moved_table (M : heap) (a ga b gb : nat) (t u : tree) : heap :=
  dropped t (update a (Cell ga (VObj s_table [(s_root, owner_of u)]))
               (update b (Cell gb (VObj s_table [(s_root, VUniq None)])) M)).

Definition owned (t : tree) : option value := match t with Leaf => None | Branch _ a _ _ _ _ => Some (VPtr (Some (at_cell a))) end.
Lemma owner_owned : forall t, owner_of t = VUniq (owned t).
Proof. destruct t; reflexivity. Qed.
Lemma wp_hassign_owner_move : forall layout refuse M p q v old M1 M2 (Q : state -> rv -> Prop) E n,
  fetch M q = Some (VUniq v) -> assign false M q (VUniq None) = Some M1 ->
  fetch M1 p = Some (VUniq old) -> assign false M1 p (VUniq v) = Some M2 ->
  wp (deleting (VUniq old)) (fun s _ => Q s (RLoc p)) E (State M2 n) ->
  wp (hassign layout refuse p (RMove q)) Q E (State M n).
Proof.
  intros. unfold hassign, hobtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | reflexivity |]. cbn.
  apply wp_chain. eapply wp_store; [exact H0 |]. apply wp_ret. apply wp_chain. eapply wp_peek; [exact H1 |]. cbn.
  apply wp_chain. eapply wp_store; [exact H2 |]. apply wp_chain. eapply wp_mono; [exact H3 | | auto].
  intros s x Hs. apply wp_ret. exact Hs.
Qed.

Theorem table_move_assign_spec : forall refuse tk tv less, steady less -> forall M n a b t u dom ltb,
  table_holds dom ltb M a t -> table_holds dom ltb M b u -> a <> b -> ~ In b (cells t) -> below n M ->
  wp (table_run refuse tk tv less tb_move_assign [RLoc (at_cell a); RMove (at_cell b)])
     (fun s r => r = RLoc (at_cell a) /\ exists ga gb,
        lookup a M = Some (Cell ga (VObj s_table [(s_root, owner_of t)])) /\
        lookup b M = Some (Cell gb (VObj s_table [(s_root, owner_of u)])) /\ memory s = moved_table M a ga b gb t u)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a b t u dom ltb Ha Hb D Bt B.
  destruct (table_object _ _ _ _ _ Ha) as [ga La]. destruct (table_object _ _ _ _ _ Hb) as [gb Lb].
  table_enter tb_move_assign. cbn. tgo.
  apply wp_compare_cells; [eexists; exact La | eexists; exact Lb |]. rewrite (proj2 (Nat.eqb_neq a b) D). cbn. tgo.
  pose proof (table_owned _ _ _ _ _ Ha) as Ua. inversion Ua as [|? ? Na Ut]; subst.
  rewrite owner_owned in La, Lb.
  eapply wp_hassign_owner_move.
  - exact (fetch_field _ _ _ _ _ _ Lb).
  - eapply assign_field; [exact Lb | reflexivity].
  - cbn [memory]. unfold fetch. cbn [root path version at_cell member]. rewrite lookup_update_other by exact D.
    rewrite La. reflexivity.
  - eapply assign_field; [rewrite lookup_update_other by exact D; exact La | reflexivity].
  - rewrite <- owner_owned. eapply (delete_tree_spec t _ n None); [| exact Ut |].
    + eapply nodes_in_frame; [| exact (table_nodes _ _ _ _ _ Ha)]. intros c I.
      rewrite !lookup_update_other by (intros ->; contradiction). reflexivity.
    + cbn. tgo. apply wp_this. tgo. split; [reflexivity|]. exists ga, gb.
      rewrite <- !owner_owned in La, Lb |- *. split; [exact La|]. split; [exact Lb | reflexivity].
Qed.
(* After the move this table holds the other's rows and the other is empty. *)
Corollary table_move_assign_keeps : forall refuse tk tv less, steady less -> forall M n a b t u dom ltb,
  table_holds dom ltb M a t -> table_holds dom ltb M b u -> a <> b -> ~ In b (cells t) -> ~ In a (cells u) ->
  (forall c, In c (cells t) -> ~ In c (cells u)) -> below n M ->
  wp (table_run refuse tk tv less tb_move_assign [RLoc (at_cell a); RMove (at_cell b)])
     (fun s r => r = RLoc (at_cell a) /\ table_holds dom ltb (memory s) a u /\ table_holds dom ltb (memory s) b Leaf)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a b t u dom ltb Ha Hb D Bt Au Apart B.
  eapply wp_mono; [exact (table_move_assign_spec refuse tk tv less St M n a b t u dom ltb Ha Hb D Bt B) | | auto].
  intros s r [R [ga [gb [La [Lb Ms]]]]]. split; [exact R|]. rewrite Ms. unfold moved_table.
  pose proof (table_owned _ _ _ _ _ Ha) as Ua. inversion Ua as [|? ? Na _]; subst.
  pose proof (table_owned _ _ _ _ _ Hb) as Ub. inversion Ub as [|? ? Nb Uu]; subst.
  split; [split|split].
  - exists ga. rewrite lookup_dropped_other by exact Na.
    eapply lookup_update_same. rewrite lookup_update_other by exact D. exact La.
  - eapply nodes_in_frame; [| exact (table_nodes _ _ _ _ _ Hb)]. intros c I.
    rewrite lookup_dropped_other by (intros J; exact (Apart c J I)).
    rewrite !lookup_update_other by (intros ->; contradiction). reflexivity.
  - constructor; [exact Au | exact Uu].
  - exact (table_keys _ _ _ _ _ Hb).
  - exact (table_sorted _ _ _ _ _ Hb).
  - exact (table_balanced _ _ _ _ _ Hb).
  - exists gb. rewrite lookup_dropped_other by exact Bt. rewrite lookup_update_other by (intros ->; contradiction).
    eapply lookup_update_same. exact Lb.
  - exact I.
  - constructor; [intros [] | constructor].
  - constructor.
  - constructor.
  - exact I.
Qed.

Definition tb_first := Eval vm_compute in table_function "detail::OrderedTable::first".
Definition tb_begin := Eval vm_compute in table_function "detail::OrderedTable::begin".

(* The leftmost node: the first row. *)
Fixpoint leftmost (t : tree) : option nat :=
  match t with Leaf => None | Branch Leaf a _ _ _ _ => Some a | Branch l _ _ _ _ _ => leftmost l end.
Lemma leftmost_first : forall t, leftmost t = nth_error (cells t) 0.
Proof.
  induction t as [|l IHl a k v h r _]; [reflexivity|]. destruct l; [reflexivity|]. cbn in IHl |- *.
  rewrite IHl. destruct (cells l1); reflexivity.
Qed.

Lemma wp_htruth_owner : forall M p o (Q : state -> bool -> Prop) E n,
  fetch M p = Some (VUniq o) -> Q (State M n) (match o with Some _ => true | None => false end) ->
  wp (htruth (RLoc p)) Q E (State M n).
Proof. intros. unfold htruth. apply wp_chain. eapply wp_read_place; [exact H | reflexivity |]. apply wp_ret. exact H0. Qed.
Lemma wp_hinto_pointer_move : forall layout refuse M q o (Q : state -> value -> Prop) E n,
  fetch M q = Some (VPtr o) -> Q (State M n) (VPtr o) -> wp (hinto layout refuse RPtr (RMove q)) Q E (State M n).
Proof.
  intros. unfold hinto, hobtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | reflexivity |]. cbn.
  unfold obtain. apply wp_chain. eapply wp_load; [exact H | reflexivity |]. cbn. apply wp_ret. first [exact H0 | (eapply wp_of_option; [reflexivity | exact H0]) | (unfold initialize; cbn; exact H0)].
Qed.
Ltac tgo1' :=
  lazymatch goal with
  | |- wp (htruth (RLoc _)) _ _ _ =>
      first [eapply wp_htruth_pointer; [fetch_tac |] | eapply wp_htruth_owner; [fetch_tac |]]
  | |- wp (hinto _ _ RPtr (RMove _)) _ _ _ => eapply wp_hinto_pointer_move; [fetch_tac |]
  | _ => tgo1
  end.
Ltac tgo' := repeat (tgo1'; cbn).

(* first(n): the leftmost node below n. *)
Theorem table_first_clock : forall refuse tk tv less, steady less -> forall M n t parent,
  nodes_in M parent t -> below n M ->
  wp (table_run refuse tk tv less tb_first [RVal (VPtr (option_map at_cell (top t)))])
     (fun s r => memory s = M /\ n <= next s /\ r = RVal (VPtr (option_map at_cell (leftmost t)))) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n t parent N B.
  table_enter tb_first. cbn. tgo'.
  apply wp_repeat with (k := levels t) (I := fun k s => exists u p, k = levels u /\ s = State ((n, Cell 0 (VPtr (option_map at_cell (top u)))) :: M) (S n) /\
     nodes_in M p u /\ leftmost u = leftmost t /\ (u = Leaf -> t = Leaf)).
  - exists t, parent. repeat split; auto.
  - intros k s [u [p [-> [-> [Nu [Lu Eu]]]]]]. tgo'. destruct u as [|l c k v h r]; cbn; tgo'.
    + rewrite (Eu eq_refl). split; [reflexivity|]. tgo'. cbn. repeat split; lia.
    + destruct Nu as [[gc Lc] [Nl Nr]]. assert (Cn : c < n) by exact (lookup_below _ _ _ _ B Lc).
      destruct l as [|l' c' k' v' h' r']; cbn; tgo'.
      * split; [reflexivity|]. split; [reflexivity|]. split; [lia|]. rewrite <- Lu. reflexivity.
      * eapply (wp_get _ _ (Branch l' c' k' v' h' r')); [fetch_tac |]. cbn. tgo'.
        eapply wp_hassign_pointer_value; [fetch_tac | apply assign_cell_here |]. cbn. tgo'.
        exists (levels (Branch l' c' k' v' h' r')). split; [pose proof (levels_left (Branch l' c' k' v' h' r') c k v h r) as Lv; cbn [levels] in Lv |- *; exact Lv|].
        exists (Branch l' c' k' v' h' r'), (Some c). split; [reflexivity|]. split; [reflexivity|]. split; [exact Nl|].
        split; [exact Lu | discriminate].
Qed.

Theorem table_first_spec : forall refuse tk tv less, steady less -> forall M n t parent,
  nodes_in M parent t -> below n M ->
  wp (table_run refuse tk tv less tb_first [RVal (VPtr (option_map at_cell (top t)))])
     (fun s r => memory s = M /\ r = RVal (VPtr (option_map at_cell (leftmost t)))) (fun _ _ => False) (State M n).
Proof.
  intros. eapply wp_mono; [eapply table_first_clock; eassumption| |auto].
  intros s r [M' [_ Ret]]. auto.
Qed.

(* begin(): the iterator at the first row, end() when there is none. *)
Theorem table_begin_spec : forall refuse tk tv less, steady less -> forall M n a t dom ltb,
  table_holds dom ltb M a t -> below n M ->
  wp (table_run refuse tk tv less tb_begin [RLoc (at_cell a)])
     (fun s r => memory s = M /\ r = RVal (VObj s_iterator [(s_position, VPtr (option_map at_cell (nth_error (cells t) 0)))]))
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb H B.
  destruct (table_object _ _ _ _ _ H) as [g L].
  table_enter tb_begin. cbn. tgo'.
  eapply wp_get; [rewrite (fetch_field _ _ _ _ _ _ L); reflexivity |]. cbn. tgo'.
  eapply wp_mono; [exact (table_first_spec refuse tk tv less St M n t None (table_nodes _ _ _ _ _ H) B) | | intros ? ? []].
  intros [M1 n1] r [E ->]. cbn in E. subst M1. tgo'.
  eapply wp_mono; [exact (table_iterator_spec refuse tk tv less St M n1 _) | | intros ? ? []].
  intros [M2 n2] r [E ->]. cbn in E. subst M2. tgo'. apply wp_hinto_value. cbn. tgo'.
  split; [reflexivity|]. rewrite leftmost_first. reflexivity.
Qed.

Definition tb_deref := Eval vm_compute in table_function "detail::OrderedTable::const_iterator::operator*".

(* *it: the row of the node it is at. *)
Theorem table_deref_spec : forall refuse tk tv less, steady less -> forall M n q c g k v l r p h,
  fetch M q = Some (VObj s_iterator [(s_position, VPtr (Some (at_cell c)))]) ->
  lookup c M = Some (Cell g (node k v l r p h)) ->
  wp (table_run refuse tk tv less tb_deref [RLoc q])
     (fun s x => memory s = M /\ x = RLoc (member (at_cell c) s_row)) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n q c g k v l r p h F L.
  table_enter tb_deref. cbn. tgo'.
  eapply wp_htruth_pointer; [eapply fetch_member; [exact F | reflexivity] |]. cbn. tgo'.
  eapply wp_load; [eapply fetch_member; [exact F | reflexivity] | reflexivity |]. cbn. tgo'.
  split; reflexivity.
Qed.
(* In a table the node at position i holds row i. *)
Lemma node_row : forall M p t i c, nodes_in M p t -> nth_error (cells t) i = Some c ->
  exists g row, nth_error (rows t) i = Some row /\ fetch M (member (at_cell c) s_row) = Some (VPair (fst row) (snd row)) /\
                exists k v l r p' h, lookup c M = Some (Cell g (node k v l r p' h)) /\ row = (k, v).
Proof.
  intros M p t. revert p. induction t as [|l IHl a k v h r IHr]; intros p i c N E; [destruct i; discriminate|].
  destruct N as [[g L] [Nl Nr]]. cbn [cells rows] in *. pose proof (cells_length l) as Cl.
  destruct (Nat.lt_ge_cases i (List.length (cells l))) as [Lt|Ge].
  - rewrite nth_error_app1 in E by exact Lt. destruct (IHl _ i c Nl E) as [g' [row [R F]]].
    exists g', row. rewrite nth_error_app1 by lia. split; [exact R | exact F].
  - rewrite nth_error_app2 in E by exact Ge. destruct (i - List.length (cells l)) as [|j] eqn:Ej.
    + injection E as <-. exists g, (k, v). rewrite nth_error_app2 by lia. replace (i - List.length (rows l)) with 0 by lia.
      split; [reflexivity|]. split; [rewrite (fetch_field _ _ _ _ _ _ L); reflexivity|].
      exists k, v, l, r, p, h. split; [exact L | reflexivity].
    + destruct (IHr _ j c Nr E) as [g' [row [R F]]]. exists g', row.
      rewrite nth_error_app2 by lia. replace (i - List.length (rows l)) with (S j) by lia. split; [exact R | exact F].
Qed.
