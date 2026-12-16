(* detail::OrderedTable's height bookkeeping from its source: height, refresh, rotate_left and rotate_right run on
   the trees of ordered_table.hpp, against rotations of the node tree. *)

From Stdlib Require Import ZArith List String Bool Arith Lia Sorting.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable.
Import ListNotations.
Local Open Scope exec_scope.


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
#[local] Arguments allocate : simpl never.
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
#[local] Arguments function_named : simpl never.
#[local] Arguments class_of : simpl never.
#[local] Arguments hmethod : simpl never.
#[local] Arguments dereference_heap : simpl never.

#[local] Arguments depth : simpl never.
#[local] Arguments owner_of : simpl never.
#[local] Arguments deleting : simpl never.

Lemma wp_deleting_none : forall (Q : state -> unit -> Prop) E s, Q s tt -> wp (deleting (VUniq None)) Q E s.
Proof. intros Q E s H. apply (wp_now _ _ s tt); [intros [|d]; reflexivity | exact H]. Qed.

Lemma nodes_in_cells : forall M p t c, nodes_in M p t -> In c (cells t) -> exists x, lookup c M = Some x.
Proof.
  intros M p t. revert p. induction t as [|l IHl a k v h r IHr]; intros p c N I; [destruct I|].
  destruct N as [[g L] [Nl Nr]]. cbn in I. apply in_app_iff in I. destruct I as [I|[<-|I]]; eauto.
Qed.
Lemma nodes_in_cons : forall M p t n x, nodes_in M p t -> below n M -> nodes_in ((n, x) :: M) p t.
Proof.
  intros M p t n x N B. eapply nodes_in_frame; [|exact N]. intros c I.
  destruct (nodes_in_cells _ _ _ _ N I) as [y L]. apply lookup_cons_ne. pose proof (lookup_below _ _ _ _ B L). lia.
Qed.
Lemma assign_cons_other : forall m d M q w M1, assign false M q w = Some M1 -> root q <> m ->
  assign false ((m, d) :: M) q w = Some ((m, d) :: M1).
Proof.
  intros m d M q w M1 A N. pose proof (assign_frame [(m, d)] M [] q w M1 A) as H. rewrite !app_nil_r in H.
  apply H. cbn. destruct (Nat.eqb_spec (root q) m); [contradiction | reflexivity].
Qed.
Lemma wp_hassign_int : forall layout refuse M p z0 z M' (Q : state -> rv -> Prop) E n,
  fetch M p = Some (VInt (KI 32) z0) -> in_kind (KI 32) z = true -> assign false M p (VInt (KI 32) z) = Some M' ->
  Q (State M' n) (RLoc p) -> wp (hassign layout refuse p (RVal (VInt (KI 32) z))) Q E (State M n).
Proof.
  intros. unfold hassign, hobtain, obtain. apply wp_chain_ret. apply wp_chain. eapply wp_peek; [exact H|]. cbv beta iota.
  apply wp_chain. eapply wp_store_int; [exact H | right; eexists; reflexivity | apply convert_in_kind; exact H0 |].
  eapply wp_store; [exact H1|]. apply wp_ret. exact H2.
Qed.
Lemma node_height_set : forall k v l r p h h',
  field_set s_height (VInt (KI 32) h') [(s_row, VPair k v); (s_left, owner_of l); (s_right, owner_of r);
    (s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h)] =
  Some [(s_row, VPair k v); (s_left, owner_of l); (s_right, owner_of r);
    (s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h')].
Proof. reflexivity. Qed.
Lemma wp_pointed_owner : forall c (Q : state -> place -> Prop) E s, Q s (at_cell c) -> wp (pointed (owner c)) Q E s.
Proof. intros. unfold pointed, owner, at_cell. apply wp_ret. exact H. Qed.
(* The object in cell cq whose field f owns a subtree: its other fields come before (pre) and after (post). *)
Definition holder (cc : sym) (pre post : list (sym * value)) (f : sym) (w : value) : value := VObj cc (pre ++ (f, w) :: post).
Definition apart (f : sym) (pre : list (sym * value)) : Prop := Forall (fun g => fst g <> f) pre.
Lemma field_get_holder : forall f pre post w, apart f pre -> field_get f (pre ++ (f, w) :: post) = Some w.
Proof.
  intros f pre post w A. induction A as [|[g u] pre N A IH]; cbn in *; [rewrite Pos.eqb_refl; reflexivity|].
  destruct (Pos.eqb_spec f g); [congruence | exact IH].
Qed.
Lemma field_set_holder : forall f pre post w w', apart f pre ->
  field_set f w' (pre ++ (f, w) :: post) = Some (pre ++ (f, w') :: post).
Proof.
  intros f pre post w w' A. induction A as [|[g u] pre N A IH]; cbn in *; [rewrite Pos.eqb_refl; reflexivity|].
  destruct (Pos.eqb_spec f g); [congruence | rewrite IH; reflexivity].
Qed.
Lemma fetch_holder : forall M cq g cc pre post f w, lookup cq M = Some (Cell g (holder cc pre post f w)) -> apart f pre ->
  fetch M (member (at_cell cq) f) = Some w.
Proof. intros. erewrite fetch_field by exact H. apply field_get_holder. exact H0. Qed.
Lemma assign_holder : forall M cq g cc pre post f w w', lookup cq M = Some (Cell g (holder cc pre post f w)) -> apart f pre ->
  assign false M (member (at_cell cq) f) w' = Some (put cq (holder cc pre post f w') M).
Proof. intros. eapply assign_field_put; [exact H | apply field_set_holder; exact H0]. Qed.
Lemma wp_hinto_owner_move : forall layout refuse M q o M1 (Q : state -> value -> Prop) E n,
  fetch M q = Some (VUniq o) -> assign false M q (VUniq None) = Some M1 -> Q (State M1 n) (VUniq o) ->
  wp (hinto layout refuse RAny (RMove q)) Q E (State M n).
Proof.
  intros. unfold hinto, hobtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | reflexivity |]. cbn.
  apply wp_chain. eapply wp_store; [exact H0 |]. apply wp_ret. apply wp_ret. exact H1.
Qed.
Lemma wp_local_owner : forall A o (k : place -> exec A) Q E M n,
  wp (k (at_cell n))
     (fun t x => wp (w <- peek (at_cell n) ; deleting w) (fun u _ => popping n Q u x) (fun _ _ => False) t)
     (fun t e => wp (w <- peek (at_cell n) ; deleting w) (fun u _ => popping n E u e) (fun _ _ => False) t)
     (State ((n, Cell 0 (VUniq o)) :: M) (S n)) ->
  wp (local (VUniq o) k) Q E (State M n).
Proof. intros. unfold local. apply wp_cell. apply wp_destroying. exact H. Qed.
Lemma map_fst_put : forall a v M, map fst (put a v M) = map fst M.
Proof.
  intros a v M. induction M as [|[b c] M IH]; [reflexivity|].
  change (put a v ((b, c) :: M)) with (if Nat.eqb a b then (b, Cell (generation c) v) :: M else (b, c) :: put a v M).
  destruct (Nat.eqb a b); cbn; f_equal; auto.
Qed.
Lemma wp_get_owner : forall P N fs call M q a (Q : state -> rv -> Prop) E n,
  fetch M q = Some (owner a) -> Q (State M n) (RVal (VPtr (Some (at_cell a)))) ->
  wp (hmethod P N fs call "get" (RLoc q) []) Q E (State M n).
Proof.
  intros. unfold hmethod. apply wp_chain. eapply wp_read_place; [exact H | reflexivity |]. cbn. apply wp_ret. exact H0.
Qed.
Lemma wp_deref_owner : forall P N fs call M q a (Q : state -> rv -> Prop) E n,
  fetch M q = Some (owner a) -> Q (State M n) (RLoc (at_cell a)) ->
  wp (dereference_heap P N fs call (RLoc q)) Q E (State M n).
Proof.
  intros. unfold dereference_heap. apply wp_chain. eapply wp_read_place; [exact H | reflexivity |]. cbn.
  apply wp_chain. apply wp_pointed_owner. apply wp_ret. exact H0.
Qed.
Lemma below_put : forall n a v M, below n M -> below n (put a v M).
Proof.
  intros n a v M B b c L. destruct (Nat.eq_dec b a) as [->|D].
  - destruct (lookup a M) as [[g w]|] eqn:E; [exact (B _ _ E)|]. rewrite lookup_put_none in L by exact E. discriminate.
  - rewrite lookup_put_other in L by exact D. exact (B _ _ L).
Qed.
Lemma below_cons : forall n m d M, below n M -> m < n -> below n ((m, d) :: M).
Proof. intros n m d M B H a c L. cbn in L. destruct (Nat.eqb_spec a m); [lia | exact (B _ _ L)]. Qed.
Lemma below_le : forall n m M, below n M -> n <= m -> below m M.
Proof. intros n m M B H a c L. specialize (B _ _ L). lia. Qed.
Ltac below_tac := cbn [memory next];
  repeat first [ apply below_put | apply below_cons; [|lia] | eapply below_le; [eassumption | lia] ].
Lemma depth_branch : forall l a k v h r, depth (Branch l a k v h r) = h.
Proof. reflexivity. Qed.
Lemma assign_cell_put : forall M a g v w, lookup a M = Some (Cell g v) -> assign false M (at_cell a) w = Some (put a w M).
Proof. intros. erewrite assign_cell by exact H. erewrite update_put by exact H. reflexivity. Qed.
Lemma depth_leaf : depth Leaf = 0%Z.
Proof. reflexivity. Qed.
Lemma put_cons_eq : forall a c v M, put a v ((a, c) :: M) = (a, Cell (generation c) v) :: M.
Proof. intros. change (put a v ((a, c) :: M)) with (if Nat.eqb a a then (a, Cell (generation c) v) :: M else (a, c) :: put a v M). rewrite Nat.eqb_refl. reflexivity. Qed.
Lemma in_i32 : forall z, (-2147483648 <= z <= 2147483647)%Z -> in_kind (KI 32) z = true.
Proof. intros. apply in_range. cbn. lia. Qed.
Definition tb_refresh := Eval vm_compute in table_function "detail::OrderedTable::refresh".
Definition tb_balance := Eval vm_compute in table_function "detail::OrderedTable::balance".
Definition tb_rotate_left := Eval vm_compute in table_function "detail::OrderedTable::rotate_left".
Definition tb_rotate_right := Eval vm_compute in table_function "detail::OrderedTable::rotate_right".
Definition tb_rebalance := Eval vm_compute in table_function "detail::OrderedTable::rebalance".
(* The bodies as constants, so that goals name them instead of spelling them out. *)
Definition height_fn := Eval vm_compute in function_of tb_height.
Definition refresh_fn := Eval vm_compute in function_of tb_refresh.
Definition balance_fn := Eval vm_compute in function_of tb_balance.
Definition rotate_left_fn := Eval vm_compute in function_of tb_rotate_left.
Definition rotate_right_fn := Eval vm_compute in function_of tb_rotate_right.
Definition rebalance_fn := Eval vm_compute in function_of tb_rebalance.

(* The height refresh records for a node with children l and r. *)
Definition refreshed (l r : tree) : Z := (1 + Z.max (depth l) (depth r))%Z.
#[local] Arguments refreshed : simpl never.

Lemma wp_hinto_i32_value : forall layout refuse z (Q : state -> value -> Prop) E s,
  in_kind (KI 32) z = true -> Q s (VInt (KI 32) z) -> wp (hinto layout refuse (RInt (KI 32)) (RVal (VInt (KI 32) z))) Q E s.
Proof.
  intros. apply wp_hinto_value. unfold initialize. cbn. rewrite convert_in_kind by exact H.
  first [apply wp_ret; exact H0 | exact H0 | (eapply wp_of_option; [reflexivity | exact H0])].
Qed.
Ltac ofetch := cbn [memory];
  first [ eassumption | eapply fetch_holder; [look; reflexivity | assumption]
        | unfold fetch; cbn [root path version at_cell member slot app current]; look; cbn; rewrite ?nth_error_app_at, ?owner_owned; reflexivity ].
Ltac oassign := cbn [memory];
  first [ eapply assign_holder; [look; reflexivity | assumption]
        | eapply assign_field_put; [look; reflexivity | reflexivity]
        | eapply assign_cell_put; look; reflexivity ].
Ltac ostep1 :=
  lazymatch goal with
  | |- wp (hinto _ _ (RInt (KI 32)) (RVal (VInt (KI 32) _))) _ _ _ =>
      apply wp_hinto_i32_value; [apply in_range; cbn; lia |]
  | |- wp (htruth (RLoc _)) _ _ _ =>
      first [eapply wp_htruth_pointer; [ofetch |] | eapply wp_htruth_owner; [ofetch |]]
  | |- wp (hinto _ _ RPtr (RMove _)) _ _ _ => eapply wp_hinto_pointer_move; [ofetch |]
  | |- wp (hinto _ _ RAny (RMove _)) _ _ _ => eapply wp_hinto_owner_move; [ofetch | oassign |]
  | |- wp (local (VUniq _) _) _ _ _ => apply wp_local_owner
  | |- wp (load _) _ _ _ => eapply wp_load; [ofetch | reflexivity |]
  | |- wp (pointed (VUniq (Some (VPtr (Some (at_cell _)))))) _ _ _ => apply wp_pointed_owner
  | |- wp (pointed (owner _)) _ _ _ => apply wp_pointed_owner
  | |- wp (hassign _ _ _ (RMove _)) _ _ _ => eapply wp_hassign_owner_move; [ofetch | oassign | ofetch | oassign |]
  | |- wp (deleting (VUniq None)) _ _ _ => apply wp_deleting_none
  | |- wp (hassign _ _ _ (RLoc _)) _ _ _ => eapply wp_hassign_pointer; [ofetch | ofetch | oassign |]
  | |- wp (hmethod _ _ _ _ "get" (RLoc _) []) _ _ _ => first [eapply wp_get_owner; [ofetch |] | eapply wp_get; [ofetch |]]
  | |- wp (hassign _ _ _ (RVal (VPtr _))) _ _ _ => eapply wp_hassign_pointer_value; [ofetch | oassign |]
  | |- wp (dereference_heap _ _ _ _ (RLoc _)) _ _ _ => eapply wp_deref_owner; [ofetch |]
  | |- wp (copy _ (VInt _ _)) _ _ _ => apply wp_copy_any; unfold copied
  | |- wp (peek _) _ _ _ => eapply wp_peek; [ofetch |]
  | |- popping _ _ _ _ => repeat (first [rewrite put_cons_ne by lia | rewrite put_cons_eq]); cbn [popping memory next generation]; split; [reflexivity|]
  | |- ?a = ?b /\ _ => constr_eq a b; split; [reflexivity|]
  | |- wp (binary _ _ (VInt (KI 32) _) (VInt (KI 32) _)) _ _ _ =>
      eapply wp_compare_ints; [exact (eq_refl (Some (KI 32))) | apply in_i32; lia | apply in_i32; lia | reflexivity |]
  | _ => tgo1'
  end.
Ltac tstep := repeat (first [ostep1 | progress resolve_calls]; cbn).
(* The root of t, if any, is a node with the recorded height of t. *)
Definition heighted (M : heap) (t : tree) : Prop :=
  match t with
  | Leaf => True
  | Branch _ a _ _ h _ => exists g fs, lookup a M = Some (Cell g (VObj s_node fs)) /\ field_get s_height fs = Some (VInt (KI 32) h)
  end.
Lemma heighted_cons : forall M t n d, heighted M t -> below n M -> heighted ((n, d) :: M) t.
Proof.
  intros M [|l a k v h r] n d H B; [exact I|]. destruct H as [g [fs [L F]]].
  exists g, fs. split; [|exact F]. rewrite lookup_cons_ne; [exact L|]. pose proof (lookup_below _ _ _ _ B L). lia.
Qed.
Lemma height_root_spec : forall refuse tk tv less, steady less -> forall M n q t,
  fetch M q = Some (owner_of t) -> heighted M t -> (0 <= depth t < 2 ^ 31)%Z ->
  wp (table_run refuse tk tv less tb_height [RLoc q])
     (fun s r => s = State M n /\ r = RVal (VInt (KI 32) (depth t))) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n q t F N D.
  table_enter_as tb_height height_fn. cbn.
  destruct t as [|l b k v h r]; [change (owner_of Leaf) with (VUniq None) in F | change (owner_of (Branch l b k v h r)) with (owner b) in F].
  - tstep. split; reflexivity.
  - destruct N as [g [fs [L Fh]]]. change (depth (Branch l b k v h r)) with h in D |- *.
    assert (F2 : fetch M (member (at_cell b) s_height) = Some (VInt (KI 32) h)) by (erewrite fetch_field; eauto).
    tstep. split; reflexivity.
Qed.
(* refresh(n): n.height = 1 + max of the children's heights. *)
Lemma refresh_spec : forall refuse tk tv less, steady less -> forall M n c g k v l r p h,
  lookup c M = Some (Cell g (node k v l r p h)) -> heighted M l -> heighted M r ->
  (0 <= depth l < 2 ^ 31 - 1)%Z -> (0 <= depth r < 2 ^ 31 - 1)%Z -> below n M ->
  wp (table_run refuse tk tv less tb_refresh [RLoc (at_cell c)])
     (fun s _ => memory s = put c (node k v l r p (refreshed l r)) M /\ n <= next s) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n c g k v l r p h L Nl Nr Dl Dr B.
  assert (Cn : c < n) by exact (lookup_below _ _ _ _ B L).
  table_enter_as tb_refresh refresh_fn. cbn. tstep.
  eapply wp_mono; [exact (height_root_spec refuse tk tv less St M n (member (at_cell c) s_left) l
    ltac:(rewrite (fetch_field _ _ _ _ _ _ L); reflexivity) Nl ltac:(lia)) | | intros ? ? []].
  intros s0 r0 [-> ->]. tstep.
  assert (F1 : fetch ((n, Cell 0 (VInt (KI 32) (depth l))) :: M) (member (at_cell c) s_right) = Some (owner_of r))
    by (rewrite fetch_cons_other by (cbn; lia); rewrite (fetch_field _ _ _ _ _ _ L); reflexivity).
  eapply wp_mono; [exact (height_root_spec refuse tk tv less St _ (S n) (member (at_cell c) s_right) r F1
    (heighted_cons _ _ _ _ Nr B) ltac:(lia)) | | intros ? ? []].
  intros s0 r0 [-> ->]. tstep.
  tstep.
  destruct (Z.ltb_spec (depth r) (depth l)) as [Gt|Le]; cbn; tstep.
  all: eapply wp_arith_ints; [eapply arith_exact; [exact (eq_refl (Some (KI 32))) | apply in_range; cbn; lia | apply in_range; cbn; lia
    | reflexivity | apply in_range; cbn -[Z.add]; lia | discriminate] | exact I |].
  all: match goal with |- context [VInt (KI 32) (1 + ?d)%Z] => remember (1 + d)%Z as z eqn:Hz end.
  all: tstep.
  all: eapply wp_hassign_int; [rewrite !fetch_cons_other by (cbn; lia); rewrite (fetch_field _ _ _ _ _ _ L); reflexivity
    | apply in_range; cbn -[Z.add]; lia
    | apply assign_cons_other; [apply assign_cons_other; [eapply assign_field; [exact L | apply node_height_set] | cbn; lia] | cbn; lia] |].
  all: tstep; try (cbn [popping memory next]; split; [reflexivity|]; split; [reflexivity|]; tstep).
  all: split; [|cbn; lia]. all: rewrite (update_put _ _ _ _ _ L); unfold node; repeat f_equal; subst z; unfold refreshed; lia.
Qed.

(* Cells outside X, and memories that differ only in the cells X. *)
Definition outside (X : list nat) (t : tree) : Prop := forall c, In c (cells t) -> ~ In c X.
Definition touches (X : list nat) (M M' : heap) : Prop := forall c, ~ In c X -> lookup c M' = lookup c M.
Definition tops (t : tree) : list nat := match t with Leaf => [] | Branch _ a _ _ _ _ => [a] end.
Lemma nodes_heighted : forall M p t, nodes_in M p t -> heighted M t.
Proof. intros M p [|l a k v h r] N; [exact I|]. destruct N as [[g L] _]. eexists _, _. split; [exact L | reflexivity]. Qed.
Lemma frame_nodes : forall M M' n p t X, nodes_in M p t -> below n M -> outside X t ->
  (forall c, c < n -> ~ In c X -> lookup c M' = lookup c M) -> nodes_in M' p t.
Proof.
  intros M M' n p t X N B O F. eapply nodes_in_frame; [|exact N]. intros c Ic.
  destruct (nodes_in_cells _ _ _ _ N Ic) as [x L]. apply F; [exact (lookup_below _ _ _ _ B L) | exact (O c Ic)].
Qed.
Lemma nodup_app_iff : forall (l1 l2 : list nat), NoDup (l1 ++ l2) <-> NoDup l1 /\ NoDup l2 /\ (forall a, In a l1 -> ~ In a l2).
Proof.
  intros l1 l2. split; [|intros [A [B C]]; apply NoDup_app; assumption].
  intros U. split; [exact (nodup_app_left _ _ U)|]. split; [exact (nodup_app_right _ _ U)|].
  intros a I. exact (nodup_app_apart _ _ _ U I).
Qed.
Ltac nodup_split :=
  repeat match goal with
  | H : NoDup (_ :: _) |- _ => apply NoDup_cons_iff in H; destruct H
  | H : NoDup (_ ++ _) |- _ => apply nodup_app_iff in H; destruct H as [? [? ?]]
  | H : NoDup (cells (Branch _ _ _ _ _ _)) |- _ => cbn [cells] in H
  | H : ~ In _ (cells (Branch _ _ _ _ _ _)) |- _ => cbn [cells] in H
  end.
Ltac in_tac := repeat (first [rewrite in_app_iff | progress cbn [cells In app]]); tauto.
Ltac nd_contra :=
  match goal with
  | H : ~ In ?a ?L |- False => apply H; in_tac
  | H : forall c, In c _ -> ~ In c _, e : nat |- False => apply (H e); in_tac
  end.
Ltac nd := intro; subst; nd_contra.
Ltac outside_tac := intros ? ?; cbn [In]; intros ?; repeat match goal with H : _ \/ _ |- _ => destruct H end;
  subst; try contradiction; nd_contra.

Ltac ob X :=
  match goal with
  | |- lookup _ _ = Some _ => look; reflexivity
  | |- heighted _ Leaf => exact I
  | |- heighted _ (Branch _ _ _ _ _ _) => unfold heighted; do 2 eexists; split; [look; reflexivity | reflexivity]
  | |- heighted _ _ => eapply nodes_heighted; eapply (frame_nodes _ _ _ _ _ X);
      [eassumption | eassumption | unfold X; outside_tac | unfold X; intros ? ? ?; cbn [In] in *; look; reflexivity]
  | |- (_ <= depth _ < _)%Z => cbn -[depth refreshed]; try unfold refreshed; rewrite ?depth_branch, ?depth_leaf in *; lia
  | |- below _ _ => below_tac
  | |- forall _ _, _ => try (intros ? ? [])
  | _ => idtac
  end.
(* The rotations of the source, cells and all: the node moved down gets its height refreshed first. *)
Definition hrotate_left (t : tree) : tree :=
  match t with
  | Branch A x kx vx _ (Branch B y ky vy _ C) =>
      let x' := Branch A x kx vx (refreshed A B) B in Branch x' y ky vy (refreshed x' C) C
  | _ => t
  end.
Definition hrotate_right (t : tree) : tree :=
  match t with
  | Branch (Branch A x kx vx _ B) y ky vy _ C =>
      let y' := Branch B y ky vy (refreshed B C) C in Branch A x kx vx (refreshed A y') y'
  | _ => t
  end.

Lemma nodes_in_put : forall M p t a v, nodes_in M p t -> ~ In a (cells t) -> nodes_in (put a v M) p t.
Proof.
  intros M p t a v N O. eapply nodes_in_frame; [|exact N]. intros c Ic. apply lookup_put_other. intros ->. exact (O Ic).
Qed.
Lemma nodes_touch : forall M M' p t X, nodes_in M p t -> touches X M M' -> (forall c, In c (cells t) -> ~ In c X) ->
  nodes_in M' p t.
Proof. intros M M' p t X N T O. eapply nodes_in_frame; [|exact N]. intros c Ic. apply T. exact (O c Ic). Qed.
Lemma touches_trans : forall X Y Z M1 M2 M3, touches X M1 M2 -> touches Y M2 M3 ->
  (forall c, ~ In c Z -> ~ In c X /\ ~ In c Y) -> touches Z M1 M3.
Proof. intros X Y Z M1 M2 M3 T1 T2 H c Zc. destruct (H c Zc) as [Xc Yc]. rewrite (T2 c Yc). exact (T1 c Xc). Qed.
Lemma touches_put : forall a v M, touches [a] M (put a v M).
Proof. intros a v M c Ic. apply lookup_put_other. intros ->. apply Ic. left. reflexivity. Qed.
Lemma cells_rotate_left : forall t, cells (hrotate_left t) = cells t.
Proof. intros [|A x kx vx hx [|B y ky vy hy C]]; cbn; try reflexivity. rewrite <- !app_assoc. reflexivity. Qed.
Lemma cells_rotate_right : forall t, cells (hrotate_right t) = cells t.
Proof. intros [|[|A x kx vx hx B] y ky vy hy C]; cbn; try reflexivity. rewrite <- !app_assoc. reflexivity. Qed.
Lemma nodup_tail : forall (c : nat) L, NoDup (c :: L) -> NoDup L.
Proof. intros c L H. inversion H. assumption. Qed.
Lemma nodup_child_left : forall l a k v h r, NoDup (cells (Branch l a k v h r)) -> NoDup (a :: cells l).
Proof.
  intros l a k v h r H. cbn in H. apply nodup_app_iff in H as [Hl [Hr D]]. constructor; [|exact Hl].
  intros I. apply (D a I). left. reflexivity.
Qed.
Lemma nodup_child_right : forall l a k v h r, NoDup (cells (Branch l a k v h r)) -> NoDup (a :: cells r).
Proof. intros l a k v h r H. cbn in H. apply nodup_app_iff in H as [Hl [Hr D]]. exact Hr. Qed.
Definition kept (P : Prop) : Prop := P.
Lemma below_spine : forall n M M', map fst M' = map fst M -> below n M -> below n M'.
Proof.
  intros n M M' S B a c L. assert (I : In a (map fst M')).
  { clear S B. induction M' as [|[b d] M' IH]; cbn in *; [discriminate|].
    destruct (Nat.eqb_spec a b); [left; auto | right; auto]. }
  rewrite S in I. apply in_map_iff in I as [[b d] [E I]]. cbn in E. subst b.
  destruct (lookup a M) eqn:La; [exact (B _ _ La)|].
  exfalso. clear S B L. induction M as [|[b e] M IH]; cbn in *; [contradiction|].
  destruct (Nat.eqb_spec a b); [discriminate|]. destruct I as [E|I]; [injection E as -> ->; contradiction | auto].
Qed.
Lemma tops_cells : forall c t, In c (tops t) -> In c (cells t).
Proof. intros c [|l a k v h r] I; cbn in *; [contradiction|]. destruct I as [<-|[]]. apply in_or_app. right. left. reflexivity. Qed.
Ltac notin_tac := cbn [In tops]; intros E; repeat destruct E as [E|E]; try (apply tops_cells in E); subst; try contradiction; nd_contra.
Ltac bound_tac := try unfold refreshed; rewrite ?depth_branch, ?depth_leaf in *; cbn -[Z.max Z.add Z.sub depth]; lia.
Ltac away Hc := first [ intros E; repeat destruct E as [E|E]; try (apply tops_cells in E); subst; try contradiction; apply Hc; in_tac
                      | intros E; subst; apply Hc; in_tac ].
(* rotate_left(root): the right child takes the node's place; only the holder and the moved nodes change. *)
Theorem rotate_left_spec : forall refuse tk tv less, steady less -> forall M n cq gq cc pre post f p A x kx vx hx B y ky vy hy C,
  lookup cq M = Some (Cell gq (holder cc pre post f (owner x))) -> apart f pre ->
  nodes_in M p (Branch A x kx vx hx (Branch B y ky vy hy C)) ->
  NoDup (cq :: cells (Branch A x kx vx hx (Branch B y ky vy hy C))) -> below n M ->
  (0 <= depth A < 2 ^ 30)%Z -> (0 <= depth B < 2 ^ 30)%Z -> (0 <= depth C < 2 ^ 30)%Z ->
  wp (table_run refuse tk tv less tb_rotate_left [RLoc (member (at_cell cq) f)])
     (fun s r => map fst (memory s) = map fst M /\ touches (cq :: x :: y :: tops B) M (memory s) /\
        lookup cq (memory s) = Some (Cell gq (holder cc pre post f (owner y))) /\
        nodes_in (memory s) p (hrotate_left (Branch A x kx vx hx (Branch B y ky vy hy C))) /\ n <= next s)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n cq gq cc pre post f p A x kx vx hx B y ky vy hy C Lq Ap N ND B0 DA DB DC.
  cbn in DA, DB, DC.
 
  destruct N as [[gx Lx] [NA [[gy Ly] [NB NC]]]]. nodup_split.
  assert (Xn : x < n) by exact (lookup_below _ _ _ _ B0 Lx). assert (Yn : y < n) by exact (lookup_below _ _ _ _ B0 Ly).
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  assert (Dqx : cq <> x) by nd. assert (Dqy : cq <> y) by nd. assert (Dxy : x <> y) by nd.
  destruct B as [|bl b kb vb hb br]; [| destruct NB as [[gb Lb] [Nbl Nbr]]; nodup_split].
  1: pose (X := [cq; x; y]).
  2: assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb); assert (Dbx : b <> x) by nd; assert (Dby : b <> y) by nd;
     assert (Dbq : b <> cq) by nd; pose (X := [cq; x; y; b]).
  all: table_enter_as tb_rotate_left rotate_left_fn; cbn; tstep.
  all: idtac; [> eapply wp_mono; [eapply (refresh_spec refuse tk tv less St _ _ x _ kx vx A Leaf (Some y)) | |]
   | eapply wp_mono; [eapply (refresh_spec refuse tk tv less St _ _ x _ kx vx A (Branch bl b kb vb hb br) (Some y)) | |]].
  all: ob X.
  all: match goal with H : memory ?t = _ |- _ => destruct t as [Mt nt]; cbn [memory next] in *; subst Mt end.
  all: tstep.
  all: idtac; [> eapply wp_mono; [eapply (refresh_spec refuse tk tv less St _ _ y _ ky vy (Branch A x kx vx (refreshed A Leaf) Leaf) C p) | |]
   | eapply wp_mono; [eapply (refresh_spec refuse tk tv less St _ _ y _ ky vy
       (Branch A x kx vx (refreshed A (Branch bl b kb vb hb br)) (Branch bl b kb vb hb br)) C p) | |]].
  all: ob X.
  all: match goal with H : memory ?t = _ |- _ => destruct t as [Mt' nt']; cbn [memory next] in *; subst Mt' end.
  all: tstep.
  all: cbn [memory next].
  all: split; [rewrite !map_fst_put; reflexivity|].
  all: split; [intros c Cx; cbn [In tops] in Cx; look; reflexivity|].
  all: split; [look; reflexivity|].
  all: split; [|lia].
  all: cbn [hrotate_left nodes_in].
  all: repeat match goal with |- _ /\ _ => split end.
  all: first [ exact I | eexists; look; reflexivity
             | eapply (frame_nodes _ _ _ _ _ X); [eassumption | exact B0 | unfold X; outside_tac
               | unfold X; intros ? ? ?; cbn [In] in *; look; reflexivity] ].
Qed.
