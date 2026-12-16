(* detail::OrderedTable's height bookkeeping from its source: height, refresh, balance, rotate_left,
   rotate_right and rebalance run on the trees of ordered_table.hpp, against rotations of the node tree. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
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
Lemma wp_hassign_int : forall layout refuse fuel M p z0 z M' (Q : state -> rv -> Prop) E n,
  fetch M p = Some (VInt (KI 32) z0) -> in_kind (KI 32) z = true -> assign false M p (VInt (KI 32) z) = Some M' ->
  Q (State M' n) (RLoc p) -> wp (hassign layout refuse fuel p (RVal (VInt (KI 32) z))) Q E (State M n).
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
Lemma wp_local_owner : forall A fuel o (k : place -> exec A) Q E M n,
  wp (k (at_cell n))
     (fun t x => wp (w <- peek (at_cell n) ; delete fuel w) (fun u _ => popping n Q u x) (fun _ _ => False) t)
     (fun t e => wp (w <- peek (at_cell n) ; delete fuel w) (fun u _ => popping n E u e) (fun _ _ => False) t)
     (State ((n, Cell 0 (VUniq o)) :: M) (S n)) ->
  wp (local fuel (VUniq o) k) Q E (State M n).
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

(* The height refresh records for a node with children l and r. *)
Definition refreshed (l r : tree) : Z := (1 + Z.max (depth l) (depth r))%Z.
#[local] Arguments refreshed : simpl never.

Lemma wp_hinto_i32_value : forall layout refuse z (Q : state -> value -> Prop) E s,
  in_kind (KI 32) z = true -> Q s (VInt (KI 32) z) -> wp (hinto layout refuse (RInt (KI 32)) (RVal (VInt (KI 32) z))) Q E s.
Proof. intros. apply wp_hinto_value. unfold wp, initialize. cbn. rewrite convert_in_kind by exact H. exact H0. Qed.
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
  | |- wp (local _ (VUniq _) _) _ _ _ => apply wp_local_owner
  | |- wp (load _) _ _ _ => eapply wp_load; [ofetch | reflexivity |]
  | |- wp (pointed (VUniq (Some (VPtr (Some (at_cell _)))))) _ _ _ => apply wp_pointed_owner
  | |- wp (pointed (owner _)) _ _ _ => apply wp_pointed_owner
  | |- wp (hassign _ _ _ _ (RMove _)) _ _ _ => eapply wp_hassign_owner_move; [ofetch | oassign | ofetch | oassign |]
  | |- wp (delete _ (VUniq None)) _ _ _ => rewrite delete_none
  | |- wp (hassign _ _ _ _ (RLoc _)) _ _ _ => eapply wp_hassign_pointer; [ofetch | ofetch | oassign |]
  | |- wp (hmethod _ _ _ _ "get" (RLoc _) []) _ _ _ => first [eapply wp_get_owner; [ofetch |] | eapply wp_get; [ofetch |]]
  | |- wp (hassign _ _ _ _ (RVal (VPtr _))) _ _ _ => eapply wp_hassign_pointer_value; [ofetch | oassign |]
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
Lemma height_root_spec : forall refuse tk tv less fuel M n q t,
  fetch M q = Some (owner_of t) -> heighted M t -> (0 <= depth t < 2 ^ 31)%Z ->
  wp (table_run refuse tk tv less fuel tb_height [RLoc q])
     (fun s r => s = State M n /\ r = RVal (VInt (KI 32) (depth t))) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less fuel M n q t F N D. destruct fuel as [|fuel]; [exact I|].
  unfold table_run. rewrite heap_run_step. function_body tb_height. cbn.
  destruct t as [|l b k v h r]; [change (owner_of Leaf) with (VUniq None) in F | change (owner_of (Branch l b k v h r)) with (owner b) in F].
  - tstep. split; reflexivity.
  - destruct N as [g [fs [L Fh]]]. change (depth (Branch l b k v h r)) with h in D |- *.
    assert (F2 : fetch M (member (at_cell b) s_height) = Some (VInt (KI 32) h)) by (erewrite fetch_field; eauto).
    tstep. split; reflexivity.
Qed.
(* refresh(n): n.height = 1 + max of the children's heights. *)
Lemma refresh_spec : forall refuse tk tv less fuel M n c g k v l r p h,
  lookup c M = Some (Cell g (node k v l r p h)) -> heighted M l -> heighted M r ->
  (0 <= depth l < 2 ^ 31 - 1)%Z -> (0 <= depth r < 2 ^ 31 - 1)%Z -> below n M ->
  wp (table_run refuse tk tv less fuel tb_refresh [RLoc (at_cell c)])
     (fun s _ => memory s = put c (node k v l r p (refreshed l r)) M /\ n <= next s) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less fuel M n c g k v l r p h L Nl Nr Dl Dr B. destruct fuel as [|fuel]; [exact I|].
  assert (Cn : c < n) by exact (lookup_below _ _ _ _ B L).
  unfold table_run. rewrite heap_run_step. function_body tb_refresh. cbn. tstep.
  eapply wp_mono; [exact (height_root_spec refuse tk tv less fuel M n (member (at_cell c) s_left) l
    ltac:(rewrite (fetch_field _ _ _ _ _ _ L); reflexivity) Nl ltac:(lia)) | | intros ? ? []].
  intros s0 r0 [-> ->]. tstep.
  assert (F1 : fetch ((n, Cell 0 (VInt (KI 32) (depth l))) :: M) (member (at_cell c) s_right) = Some (owner_of r))
    by (rewrite fetch_cons_other by (cbn; lia); rewrite (fetch_field _ _ _ _ _ _ L); reflexivity).
  eapply wp_mono; [exact (height_root_spec refuse tk tv less fuel _ (S n) (member (at_cell c) s_right) r F1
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
Theorem rotate_left_spec : forall refuse tk tv less fuel M n cq gq cc pre post f p A x kx vx hx B y ky vy hy C,
  lookup cq M = Some (Cell gq (holder cc pre post f (owner x))) -> apart f pre ->
  nodes_in M p (Branch A x kx vx hx (Branch B y ky vy hy C)) ->
  NoDup (cq :: cells (Branch A x kx vx hx (Branch B y ky vy hy C))) -> below n M ->
  (0 <= depth A < 2 ^ 30)%Z -> (0 <= depth B < 2 ^ 30)%Z -> (0 <= depth C < 2 ^ 30)%Z ->
  wp (table_run refuse tk tv less fuel tb_rotate_left [RLoc (member (at_cell cq) f)])
     (fun s r => map fst (memory s) = map fst M /\ touches (cq :: x :: y :: tops B) M (memory s) /\
        lookup cq (memory s) = Some (Cell gq (holder cc pre post f (owner y))) /\
        nodes_in (memory s) p (hrotate_left (Branch A x kx vx hx (Branch B y ky vy hy C))) /\ n <= next s)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less fuel M n cq gq cc pre post f p A x kx vx hx B y ky vy hy C Lq Ap N ND B0 DA DB DC.
  cbn in DA, DB, DC.
  destruct fuel as [|fuel]; [exact I|].
  destruct N as [[gx Lx] [NA [[gy Ly] [NB NC]]]]. nodup_split.
  assert (Xn : x < n) by exact (lookup_below _ _ _ _ B0 Lx). assert (Yn : y < n) by exact (lookup_below _ _ _ _ B0 Ly).
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  assert (Dqx : cq <> x) by nd. assert (Dqy : cq <> y) by nd. assert (Dxy : x <> y) by nd.
  destruct B as [|bl b kb vb hb br]; [| destruct NB as [[gb Lb] [Nbl Nbr]]; nodup_split].
  1: pose (X := [cq; x; y]).
  2: assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb); assert (Dbx : b <> x) by nd; assert (Dby : b <> y) by nd;
     assert (Dbq : b <> cq) by nd; pose (X := [cq; x; y; b]).
  all: unfold table_run; rewrite heap_run_step; function_body tb_rotate_left; cbn; tstep.
  all: idtac; [> eapply wp_mono; [eapply (refresh_spec refuse tk tv less fuel _ _ x _ kx vx A Leaf (Some y)) | |]
   | eapply wp_mono; [eapply (refresh_spec refuse tk tv less fuel _ _ x _ kx vx A (Branch bl b kb vb hb br) (Some y)) | |]].
  all: ob X.
  all: match goal with H : memory ?t = _ |- _ => destruct t as [Mt nt]; cbn [memory next] in *; subst Mt end.
  all: tstep.
  all: idtac; [> eapply wp_mono; [eapply (refresh_spec refuse tk tv less fuel _ _ y _ ky vy (Branch A x kx vx (refreshed A Leaf) Leaf) C p) | |]
   | eapply wp_mono; [eapply (refresh_spec refuse tk tv less fuel _ _ y _ ky vy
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
(* rotate_right(root): the left child takes the node's place; only the holder and the moved nodes change. *)
Theorem rotate_right_spec : forall refuse tk tv less fuel M n cq gq cc pre post f p A x kx vx hx B y ky vy hy C,
  lookup cq M = Some (Cell gq (holder cc pre post f (owner y))) -> apart f pre ->
  nodes_in M p (Branch (Branch A x kx vx hx B) y ky vy hy C) ->
  NoDup (cq :: cells (Branch (Branch A x kx vx hx B) y ky vy hy C)) -> below n M ->
  (0 <= depth A < 2 ^ 30)%Z -> (0 <= depth B < 2 ^ 30)%Z -> (0 <= depth C < 2 ^ 30)%Z ->
  wp (table_run refuse tk tv less fuel tb_rotate_right [RLoc (member (at_cell cq) f)])
     (fun s r => map fst (memory s) = map fst M /\ touches (cq :: y :: x :: tops B) M (memory s) /\
        lookup cq (memory s) = Some (Cell gq (holder cc pre post f (owner x))) /\
        nodes_in (memory s) p (hrotate_right (Branch (Branch A x kx vx hx B) y ky vy hy C)) /\ n <= next s)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less fuel M n cq gq cc pre post f p A x kx vx hx B y ky vy hy C Lq Ap N ND B0 DA DB DC.
  cbn in DA, DB, DC.
  destruct fuel as [|fuel]; [exact I|].
  destruct N as [[gy Ly] [[[gx Lx] [NA NB]] NC]]. nodup_split.
  assert (Xn : x < n) by exact (lookup_below _ _ _ _ B0 Lx). assert (Yn : y < n) by exact (lookup_below _ _ _ _ B0 Ly).
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  assert (Dqx : cq <> x) by nd. assert (Dqy : cq <> y) by nd. assert (Dxy : x <> y) by nd.
  destruct B as [|bl b kb vb hb br]; [| destruct NB as [[gb Lb] [Nbl Nbr]]; nodup_split].
  1: pose (X := [cq; y; x]).
  2: assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb); assert (Dbx : b <> x) by nd; assert (Dby : b <> y) by nd;
     assert (Dbq : b <> cq) by nd; pose (X := [cq; y; x; b]).
  all: unfold table_run; rewrite heap_run_step; function_body tb_rotate_right; cbn; tstep.
  all: idtac; [> eapply wp_mono; [eapply (refresh_spec refuse tk tv less fuel _ _ y _ ky vy Leaf C (Some x)) | |]
   | eapply wp_mono; [eapply (refresh_spec refuse tk tv less fuel _ _ y _ ky vy (Branch bl b kb vb hb br) C (Some x)) | |]].
  all: ob X.
  all: match goal with H : memory ?t = _ |- _ => destruct t as [Mt nt]; cbn [memory next] in *; subst Mt end.
  all: tstep.
  all: idtac; [> eapply wp_mono; [eapply (refresh_spec refuse tk tv less fuel _ _ x _ kx vx A (Branch Leaf y ky vy (refreshed Leaf C) C) p) | |]
   | eapply wp_mono; [eapply (refresh_spec refuse tk tv less fuel _ _ x _ kx vx A
       (Branch (Branch bl b kb vb hb br) y ky vy (refreshed (Branch bl b kb vb hb br) C) C) p) | |]].
  all: ob X.
  all: match goal with H : memory ?t = _ |- _ => destruct t as [Mt' nt']; cbn [memory next] in *; subst Mt' end.
  all: tstep.
  all: cbn [memory next].
  all: split; [rewrite !map_fst_put; reflexivity|].
  all: split; [intros c Cx; cbn [In tops] in Cx; look; reflexivity|].
  all: split; [look; reflexivity|].
  all: split; [|lia].
  all: cbn [hrotate_right nodes_in].
  all: repeat match goal with |- _ /\ _ => split end.
  all: first [ exact I | eexists; look; reflexivity
             | eapply (frame_nodes _ _ _ _ _ X); [eassumption | exact B0 | unfold X; outside_tac
               | unfold X; intros ? ? ?; cbn [In] in *; look; reflexivity] ].
Qed.

(* balance(n): the height of the left child minus that of the right. *)
Lemma balance_spec : forall refuse tk tv less fuel M n c g k v l r p h,
  lookup c M = Some (Cell g (node k v l r p h)) -> heighted M l -> heighted M r ->
  (0 <= depth l < 2 ^ 30)%Z -> (0 <= depth r < 2 ^ 30)%Z ->
  wp (table_run refuse tk tv less fuel tb_balance [RLoc (at_cell c)])
     (fun s x => memory s = M /\ n <= next s /\ x = RVal (VInt (KI 32) (depth l - depth r)))
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less fuel M n c g k v l r p h L Nl Nr Dl Dr. cbn in Dl, Dr. destruct fuel as [|fuel]; [exact I|].
  unfold table_run. rewrite heap_run_step. function_body tb_balance. cbn. tstep.
  eapply wp_mono; [exact (height_root_spec refuse tk tv less fuel M n (member (at_cell c) s_left) l
    ltac:(rewrite (fetch_field _ _ _ _ _ _ L); reflexivity) Nl ltac:(cbn; lia)) | | intros ? ? []].
  intros s0 r0 [-> ->]. tstep.
  eapply wp_mono; [exact (height_root_spec refuse tk tv less fuel M n (member (at_cell c) s_right) r
    ltac:(rewrite (fetch_field _ _ _ _ _ _ L); reflexivity) Nr ltac:(cbn; lia)) | | intros ? ? []].
  intros s0 r0 [-> ->]. tstep.
  eapply wp_arith_ints; [eapply arith_exact; [exact (eq_refl (Some (KI 32))) | apply in_range; cbn; lia | apply in_range; cbn; lia
    | reflexivity | apply in_range; cbn -[Z.sub]; lia | discriminate] | exact I |].
  remember (depth l - depth r)%Z as z eqn:Hz. tstep.
  split; [lia | reflexivity].
Qed.

(* rebalance of the source: refresh the root, then a single or double rotation if a side is two taller. *)
Definition hrebalance (t : tree) : tree :=
  match t with
  | Leaf => Leaf
  | Branch l a k v _ r =>
      if (1 <? depth l - depth r)%Z then
        hrotate_right (Branch (match l with
                               | Branch ll _ _ _ _ lr => if (depth ll - depth lr <? 0)%Z then hrotate_left l else l
                               | Leaf => l end) a k v (refreshed l r) r)
      else if (depth l - depth r <? -1)%Z then
        hrotate_left (Branch l a k v (refreshed l r) (match r with
                               | Branch rl _ _ _ _ rr => if (0 <? depth rl - depth rr)%Z then hrotate_right r else r
                               | Leaf => r end))
      else Branch l a k v (refreshed l r) r
  end.
(* Every recorded height is small enough for int arithmetic. *)
Fixpoint low (t : tree) : Prop :=
  match t with Leaf => True | Branch l _ _ _ h r => (0 <= h < 2 ^ 29)%Z /\ low l /\ low r end.
Lemma low_depth : forall t, low t -> (0 <= depth t < 2 ^ 29)%Z.
Proof. intros [|l a k v h r] H; [rewrite depth_leaf; cbn; lia | exact (proj1 H)]. Qed.
Lemma node_left_holder : forall k v l r p h, node k v l r p h =
  holder s_node [(s_row, VPair k v)] [(s_right, owner_of r); (s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h)]
    s_left (owner_of l).
Proof. reflexivity. Qed.
Lemma node_right_holder : forall k v l r p h, node k v l r p h =
  holder s_node [(s_row, VPair k v); (s_left, owner_of l)] [(s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h)]
    s_right (owner_of r).
Proof. reflexivity. Qed.
Lemma apart_left : forall k v, apart s_left [(s_row, VPair k v)].
Proof. intros. repeat constructor; cbn; discriminate. Qed.
Lemma apart_right : forall k v l, apart s_right [(s_row, VPair k v); (s_left, owner_of l)].
Proof. intros. repeat constructor; cbn; discriminate. Qed.

(* rebalance(root): the tree becomes hrebalance of itself in place; only the holder and its own nodes change. *)
Theorem rebalance_spec : forall refuse tk tv less fuel M n cq gq cc pre post f p t,
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) -> below n M -> low t ->
  wp (table_run refuse tk tv less fuel tb_rebalance [RLoc (member (at_cell cq) f)])
     (fun s _ => map fst (memory s) = map fst M /\ touches (cq :: cells t) M (memory s) /\
        lookup cq (memory s) = Some (Cell gq (holder cc pre post f (owner_of (hrebalance t)))) /\
        nodes_in (memory s) p (hrebalance t) /\ n <= next s)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less fuel M n cq gq cc pre post f p t Lq Ap N ND B0 Lo. destruct fuel as [|fuel]; [exact I|].
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct t as [|l a k v h r].
  { change (owner_of Leaf) with (VUniq None) in Lq.
    unfold table_run; rewrite heap_run_step; function_body tb_rebalance; cbn; tstep.
    split; [intros ? ?; reflexivity|]. split; [exact Lq|]. split; [exact I | lia]. }
  destruct N as [[ga La] [Nl Nr]]. destruct Lo as [Dh [Ll Lr]].
  assert (NDl : kept (NoDup (a :: cells l))) by exact (nodup_child_left _ _ _ _ _ _ (nodup_tail _ _ ND)).
  assert (NDr : kept (NoDup (a :: cells r))) by exact (nodup_child_right _ _ _ _ _ _ (nodup_tail _ _ ND)).
  assert (ND0 : kept (NoDup (cq :: cells (Branch l a k v h r)))) by exact ND. nodup_split.
  assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La). assert (Dqa : cq <> a) by nd.
  change (owner_of (Branch l a k v h r)) with (owner a) in Lq.
  unfold table_run; rewrite heap_run_step; function_body tb_rebalance; cbn; tstep.
  pose proof (low_depth _ Ll) as Dl. pose proof (low_depth _ Lr) as Dr. cbn in Dl, Dr, Dh.
  eapply wp_mono; [eapply (refresh_spec refuse tk tv less fuel M n a ga k v l r p h La
    (nodes_heighted _ _ _ Nl) (nodes_heighted _ _ _ Nr) ltac:(cbn; lia) ltac:(cbn; lia) B0) | | intros ? ? []].
  intros [M1 n1] r1 [E1 N1]. cbn [memory next] in E1, N1. subst M1. tstep.
  assert (Nl1 : nodes_in (put a (node k v l r p (refreshed l r)) M) (Some a) l) by (apply nodes_in_put; [exact Nl | nd]).
  assert (Nr1 : nodes_in (put a (node k v l r p (refreshed l r)) M) (Some a) r) by (apply nodes_in_put; [exact Nr | nd]).
  eapply wp_mono; [eapply (balance_spec refuse tk tv less fuel (put a (node k v l r p (refreshed l r)) M) n1 a ga k v l r p (refreshed l r)
    ltac:(look; reflexivity) (nodes_heighted _ _ _ Nl1) (nodes_heighted _ _ _ Nr1) ltac:(cbn; lia) ltac:(cbn; lia)) | | intros ? ? []].
  intros [M2 n2] r2 [E2 [N2 ->]]. cbn [memory next] in E2, N2. subst M2. tstep.
  cbn [hrebalance]. destruct (Z.ltb_spec 1 (depth l - depth r)) as [Hgt|Hle]; cbn; tstep.
  - destruct l as [|ll x kx vx hx lr]; [rewrite depth_leaf in Hgt; lia|].
    pose proof Nl as Nl0. destruct Nl as [[gx Lx] [Nll Nlr]]. destruct Ll as [Dx [Lll Llr]]. nodup_split.
    pose proof (low_depth _ Lll) as Dll. pose proof (low_depth _ Llr) as Dlr. cbn in Dll, Dlr, Dx.
    assert (Xn : x < n) by exact (lookup_below _ _ _ _ B0 Lx). assert (Dxa : x <> a) by nd. assert (Dxq : x <> cq) by nd.
    tstep.
    eapply wp_mono; [eapply balance_spec; [look; reflexivity | eapply nodes_heighted; apply nodes_in_put; [exact Nll | intro; nd_contra]
      | eapply nodes_heighted; apply nodes_in_put; [exact Nlr | intro; nd_contra] | cbn; lia | cbn; lia] | | intros ? ? []].
    intros [M3 n3] r3 [E3 [N3 ->]]. cbn [memory next] in E3, N3. subst M3. tstep.
    destruct (Z.ltb_spec (depth ll - depth lr) 0) as [Hin|Hout]; cbn; tstep.
    + destruct lr as [|lrl y ky vy hy lrr]; [rewrite depth_leaf in Hin; lia|].
      pose proof Nlr as Nlr0. destruct Nlr as [[gy Ly] [Nlrl Nlrr]]. destruct Llr as [Dy [Llrl Llrr]]. nodup_split.
      pose proof (low_depth _ Llrl) as Dlrl. pose proof (low_depth _ Llrr) as Dlrr. cbn in Dlrl, Dlrr, Dy.
      assert (Yn : y < n) by exact (lookup_below _ _ _ _ B0 Ly). assert (Dya : y <> a) by nd. assert (Dyq : y <> cq) by nd.
      assert (Dxy : x <> y) by nd.
      eapply wp_mono; [eapply (rotate_left_spec refuse tk tv less fuel _ _ a ga s_node [(s_row, VPair k v)] _ s_left (Some a)
        ll x kx vx hx lrl y ky vy hy lrr) | | intros ? ? []].
      { look; reflexivity. }
      { apply apart_left. }
      { apply nodes_in_put; [exact Nl0 | unfold kept in NDl; inversion NDl; assumption]. }
      { exact NDl. }
      { below_tac. }
      { cbn; lia. } { cbn; lia. } { cbn; lia. }
      intros [M4 n4] r4 (Sp4 & T4 & Hq4 & N4 & n4b). cbn [memory next] in *. tstep.
      eapply wp_mono; [eapply (rotate_right_spec refuse tk tv less fuel M4 n4 cq gq cc pre post f p
        (Branch ll x kx vx (refreshed ll lrl) lrl) y ky vy (refreshed (Branch ll x kx vx (refreshed ll lrl) lrl) lrr) lrr
        a k v (refreshed (Branch ll x kx vx hx (Branch lrl y ky vy hy lrr)) r) r) | | intros ? ? []].
      { rewrite T4 by notin_tac.
        rewrite lookup_put_other by auto. exact Lq. }
      { exact Ap. }
      { cbn [nodes_in]. split; [exists ga; exact Hq4|]. split; [exact N4|].
        eapply nodes_touch; [| exact T4 |]; [apply nodes_in_put; [exact Nr | intro; nd_contra] |].
        intros c Ic; notin_tac. }
      { unfold kept in ND0. cbn [cells] in ND0 |- *.
        repeat first [rewrite <- app_assoc in ND0 | rewrite <- app_comm_cons in ND0].
        repeat first [rewrite <- app_assoc | rewrite <- app_comm_cons]. exact ND0. }
      { eapply below_le; [eapply below_spine; [rewrite Sp4, map_fst_put; reflexivity | exact B0] | lia]. }
      { bound_tac. } { bound_tac. } { bound_tac. }
      intros [M5 n5] r5 (Sp5 & T5 & Hq5 & N5 & n5b). cbn [memory next] in *. tstep.
      split; [rewrite Sp5, Sp4, map_fst_put; reflexivity|].
      split; [intros c Hc; rewrite T5, T4, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
      split; [exact Hq5|]. split; [exact N5 | lia].
    + eapply wp_mono; [eapply (rotate_right_spec refuse tk tv less fuel _ n3 cq gq cc pre post f p ll x kx vx hx lr
        a k v (refreshed (Branch ll x kx vx hx lr) r) r) | | intros ? ? []].
      { rewrite lookup_put_other by auto. exact Lq. }
      { exact Ap. }
      { split; [eexists; look; reflexivity|]. split.
        - apply nodes_in_put; [exact Nl0 | unfold kept in NDl; inversion NDl; assumption].
        - apply nodes_in_put; [exact Nr | intro; nd_contra]. }
      { exact ND0. }
      { eapply below_le; [apply below_put; exact B0 | lia]. }
      { bound_tac. } { bound_tac. } { bound_tac. }
      intros [M5 n5] r5 (Sp5 & T5 & Hq5 & N5 & n5b). cbn [memory next] in *. tstep.
      split; [rewrite Sp5, map_fst_put; reflexivity|].
      split; [intros c Hc; rewrite T5, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
      split; [exact Hq5|]. split; [exact N5 | lia].
  - eapply wp_mono; [eapply (balance_spec refuse tk tv less fuel (put a (node k v l r p (refreshed l r)) M) n2 a ga k v l r p (refreshed l r)
      ltac:(look; reflexivity) (nodes_heighted _ _ _ Nl1) (nodes_heighted _ _ _ Nr1) ltac:(cbn; lia) ltac:(cbn; lia)) | | intros ? ? []].
    intros [M3 n3] r3 [E3 [N3 ->]]. cbn [memory next] in E3, N3. subst M3. tstep.
    destruct (Z.ltb_spec (depth l - depth r) (-1)) as [Hlt|Hge]; cbn; tstep.
    + destruct r as [|rl y ky vy hy rr]; [rewrite depth_leaf in Hlt; lia|].
      pose proof Nr as Nr0. destruct Nr as [[gy Ly] [Nrl Nrr]]. destruct Lr as [Dy [Lrl Lrr]]. nodup_split.
      pose proof (low_depth _ Lrl) as Drl. pose proof (low_depth _ Lrr) as Drr. cbn in Drl, Drr, Dy.
      assert (Yn : y < n) by exact (lookup_below _ _ _ _ B0 Ly). assert (Dya : y <> a) by nd. assert (Dyq : y <> cq) by nd.
      tstep.
      eapply wp_mono; [eapply balance_spec; [look; reflexivity | eapply nodes_heighted; apply nodes_in_put; [exact Nrl | intro; nd_contra]
        | eapply nodes_heighted; apply nodes_in_put; [exact Nrr | intro; nd_contra] | cbn; lia | cbn; lia] | | intros ? ? []].
      intros [M4 n4] r4 [E4 [N4 ->]]. cbn [memory next] in E4, N4. subst M4. tstep.
      destruct (Z.ltb_spec 0 (depth rl - depth rr)) as [Hin|Hout]; cbn; tstep.
      * destruct rl as [|rll z kz vz hz rlr]; [rewrite depth_leaf in Hin; lia|].
        pose proof Nrl as Nrl0. destruct Nrl as [[gz Lz] [Nrll Nrlr]]. destruct Lrl as [Dz [Lrll Lrlr]]. nodup_split.
        pose proof (low_depth _ Lrll) as Drll. pose proof (low_depth _ Lrlr) as Drlr. cbn in Drll, Drlr, Dz.
        assert (Zn : z < n) by exact (lookup_below _ _ _ _ B0 Lz). assert (Dza : z <> a) by nd. assert (Dzq : z <> cq) by nd.
        assert (Dzy : z <> y) by nd.
        eapply wp_mono; [eapply (rotate_right_spec refuse tk tv less fuel _ _ a ga s_node [(s_row, VPair k v); (s_left, owner_of l)] _
          s_right (Some a) rll z kz vz hz rlr y ky vy hy rr) | | intros ? ? []].
        { look; reflexivity. }
        { apply apart_right. }
        { apply nodes_in_put; [exact Nr0 | unfold kept in NDr; inversion NDr; assumption]. }
        { exact NDr. }
        { below_tac. }
        { bound_tac. } { bound_tac. } { bound_tac. }
        intros [M5 n5] r5 (Sp5 & T5 & Hq5 & N5 & n5b). cbn [memory next] in *. tstep.
        eapply wp_mono; [eapply (rotate_left_spec refuse tk tv less fuel M5 n5 cq gq cc pre post f p
          l a k v (refreshed l (Branch (Branch rll z kz vz hz rlr) y ky vy hy rr)) rll z kz vz
          (refreshed rll (Branch rlr y ky vy (refreshed rlr rr) rr)) (Branch rlr y ky vy (refreshed rlr rr) rr)) | | intros ? ? []].
        { rewrite T5 by notin_tac. rewrite lookup_put_other by auto. exact Lq. }
        { exact Ap. }
        { split; [exists ga; exact Hq5|]. split; [|exact N5].
          eapply nodes_touch; [| exact T5 |]; [apply nodes_in_put; [exact Nl | intro; nd_contra] |].
          intros c Ic; notin_tac. }
        { unfold kept in ND0. cbn [cells] in ND0 |- *.
          repeat first [rewrite <- app_assoc in ND0 | rewrite <- app_comm_cons in ND0].
          repeat first [rewrite <- app_assoc | rewrite <- app_comm_cons]. exact ND0. }
        { eapply below_le; [eapply below_spine; [rewrite Sp5, map_fst_put; reflexivity | exact B0] | lia]. }
        { bound_tac. } { bound_tac. } { bound_tac. }
        intros [M6 n6] r6 (Sp6 & T6 & Hq6 & N6 & n6b). cbn [memory next] in *. tstep.
        split; [rewrite Sp6, Sp5, map_fst_put; reflexivity|].
        split; [intros c Hc; rewrite T6, T5, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
        split; [exact Hq6|]. split; [exact N6 | lia].
      * eapply wp_mono; [eapply (rotate_left_spec refuse tk tv less fuel _ n4 cq gq cc pre post f p
          l a k v (refreshed l (Branch rl y ky vy hy rr)) rl y ky vy hy rr) | | intros ? ? []].
        { rewrite lookup_put_other by auto. exact Lq. }
        { exact Ap. }
        { split; [eexists; look; reflexivity|]. split.
          - apply nodes_in_put; [exact Nl | intro; nd_contra].
          - apply nodes_in_put; [exact Nr0 | unfold kept in NDr; inversion NDr; assumption]. }
        { exact ND0. }
        { eapply below_le; [apply below_put; exact B0 | lia]. }
        { bound_tac. } { bound_tac. } { bound_tac. }
        intros [M6 n6] r6 (Sp6 & T6 & Hq6 & N6 & n6b). cbn [memory next] in *. tstep.
        split; [rewrite Sp6, map_fst_put; reflexivity|].
        split; [intros c Hc; rewrite T6, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
        split; [exact Hq6|]. split; [exact N6 | lia].
    + split; [apply map_fst_put|]. split; [intros c Hc; apply lookup_put_other; intro; subst; apply Hc; in_tac|].
      split; [rewrite lookup_put_other by auto; exact Lq|].
      split; [split; [eexists; look; reflexivity | split; [exact Nl1 | exact Nr1]] | lia].
Qed.
