(* detail::OrderedTable's balance and rebalance from its source, against the rotations of the node tree. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight.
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
#[local] Arguments refreshed : simpl never.

(* balance(n): the height of the left child minus that of the right. *)
Lemma balance_spec : forall refuse tk tv less, steady less -> forall M n c g k v l r p h,
  lookup c M = Some (Cell g (node k v l r p h)) -> heighted M l -> heighted M r ->
  (0 <= depth l < 2 ^ 30)%Z -> (0 <= depth r < 2 ^ 30)%Z ->
  wp (table_run refuse tk tv less tb_balance [RLoc (at_cell c)])
     (fun s x => memory s = M /\ n <= next s /\ x = RVal (VInt (KI 32) (depth l - depth r)))
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n c g k v l r p h L Nl Nr Dl Dr. cbn in Dl, Dr.
  table_enter_as tb_balance balance_fn. cbn. tstep.
  eapply wp_mono; [exact (height_root_spec refuse tk tv less St M n (member (at_cell c) s_left) l
    ltac:(rewrite (fetch_field _ _ _ _ _ _ L); reflexivity) Nl ltac:(cbn; lia)) | | intros ? ? []].
  intros s0 r0 [-> ->]. tstep.
  eapply wp_mono; [exact (height_root_spec refuse tk tv less St M n (member (at_cell c) s_right) r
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

(* What rebalance(root) leaves: the tree is hrebalance of itself in place; only the holder and its own nodes change. *)
Definition rebalanced (M : heap) (cq gq : nat) (cc : sym) (pre post : list (sym * value)) (f : sym) (p : option nat)
    (t : tree) (n : nat) (s : state) (_ : rv) : Prop :=
  map fst (memory s) = map fst M /\ touches (cq :: cells t) M (memory s) /\
  lookup cq (memory s) = Some (Cell gq (holder cc pre post f (owner_of (hrebalance t)))) /\
  nodes_in (memory s) p (hrebalance t) /\ n <= next s.
#[local] Arguments rebalanced : simpl never.
(* Unfolds rebalanced at the end of a run, deciding the comparisons of hrebalance from the hypotheses. *)
Ltac rebalanced_tac := unfold rebalanced; cbn [hrebalance memory next];
  repeat match goal with
  | H : (?x < ?y)%Z |- context [Z.ltb ?x ?y] => rewrite (proj2 (Z.ltb_lt x y) H)
  | H : (?y <= ?x)%Z |- context [Z.ltb ?x ?y] => rewrite (proj2 (Z.ltb_ge x y) H)
  end; cbn [hrotate_left hrotate_right].
(* Disjointness goals without tauto: membership in a concrete list of cells, else the slower search. *)
Ltac in_goal := first [assumption | reflexivity | left; in_goal | right; in_goal].
Ltac in_fast := repeat (first [rewrite in_app_iff | progress cbn [cells In app]]); in_goal.
Ltac nd_fast :=
  match goal with
  | H : ~ In ?a ?L |- False => apply H; in_fast
  | H : forall c, In c _ -> ~ In c _, e : nat |- False => apply (H e); in_fast
  end.
Ltac nd_any := first [nd_fast | nd_contra].
Ltac nd2 := intro; subst; nd_any.
Ltac notin_fast := cbn [In tops]; intros E; repeat destruct E as [E|E]; try (apply tops_cells in E); subst; try contradiction; nd_any.

(* The balance of a node: the height of its left side minus that of its right. *)
Definition balance_of (t : tree) : Z := match t with Leaf => 0 | Branch l _ _ _ _ r => depth l - depth r end.

(* rebalance(root) when the left side is two taller: a right rotation, after a left one of the left child if needed. *)
Lemma rebalance_left : forall refuse tk tv less, steady less -> forall M n cq gq cc pre post f p l a k v h r,
  (1 < depth l - depth r)%Z ->
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of (Branch l a k v h r)))) -> apart f pre ->
  nodes_in M p (Branch l a k v h r) -> NoDup (cq :: cells (Branch l a k v h r)) -> below n M -> low (Branch l a k v h r) ->
  wp (table_run refuse tk tv less tb_rebalance [RLoc (member (at_cell cq) f)])
     (rebalanced M cq gq cc pre post f p (Branch l a k v h r) n) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n cq gq cc pre post f p l a k v h r Hcase Lq Ap N ND B0 Lo.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct N as [[ga La] [Nl Nr]]. destruct Lo as [Dh [Ll Lr]].
  assert (NDl : kept (NoDup (a :: cells l))) by exact (nodup_child_left _ _ _ _ _ _ (nodup_tail _ _ ND)).
  assert (NDr : kept (NoDup (a :: cells r))) by exact (nodup_child_right _ _ _ _ _ _ (nodup_tail _ _ ND)).
  assert (ND0 : kept (NoDup (cq :: cells (Branch l a k v h r)))) by exact ND. nodup_split.
  assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La). assert (Dqa : cq <> a) by nd2.
  change (owner_of (Branch l a k v h r)) with (owner a) in Lq.
  table_enter_as tb_rebalance rebalance_fn; cbn; tstep.
  pose proof (low_depth _ Ll) as Dl. pose proof (low_depth _ Lr) as Dr. cbn in Dl, Dr, Dh.
  eapply wp_mono; [eapply (refresh_spec refuse tk tv less St M n a ga k v l r p h La
    (nodes_heighted _ _ _ Nl) (nodes_heighted _ _ _ Nr) ltac:(cbn; lia) ltac:(cbn; lia) B0) | | intros ? ? []].
  intros [M1 n1] r1 [E1 N1]. cbn [memory next] in E1, N1. subst M1. tstep.
  assert (Nl1 : nodes_in (put a (node k v l r p (refreshed l r)) M) (Some a) l) by (apply nodes_in_put; [exact Nl | nd]).
  assert (Nr1 : nodes_in (put a (node k v l r p (refreshed l r)) M) (Some a) r) by (apply nodes_in_put; [exact Nr | nd]).
  eapply wp_mono; [eapply (balance_spec refuse tk tv less St (put a (node k v l r p (refreshed l r)) M) n1 a ga k v l r p (refreshed l r)
    ltac:(look; reflexivity) (nodes_heighted _ _ _ Nl1) (nodes_heighted _ _ _ Nr1) ltac:(cbn; lia) ltac:(cbn; lia)) | | intros ? ? []].
  intros [M2 n2] r2 [E2 [N2 ->]]. cbn [memory next] in E2, N2. subst M2. tstep.
  destruct (Z.ltb_spec 1 (depth l - depth r)) as [Hgt|Hle]; [| exfalso; lia]; cbn; tstep.
- destruct l as [|ll x kx vx hx lr]; [rewrite depth_leaf in Hgt; lia|].
  pose proof Nl as Nl0. destruct Nl as [[gx Lx] [Nll Nlr]]. destruct Ll as [Dx [Lll Llr]]. nodup_split.
  pose proof (low_depth _ Lll) as Dll. pose proof (low_depth _ Llr) as Dlr. cbn in Dll, Dlr, Dx.
  assert (Xn : x < n) by exact (lookup_below _ _ _ _ B0 Lx). assert (Dxa : x <> a) by nd2. assert (Dxq : x <> cq) by nd2.
  tstep.
  eapply wp_mono; [eapply (balance_spec _ _ _ _ St); [look; reflexivity | eapply nodes_heighted; apply nodes_in_put; [exact Nll | intro; nd_any]
    | eapply nodes_heighted; apply nodes_in_put; [exact Nlr | intro; nd_any] | cbn; lia | cbn; lia] | | intros ? ? []].
  intros [M3 n3] r3 [E3 [N3 ->]]. cbn [memory next] in E3, N3. subst M3. tstep.
  destruct (Z.ltb_spec (depth ll - depth lr) 0) as [Hin|Hout]; cbn; tstep.
  + destruct lr as [|lrl y ky vy hy lrr]; [rewrite depth_leaf in Hin; lia|].
    pose proof Nlr as Nlr0. destruct Nlr as [[gy Ly] [Nlrl Nlrr]]. destruct Llr as [Dy [Llrl Llrr]]. nodup_split.
    pose proof (low_depth _ Llrl) as Dlrl. pose proof (low_depth _ Llrr) as Dlrr. cbn in Dlrl, Dlrr, Dy.
    assert (Yn : y < n) by exact (lookup_below _ _ _ _ B0 Ly). assert (Dya : y <> a) by nd2. assert (Dyq : y <> cq) by nd2.
    assert (Dxy : x <> y) by nd2.
    eapply wp_mono; [eapply (rotate_left_spec refuse tk tv less St _ _ a ga s_node [(s_row, VPair k v)] _ s_left (Some a)
      ll x kx vx hx lrl y ky vy hy lrr) | | intros ? ? []].
    { look; reflexivity. }
    { apply apart_left. }
    { apply nodes_in_put; [exact Nl0 | unfold kept in NDl; inversion NDl; assumption]. }
    { exact NDl. }
    { below_tac. }
    { cbn; lia. } { cbn; lia. } { cbn; lia. }
    intros [M4 n4] r4 (Sp4 & T4 & Hq4 & N4 & n4b). cbn [memory next] in *. tstep.
    eapply wp_mono; [eapply (rotate_right_spec refuse tk tv less St M4 n4 cq gq cc pre post f p
      (Branch ll x kx vx (refreshed ll lrl) lrl) y ky vy (refreshed (Branch ll x kx vx (refreshed ll lrl) lrl) lrr) lrr
      a k v (refreshed (Branch ll x kx vx hx (Branch lrl y ky vy hy lrr)) r) r) | | intros ? ? []].
    { rewrite T4 by notin_fast.
      rewrite lookup_put_other by auto. exact Lq. }
    { exact Ap. }
    { cbn [nodes_in]. split; [exists ga; exact Hq4|]. split; [exact N4|].
      eapply nodes_touch; [| exact T4 |]; [apply nodes_in_put; [exact Nr | intro; nd_any] |].
      intros c Ic; notin_fast. }
    { unfold kept in ND0. cbn [cells] in ND0 |- *.
      repeat first [rewrite <- app_assoc in ND0 | rewrite <- app_comm_cons in ND0].
      repeat first [rewrite <- app_assoc | rewrite <- app_comm_cons]. exact ND0. }
    { eapply below_le; [eapply below_spine; [rewrite Sp4, map_fst_put; reflexivity | exact B0] | lia]. }
    { bound_tac. } { bound_tac. } { bound_tac. }
    intros [M5 n5] r5 (Sp5 & T5 & Hq5 & N5 & n5b). cbn [memory next] in *. tstep.
    rebalanced_tac. split; [rewrite Sp5, Sp4, map_fst_put; reflexivity|].
    split; [intros c Hc; rewrite T5, T4, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
    split; [exact Hq5|]. split; [exact N5 | lia].
  + eapply wp_mono; [eapply (rotate_right_spec refuse tk tv less St _ n3 cq gq cc pre post f p ll x kx vx hx lr
      a k v (refreshed (Branch ll x kx vx hx lr) r) r) | | intros ? ? []].
    { rewrite lookup_put_other by auto. exact Lq. }
    { exact Ap. }
    { split; [eexists; look; reflexivity|]. split.
      - apply nodes_in_put; [exact Nl0 | unfold kept in NDl; inversion NDl; assumption].
      - apply nodes_in_put; [exact Nr | intro; nd_any]. }
    { exact ND0. }
    { eapply below_le; [apply below_put; exact B0 | lia]. }
    { bound_tac. } { bound_tac. } { bound_tac. }
    intros [M5 n5] r5 (Sp5 & T5 & Hq5 & N5 & n5b). cbn [memory next] in *. tstep.
    rebalanced_tac. split; [rewrite Sp5, map_fst_put; reflexivity|].
    split; [intros c Hc; rewrite T5, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
    split; [exact Hq5|]. split; [exact N5 | lia].
Qed.
