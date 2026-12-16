(* detail::OrderedTable's rebalance from its source: a single left rotation or none, and all cases together. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalanceRight.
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
#[local] Arguments rebalanced : simpl never.

(* The right side two taller and its left side not taller: a left rotation. *)
Lemma rebalance_right_single : forall refuse tk tv less, steady less -> forall M n cq gq cc pre post f p l a k v h r,
  (depth l - depth r < -1)%Z -> (balance_of r <= 0)%Z ->
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of (Branch l a k v h r)))) -> apart f pre ->
  nodes_in M p (Branch l a k v h r) -> NoDup (cq :: cells (Branch l a k v h r)) -> below n M -> low (Branch l a k v h r) ->
  wp (table_run refuse tk tv less tb_rebalance [RLoc (member (at_cell cq) f)])
     (rebalanced M cq gq cc pre post f p (Branch l a k v h r) n) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n cq gq cc pre post f p l a k v h r Hcase Hinner Lq Ap N ND B0 Lo.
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
  destruct (Z.ltb_spec 1 (depth l - depth r)) as [Hgt|Hle]; [exfalso; lia |]; cbn; tstep.
- eapply wp_mono; [eapply (balance_spec refuse tk tv less St (put a (node k v l r p (refreshed l r)) M) n2 a ga k v l r p (refreshed l r)
    ltac:(look; reflexivity) (nodes_heighted _ _ _ Nl1) (nodes_heighted _ _ _ Nr1) ltac:(cbn; lia) ltac:(cbn; lia)) | | intros ? ? []].
  intros [M3 n3] r3 [E3 [N3 ->]]. cbn [memory next] in E3, N3. subst M3. tstep.
  destruct (Z.ltb_spec (depth l - depth r) (-1)) as [Hlt|Hge]; [| exfalso; lia]; cbn; tstep.
+ destruct r as [|rl y ky vy hy rr]; [rewrite depth_leaf in Hlt; lia|].
  pose proof Nr as Nr0. destruct Nr as [[gy Ly] [Nrl Nrr]]. destruct Lr as [Dy [Lrl Lrr]]. nodup_split.
  pose proof (low_depth _ Lrl) as Drl. pose proof (low_depth _ Lrr) as Drr. cbn in Drl, Drr, Dy.
  assert (Yn : y < n) by exact (lookup_below _ _ _ _ B0 Ly). assert (Dya : y <> a) by nd2. assert (Dyq : y <> cq) by nd2.
  tstep.
  eapply wp_mono; [eapply (balance_spec _ _ _ _ St); [look; reflexivity | eapply nodes_heighted; apply nodes_in_put; [exact Nrl | intro; nd_any]
    | eapply nodes_heighted; apply nodes_in_put; [exact Nrr | intro; nd_any] | cbn; lia | cbn; lia] | | intros ? ? []].
  intros [M4 n4] r4 [E4 [N4 ->]]. cbn [memory next] in E4, N4. subst M4. tstep.
  cbn [balance_of] in Hinner. destruct (Z.ltb_spec 0 (depth rl - depth rr)) as [Hin|Hout]; [exfalso; lia |]; cbn; tstep.
* eapply wp_mono; [eapply (rotate_left_spec refuse tk tv less St _ n4 cq gq cc pre post f p
    l a k v (refreshed l (Branch rl y ky vy hy rr)) rl y ky vy hy rr) | | intros ? ? []].
  { rewrite lookup_put_other by auto. exact Lq. }
  { exact Ap. }
  { split; [eexists; look; reflexivity|]. split.
    - apply nodes_in_put; [exact Nl | intro; nd_any].
    - apply nodes_in_put; [exact Nr0 | unfold kept in NDr; inversion NDr; assumption]. }
  { exact ND0. }
  { eapply below_le; [apply below_put; exact B0 | lia]. }
  { bound_tac. } { bound_tac. } { bound_tac. }
  intros [M6 n6] r6 (Sp6 & T6 & Hq6 & N6 & n6b). cbn [memory next] in *. tstep.
  rebalanced_tac. split; [rewrite Sp6, map_fst_put; reflexivity|].
  split; [intros c Hc; rewrite T6, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
  split; [exact Hq6|]. split; [exact N6 | lia].
Qed.

(* Neither side two taller: no rotation. *)
Lemma rebalance_even : forall refuse tk tv less, steady less -> forall M n cq gq cc pre post f p l a k v h r,
  (-1 <= depth l - depth r <= 1)%Z ->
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
  destruct (Z.ltb_spec 1 (depth l - depth r)) as [Hgt|Hle]; [exfalso; lia |]; cbn; tstep.
- eapply wp_mono; [eapply (balance_spec refuse tk tv less St (put a (node k v l r p (refreshed l r)) M) n2 a ga k v l r p (refreshed l r)
    ltac:(look; reflexivity) (nodes_heighted _ _ _ Nl1) (nodes_heighted _ _ _ Nr1) ltac:(cbn; lia) ltac:(cbn; lia)) | | intros ? ? []].
  intros [M3 n3] r3 [E3 [N3 ->]]. cbn [memory next] in E3, N3. subst M3. tstep.
  destruct (Z.ltb_spec (depth l - depth r) (-1)) as [Hlt|Hge]; [exfalso; lia |]; cbn; tstep.
+ rebalanced_tac. split; [apply map_fst_put|]. split; [intros c Hc; apply lookup_put_other; intro; subst; apply Hc; in_tac|].
  split; [rewrite lookup_put_other by auto; exact Lq|].
  split; [split; [eexists; look; reflexivity | split; [exact Nl1 | exact Nr1]] | lia].
Qed.

(* rebalance(root): the tree becomes hrebalance of itself in place; only the holder and its own nodes change. *)
Theorem rebalance_spec : forall refuse tk tv less, steady less -> forall M n cq gq cc pre post f p t,
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) -> below n M -> low t ->
  wp (table_run refuse tk tv less tb_rebalance [RLoc (member (at_cell cq) f)])
     (fun s _ => map fst (memory s) = map fst M /\ touches (cq :: cells t) M (memory s) /\
        lookup cq (memory s) = Some (Cell gq (holder cc pre post f (owner_of (hrebalance t)))) /\
        nodes_in (memory s) p (hrebalance t) /\ n <= next s)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n cq gq cc pre post f p t Lq Ap N ND B0 Lo.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct t as [|l a k v h r].
  { change (owner_of Leaf) with (VUniq None) in Lq.
    table_enter_as tb_rebalance rebalance_fn; cbn; tstep.
    split; [intros ? ?; reflexivity|]. split; [exact Lq|]. split; [exact I | lia]. }
  destruct (Z.ltb_spec 1 (depth l - depth r)) as [Hgt|Hle].
  { exact (rebalance_left refuse tk tv less St M n cq gq cc pre post f p l a k v h r Hgt Lq Ap N ND B0 Lo). }
  destruct (Z.ltb_spec (depth l - depth r) (-1)) as [Hlt|Hge].
  - destruct (Z.ltb_spec 0 (balance_of r)) as [Hin|Hout].
    + exact (rebalance_right_double refuse tk tv less St M n cq gq cc pre post f p l a k v h r Hlt Hin Lq Ap N ND B0 Lo).
    + exact (rebalance_right_single refuse tk tv less St M n cq gq cc pre post f p l a k v h r Hlt Hout Lq Ap N ND B0 Lo).
  - exact (rebalance_even refuse tk tv less St M n cq gq cc pre post f p l a k v h r (conj Hge Hle) Lq Ap N ND B0 Lo).
Qed.
