(* rebalance of ordered_table.hpp on the table machine.

   Purpose: the contract NativeUnrTableGoals states of rebalance (code_113),
   the transliteration of NativeKernelOrderedTableRebalance.rebalance_spec
   with its four cases (NativeKernelOrderedTableBalance.rebalance_left,
   rebalance_right_single, rebalance_right_double, rebalance_even): the same
   trees and the same `hrebalance`, stepped on the table machine in one walk
   that branches where the text does.

   Premises: those of the goal and no other: the owner is a member of an
   object in a cell, the tree lies in storage with its cells apart from that
   cell, and every recorded height is below 2^29 (`low`).

   Place under M7: row `library-primitives`, OrderedTable; called by
   detach_first, remove and insert (NativeUnrTableDetach,
   NativeUnrTableRemove, NativeUnrTableInsert). *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableHeights NativeUnrTableRotate.
From CppL Require NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

(* A fact kept from the tactics that take hypotheses apart. *)
Definition held (P : Prop) : Prop := P.

(* balance(n) of the node n with the row (k, v), the subtrees l and r, the
   parent p and the height hh, where the storage differs from the first one
   in the cells X. *)
Ltac balances k v l r p hh X :=
  lazymatch goal with
  | |- reach ?E _ (TRunning (TCall ?batch ?T 110%positive [HLoc (Slot (at_cell ?a))] _) _ _) _ =>
      eapply reach_called; [apply enters_110
        | eapply (balance_goal_holds E batch T _ a _ k v l r p hh); cbn [blocks memory];
          [looks | nodes X | nodes X | heights | heights]
        | let ns := fresh "ns" in let h' := fresh "h'" in let r' := fresh "r'" in let Ag := fresh "Ag" in
          let n1 := fresh "n" in let Le := fresh "Le" in
          intros ns h' r' (-> & Ag & ->); apply aged_inv in Ag; destruct Ag as (n1 & Le & ->); tidy ]
  end.
(* The end of rebalance: the record, the result and what is kept; then the
   comparisons of `hrebalance` are decided from the hypotheses. *)
Ltac finished := returns; split; [reflexivity|]; split; [reflexivity|]; split; [repeat split; cbn [autos next]; lia|];
  split; [reflexivity|]; cbn [blocks memory].
Ltac decided := cbn [hrebalance depth] in *;
  repeat match goal with
  | H : (?x < ?y)%Z |- context [Z.ltb ?x ?y] => rewrite (proj2 (Z.ltb_lt x y) H)
  | H : (?y <= ?x)%Z |- context [Z.ltb ?x ?y] => rewrite (proj2 (Z.ltb_ge x y) H)
  end; cbn [hrotate_left hrotate_right owner_of].
(* The cells of a tree whose subtree was rotated are the same list. *)
Ltac same_cells ND0 := unfold held in ND0; cbn [cells] in ND0 |- *;
  repeat first [rewrite <- app_assoc in ND0 | rewrite <- app_comm_cons in ND0];
  repeat first [rewrite <- app_assoc | rewrite <- app_comm_cons]; exact ND0.

Theorem rebalance_goal_holds : rebalance_goal.
Proof.
  (* The platform is not named E: the tactics of the corpus introduce that name. *)
  intros Pl batch T [Cl [Au n] [M0 m] op q] cq gq cc pre post f p t M Lq Ap N ND Lo k K.
  subst M. cbn [blocks memory] in *.
  destruct t as [|l a kk v h r].
  { cbn [owner_of] in Lq. unfold code_113. begin. walk. finished. cbn [hrebalance owner_of].
    split; [reflexivity|]. split; [intros c Hc; reflexivity|]. split; [exact Lq | exact I]. }
  destruct N as [[ga La] [Nl Nr]]. destruct Lo as [Dh [Ll Lr]].
  pose proof (low_depth _ Ll) as Dl. pose proof (low_depth _ Lr) as Dr.
  assert (NDl : held (NoDup (a :: cells l))) by exact (nodup_child_left _ _ _ _ _ _ (nodup_tail _ _ ND)).
  assert (NDr : held (NoDup (a :: cells r))) by exact (nodup_child_right _ _ _ _ _ _ (nodup_tail _ _ ND)).
  assert (ND0 : held (NoDup (cq :: cells (Branch l a kk v h r)))) by exact ND. nodup_split.
  assert (Dqa : cq <> a) by nd2.
  cbn [owner_of] in Lq. unfold code_113. begin. walk.
  refreshes kk v l r p h [cq; a]. walk.
  balances kk v l r p (refreshed l r) [cq; a]. walk.
  assert (Nl1 : nodes_in (put a (node kk v l r p (refreshed l r)) M0) (Some a) l) by (apply nodes_in_put; [exact Nl | nd]).
  assert (Nr1 : nodes_in (put a (node kk v l r p (refreshed l r)) M0) (Some a) r) by (apply nodes_in_put; [exact Nr | nd]).
  destruct (Z.ltb_spec 1 (depth l - depth r)) as [Hgt|Hle]; walk.
  - (* The left side is two taller. *)
    destruct l as [|ll x kx vx hx lr]; [cbn [depth] in *; lia|].
    pose proof Nl as Nl0. destruct Nl as [[gx Lx] [Nll Nlr]]. destruct Ll as [Dx [Lll Llr]]. nodup_split.
    pose proof (low_depth _ Lll) as Dll. pose proof (low_depth _ Llr) as Dlr.
    assert (Dxa : x <> a) by nd2. assert (Dxq : x <> cq) by nd2.
    walk.
    balances kx vx ll lr (Some a) hx [cq; a]. walk.
    destruct (Z.ltb_spec (depth ll - depth lr) 0) as [Hin|Hout]; walk.
    + (* Its right side is the taller: rotate_left(root->left), then rotate_right(root). *)
      destruct lr as [|lrl y ky vy hy lrr]; [cbn [depth] in *; lia|].
      pose proof Nlr as Nlr0. destruct Nlr as [[gy Ly] [Nlrl Nlrr]]. destruct Llr as [Dy [Llrl Llrr]]. nodup_split.
      pose proof (low_depth _ Llrl) as Dlrl. pose proof (low_depth _ Llrr) as Dlrr.
      assert (Dya : y <> a) by nd2. assert (Dyq : y <> cq) by nd2. assert (Dxy : x <> y) by nd2.
      eapply reach_called; [apply enters_111
        | eapply (rotate_left_goal_holds Pl batch T _ a ga s_node [(s_row, VPair kk v)] _ s_left (Some a)
                    ll x kx vx hx lrl y ky vy hy lrr); cbn [blocks memory];
          [ looks | apply apart_left
          | apply nodes_in_put; [exact Nl0 | unfold held in NDl; inversion NDl; assumption]
          | exact NDl | heights | heights | heights ]
        | intros ns h' r' (-> & -> & Kept & Nx & Sp4 & T4 & Hq4 & N4) ].
      settles Kept Nx. walk.
      eapply reach_called; [apply enters_112
        | eapply (rotate_right_goal_holds Pl batch T _ cq gq cc pre post f p
                    (Branch ll x kx vx (refreshed ll lrl) lrl) y ky vy
                    (refreshed (Branch ll x kx vx (refreshed ll lrl) lrl) lrr) lrr
                    a kk v (refreshed (Branch ll x kx vx hx (Branch lrl y ky vy hy lrr)) r) r); cbn [blocks memory];
          [ rewrite T4 by notin_fast; rewrite lookup_put_other by auto; exact Lq
          | exact Ap
          | cbn [nodes_in]; split; [exists ga; exact Hq4|]; split; [exact N4|];
            eapply nodes_touch; [| exact T4 |]; [exact Nr1 | intros c Ic; notin_fast]
          | same_cells ND0 | heights | heights | heights ]
        | intros ns h' r' (-> & -> & Kept & Nx & Sp5 & T5 & Hq5 & N5) ].
      settles Kept Nx. walk. finished. decided.
      split; [rewrite Sp5, Sp4, map_fst_put; reflexivity|].
      split; [intros c Hc; rewrite T5, T4, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
      split; [exact Hq5 | exact N5].
    + (* rotate_right(root). *)
      eapply reach_called; [apply enters_112
        | eapply (rotate_right_goal_holds Pl batch T _ cq gq cc pre post f p ll x kx vx hx lr
                    a kk v (refreshed (Branch ll x kx vx hx lr) r) r); cbn [blocks memory];
          [ rewrite lookup_put_other by auto; exact Lq
          | exact Ap
          | cbn [nodes_in]; split; [eexists; looks|]; split; [exact Nl1 | exact Nr1]
          | exact ND0 | heights | heights | heights ]
        | intros ns h' r' (-> & -> & Kept & Nx & Sp5 & T5 & Hq5 & N5) ].
      settles Kept Nx. walk. finished. decided.
      split; [rewrite Sp5, map_fst_put; reflexivity|].
      split; [intros c Hc; rewrite T5, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
      split; [exact Hq5 | exact N5].
  - balances kk v l r p (refreshed l r) [cq; a]. walk.
    destruct (Z.ltb_spec (depth l - depth r) (-1)) as [Hlt|Hge]; walk.
    + (* The right side is two taller. *)
      destruct r as [|rl y ky vy hy rr]; [cbn [depth] in *; lia|].
      pose proof Nr as Nr0. destruct Nr as [[gy Ly] [Nrl Nrr]]. destruct Lr as [Dy [Lrl Lrr]]. nodup_split.
      pose proof (low_depth _ Lrl) as Drl. pose proof (low_depth _ Lrr) as Drr.
      assert (Dya : y <> a) by nd2. assert (Dyq : y <> cq) by nd2.
      walk.
      balances ky vy rl rr (Some a) hy [cq; a]. walk.
      destruct (Z.ltb_spec 0 (depth rl - depth rr)) as [Hin|Hout]; walk.
      * (* Its left side is the taller: rotate_right(root->right), then rotate_left(root). *)
        destruct rl as [|rll z kz vz hz rlr]; [cbn [depth] in *; lia|].
        pose proof Nrl as Nrl0. destruct Nrl as [[gz Lz] [Nrll Nrlr]]. destruct Lrl as [Dz [Lrll Lrlr]]. nodup_split.
        pose proof (low_depth _ Lrll) as Drll. pose proof (low_depth _ Lrlr) as Drlr.
        assert (Dza : z <> a) by nd2. assert (Dzq : z <> cq) by nd2. assert (Dzy : z <> y) by nd2.
        eapply reach_called; [apply enters_112
          | eapply (rotate_right_goal_holds Pl batch T _ a ga s_node [(s_row, VPair kk v); (s_left, owner_of l)] _
                      s_right (Some a) rll z kz vz hz rlr y ky vy hy rr); cbn [blocks memory];
            [ looks | apply apart_right
            | apply nodes_in_put; [exact Nr0 | unfold held in NDr; inversion NDr; assumption]
            | exact NDr | heights | heights | heights ]
          | intros ns h' r' (-> & -> & Kept & Nx & Sp5 & T5 & Hq5 & N5) ].
        settles Kept Nx. walk.
        eapply reach_called; [apply enters_111
          | eapply (rotate_left_goal_holds Pl batch T _ cq gq cc pre post f p
                      l a kk v (refreshed l (Branch (Branch rll z kz vz hz rlr) y ky vy hy rr)) rll z kz vz
                      (refreshed rll (Branch rlr y ky vy (refreshed rlr rr) rr))
                      (Branch rlr y ky vy (refreshed rlr rr) rr)); cbn [blocks memory];
            [ rewrite T5 by notin_fast; rewrite lookup_put_other by auto; exact Lq
            | exact Ap
            | cbn [nodes_in]; split; [exists ga; exact Hq5|]; split; [|exact N5];
              eapply nodes_touch; [| exact T5 |]; [exact Nl1 | intros c Ic; notin_fast]
            | same_cells ND0 | heights | heights | heights ]
          | intros ns h' r' (-> & -> & Kept & Nx & Sp6 & T6 & Hq6 & N6) ].
        settles Kept Nx. walk. finished. decided.
        split; [rewrite Sp6, Sp5, map_fst_put; reflexivity|].
        split; [intros c Hc; rewrite T6, T5, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
        split; [exact Hq6 | exact N6].
      * (* rotate_left(root). *)
        eapply reach_called; [apply enters_111
          | eapply (rotate_left_goal_holds Pl batch T _ cq gq cc pre post f p
                      l a kk v (refreshed l (Branch rl y ky vy hy rr)) rl y ky vy hy rr); cbn [blocks memory];
            [ rewrite lookup_put_other by auto; exact Lq
            | exact Ap
            | cbn [nodes_in]; split; [eexists; looks|]; split; [exact Nl1 | exact Nr1]
            | exact ND0 | heights | heights | heights ]
          | intros ns h' r' (-> & -> & Kept & Nx & Sp6 & T6 & Hq6 & N6) ].
        settles Kept Nx. walk. finished. decided.
        split; [rewrite Sp6, map_fst_put; reflexivity|].
        split; [intros c Hc; rewrite T6, lookup_put_other; [reflexivity | ..]; cbn [In tops]; away Hc|].
        split; [exact Hq6 | exact N6].
    + (* Neither side is two taller. *)
      finished. decided.
      split; [apply map_fst_put|]. split; [intros c Hc; apply lookup_put_other; intro; subst; apply Hc; in_tac|].
      split; [rewrite lookup_put_other by auto; exact Lq|].
      cbn [nodes_in]. split; [eexists; looks | split; [exact Nl1 | exact Nr1]].
Qed.
