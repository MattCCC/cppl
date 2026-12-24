(* detach_first of ordered_table.hpp on the table machine.

   Purpose: the contract NativeUnrTableGoals states of detach_first
   (code_118), the transliteration of
   NativeKernelOrderedTableRemoveDetach.detach_spec: by induction on the
   tree, the first node is the root when the root has no left child, and
   otherwise it is the first node of the left child, after which the root is
   rebalanced. The node and the tree left are those of `hdetach`.

   Premises: those of the goal and no other: the owner is a member of an
   object in a cell, the tree lies in storage with its cells apart from that
   cell, its heights are the recorded ones, it is balanced, lower than 2^28
   and not empty.

   Place under M7: row `library-primitives`, OrderedTable; called by remove
   when the row found has two children (NativeUnrTableRemove). *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableHeights NativeUnrTableRotate NativeUnrTableRebalance.
From CppL Require NativeUnrBufferLogic.
Import ListNotations.
Local Open Scope list_scope.

(* The end of detach_first: the record and what is kept. *)
Ltac detached := returns; split; [reflexivity|]; split; [repeat split; cbn [autos next]; lia|];
  split; [reflexivity|]; cbn [blocks memory].

Theorem detach_goal_holds : detach_goal.
Proof.
  (* The platform is not named E: the tactics of the corpus introduce that name. *)
  intros Pl batch T h cq gq cc pre post f p t. revert h cq gq cc pre post f p.
  induction t as [|l IHl a kk v hh r _];
    intros [Cl [Au n] [M0 m] op q] cq gq cc pre post f p M Lq Ap Nt ND Hs Av Dt NL k K; [contradiction|].
  subst M. cbn [blocks memory] in *.
  destruct l as [|ll b kb vb hb lr].
  - (* The root has no left child: it is the first node, and its right child takes its place. *)
    clear IHl. destruct Nt as [[ga La] [_ Nr]]. cbn [cells app] in ND. nodup_split.
    assert (Dqa : cq <> a) by nd.
    cbn [owner_of] in Lq.
    destruct r as [|rl y ky vy hy rr].
    + unfold code_118. begin. walk. detached.
      split; [rewrite !map_fst_put; reflexivity|].
      split; [intros c Hc; rewrite !lookup_put_other; [reflexivity | ..]; away Hc|].
      cbn [hdetach]. split; [reflexivity|]. split; [looks|]. split; [exact I|]. eexists _, _; looks.
    + destruct Nr as [[gy Ly] [Nrl Nrr]]. nodup_split.
      assert (Dqy : cq <> y) by nd. assert (Day : a <> y) by nd.
      unfold code_118. begin. walk. detached.
      split; [rewrite !map_fst_put; reflexivity|].
      split; [intros c Hc; rewrite !lookup_put_other; [reflexivity | ..]; away Hc|].
      cbn [hdetach]. split; [reflexivity|]. split; [looks|]. split; [nodes [cq; a; y]|]. eexists _, _; looks.
  - (* The first node is in the left child; the root is rebalanced after it has gone. *)
    remember (Branch ll b kb vb hb lr) as l eqn:El. assert (Ln : l <> Leaf) by (rewrite El; discriminate).
    destruct Nt as [[ga La] [Nl Nr]].
    assert (Fq : ~ In cq (cells (Branch l a kk v hh r))) by (apply NoDup_cons_iff in ND; exact (proj1 ND)).
    assert (Dlr : forall c0, In c0 (cells l) -> ~ In c0 (a :: cells r))
      by (intros c0 I0; apply nodup_tail in ND; cbn [cells] in ND; exact (nodup_app_apart _ _ _ ND I0)).
    pose proof (nodup_child_left _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDl.
    pose proof (nodup_child_right _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDr.
    assert (Dar : ~ In a (cells r)) by (apply NoDup_cons_iff in NDr; exact (proj1 NDr)).
    assert (Dal : ~ In a (cells l)) by (apply NoDup_cons_iff in NDl; exact (proj1 NDl)).
    assert (Dqa : cq <> a) by (intros ->; apply Fq; cbn [cells]; apply in_or_app; right; left; reflexivity).
    destruct (heights_children _ _ _ _ _ _ Hs) as [Hdl Hdr]. cbn [depth] in Dt.
    destruct Hs as [HSl [HSr HSh]]. destruct Av as [AVl [AVr _]].
    destruct (hdetach_branch l Ln) as [c [ck [cv [hc [l' Ei]]]]].
    destruct (hdetach_parts _ _ _ _ _ _ Ei) as [Cc Rc].
    destruct (hdetach_avl _ _ _ _ _ _ HSl AVl Ei) as [HSl' [AVl' Dl']].
    assert (NDm : NoDup (cq :: cells (Branch l' a kk v hh r))).
    { apply (nodup_drop2 cq c). cbn [cells] in ND |- *. rewrite Cc in ND. exact ND. }
    assert (Cl' : forall x, In x (cells l') -> In x (cells l)) by (intros x I0; rewrite Cc; right; exact I0).
    assert (Cq : ~ In c (cq :: cells (Branch l' a kk v hh r))).
    { cbn [cells] in ND. rewrite Cc in ND. apply NoDup_cons_iff in ND. destruct ND as [N1 N2].
      apply NoDup_cons_iff in N2. destruct N2 as [N2 _].
      intros [E0|I0]; [subst; apply N1; left; reflexivity | exact (N2 I0)]. }
    (* The text reads the left child of the root, which is not null. *)
    cbn [owner_of] in Lq. rewrite El in La.
    unfold code_118. begin. walk.
    eapply reach_called; [apply enters_118
      | eapply (IHl _ a ga s_node [(s_row, VPair kk v)] _ s_left (Some a)); cbn [blocks memory];
        [ rewrite El; exact La | apply apart_left | exact Nl | exact NDl | exact HSl | exact AVl | lia | exact Ln ]
      | intros ns h' x (-> & Kept & Nx & Sp3 & To3 & Post) ].
    rewrite Ei in Post. destruct Post as (-> & La3 & Nl3 & gc & pc & Lc3).
    settles Kept Nx. walk.
    eapply reach_called; [apply enters_113
      | eapply (rebalance_goal_holds Pl batch T _ cq gq cc pre post f p (Branch l' a kk v hh r)); cbn [blocks memory];
        [ rewrite To3; [exact Lq|];
          intros [E0|I0]; [exact (Dqa (eq_sym E0)) | apply Fq; cbn [cells]; apply in_or_app; left; exact I0]
        | exact Ap
        | cbn [nodes_in]; split; [exists ga; exact La3|]; split; [exact Nl3|];
          eapply nodes_in_frame; [| exact Nr]; intros x I0; rewrite To3; [reflexivity|];
          intros [E0|E0]; [subst; exact (Dar I0) | exact (Dlr _ E0 (or_intror I0))]
        | exact NDm
        | split; [lia | split; [apply heights_low; [exact HSl' | lia] | apply heights_low; [exact HSr | lia]]] ]
      | intros ns h' r' (-> & -> & Kept & Nx & Sp5 & To5 & Lq5 & N5) ].
    settles Kept Nx. walk. detached.
    split; [rewrite Sp5, Sp3; reflexivity|].
    split.
    { intros x Hx. etransitivity.
      - apply To5. intros [E0|I0]; [subst; apply Hx; left; reflexivity|]. apply Hx. right. cbn [cells] in I0 |- *.
        apply in_app_or in I0. apply in_or_app. destruct I0 as [I0|I0]; [left; exact (Cl' _ I0) | right; exact I0].
      - apply To3. intros [E0|I0]; [subst; apply Hx; right; cbn [cells]; apply in_or_app; right; left; reflexivity|].
        apply Hx. right. cbn [cells]. apply in_or_app. left. exact I0. }
    rewrite hdetach_left by exact Ln. rewrite Ei.
    split; [reflexivity|]. split; [exact Lq5|]. split; [exact N5|].
    exists gc, pc. rewrite To5 by exact Cq. exact Lc3.
Qed.
