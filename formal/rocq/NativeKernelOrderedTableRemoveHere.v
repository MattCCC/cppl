(* detail::OrderedTable::remove from its source where the key is in the root and a child is missing. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveDetach.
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
#[local] Arguments refreshed : simpl never.
#[local] Arguments forwarding : simpl never.
#[local] Arguments class_templates : simpl never.
#[local] Arguments named : simpl never.
#[local] Arguments blank : simpl never.
#[local] Arguments hrebalance : simpl never.
#[local] Arguments rebalanced : simpl never.

(* What remove leaves: the tree without the row of x, its node freed, or nothing changed. *)
Definition erased (ltb : value -> value -> bool) (x : value) (M : heap) (cq gq : nat) (cc : sym)
    (pre post : list (sym * value)) (f : sym) (p : option nat) (t : tree) (n : nat) (s : state) (r : rv) : Prop :=
  n <= next s /\
  match hremove ltb x t with
  | (t', Some c) => r = RVal (VBool true) /\ map fst (memory s) = map fst (drop c M) /\
      touches (cq :: cells t) M (memory s) /\
      lookup cq (memory s) = Some (Cell gq (holder cc pre post f (owner_of t'))) /\ nodes_in (memory s) p t'
  | (_, None) => r = RVal (VBool false) /\ memory s = M
  end.
#[local] Arguments erased : simpl never.
Ltac hc_tac Hc := intro; subst; apply Hc; repeat (first [rewrite in_app_iff | progress cbn [cells In app]]); intuition.

(* The key found in a node without a left child: the right subtree takes its place. *)
Lemma remove_here_right : forall refuse tk tv less dom ltb, steady less -> forall M n cq gq cc pre post f p a k v h r kq x,
  strict_weak dom less ltb -> ltb x k = false -> ltb k x = false ->
  lookup cq M = Some (Cell gq (holder cc pre post f (owner a))) -> apart f pre ->
  nodes_in M p (Branch Leaf a k v h r) -> NoDup (cq :: cells (Branch Leaf a k v h r)) -> below n M ->
  heights_ok (Branch Leaf a k v h r) -> (h < 2 ^ 28)%Z -> dom k -> dom x -> fetch M kq = Some x ->
  wp (table_run refuse tk tv less tb_remove [RLoc (member (at_cell cq) f); RLoc kq])
     (erased ltb x M cq gq cc pre post f p (Branch Leaf a k v h r) n) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less dom ltb St M n cq gq cc pre post f p a k v h r kq x SW E1 E2 Lq Ap N ND B0 Hs Dt Dk Dx Fk.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct N as [[ga La] [_ Nr]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  destruct (heights_children _ _ _ _ _ _ Hs) as [_ Hdr]. destruct Hs as [_ [HSr _]].
  cbn [cells app] in ND. assert (ND0 : kept (NoDup (cq :: a :: cells r))) by exact ND. nodup_split.
  assert (Dqa : cq <> a) by nd.
  destruct r as [|rl b kb vb hb rr].
  2: destruct Nr as [[gb Lb] [Nrl Nrr]]; assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb);
     nodup_split; assert (Dqb : cq <> b) by nd; assert (Dab : a <> b) by nd.
  all: table_enter_as tb_remove remove_fn; cbn; rstep.
  all: eapply (wp_less dom); [exact SW | exact Dx | exact Dk |]; rewrite E1; cbn; rstep.
  all: eapply (wp_less dom); [exact SW | exact Dk | exact Dx |]; rewrite E2; cbn; rstep.
  1: eapply wp_mono;
       [ apply (rebalance_spec refuse tk tv less St _ (S n) cq gq cc pre post f p Leaf);
         [ rewrite lookup_drop_other by lia; look; reflexivity | exact Ap | exact I | constructor; [intros [] | constructor]
         | apply below_dropped; below_tac | exact I ]
       | intros [M5 n5] r5 [Sp5 [To5 [Lq5 [N5 Hn5]]]] | intros ? ? [] ].
  2: eapply wp_mono;
       [ apply (rebalance_spec refuse tk tv less St _ (S n) cq gq cc pre post f p (Branch rl b kb vb hb rr));
         [ rewrite lookup_drop_other by lia; look; reflexivity | exact Ap
         | split; [exists gb; rewrite lookup_drop_other by lia; look; reflexivity |];
           split; (eapply nodes_in_frame; [| eassumption]); intros c I; rewrite lookup_drop_other by nd;
           rewrite !lookup_put_other by nd; reflexivity
         | exact (nodup_drop2 _ _ _ ND0) | apply below_dropped; below_tac | apply heights_low; [exact HSr | lia] ]
       | intros [M5 n5] r5 [Sp5 [To5 [Lq5 [N5 Hn5]]]] | intros ? ? [] ].
  all: cbn [memory next] in Sp5, To5, Lq5, N5, Hn5; rstep.
  all: unfold erased; cbn [memory next]; split; [lia|]; cbn [hremove]; rewrite E1, E2; cbv beta iota.
  all: split; [reflexivity|]; split; [rewrite Sp5; apply drop_spine; rewrite !map_fst_put; reflexivity|].
  all: split; [| split; [exact Lq5 | exact N5]].
  all: intros c Hc; rewrite To5; [rewrite lookup_drop_other by hc_tac Hc; rewrite !lookup_put_other by hc_tac Hc; reflexivity |].
  all: intros [E|I]; apply Hc; [left; exact E | right; right; exact I].
Qed.

(* The key found in a node with a left child and no right child: the left subtree takes its place. *)
Lemma remove_here_left : forall refuse tk tv less dom ltb, steady less -> forall M n cq gq cc pre post f p ll b kb vb hb lr a k v h kq x,
  strict_weak dom less ltb -> ltb x k = false -> ltb k x = false ->
  lookup cq M = Some (Cell gq (holder cc pre post f (owner a))) -> apart f pre ->
  nodes_in M p (Branch (Branch ll b kb vb hb lr) a k v h Leaf) ->
  NoDup (cq :: cells (Branch (Branch ll b kb vb hb lr) a k v h Leaf)) -> below n M ->
  heights_ok (Branch (Branch ll b kb vb hb lr) a k v h Leaf) -> (h < 2 ^ 28)%Z -> dom k -> dom x -> fetch M kq = Some x ->
  wp (table_run refuse tk tv less tb_remove [RLoc (member (at_cell cq) f); RLoc kq])
     (erased ltb x M cq gq cc pre post f p (Branch (Branch ll b kb vb hb lr) a k v h Leaf) n) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less dom ltb St M n cq gq cc pre post f p ll b kb vb hb lr a k v h kq x SW E1 E2 Lq Ap N ND B0
    Hs Dt Dk Dx Fk.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct N as [[ga La] [Nl _]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  destruct (heights_children _ _ _ _ _ _ Hs) as [Hdl _]. destruct Hs as [HSl _].
  destruct Nl as [[gb Lb] [Nll Nlr]]. assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb).
  assert (ND0 : kept (NoDup (cq :: cells (Branch (Branch ll b kb vb hb lr) a k v h Leaf)))) by exact ND.
  assert (NDl : kept (NoDup (cq :: cells (Branch ll b kb vb hb lr)))).
  { unfold kept. cbn [cells] in ND |- *. apply NoDup_cons_iff in ND. destruct ND as [N1 N2].
    apply nodup_app_iff in N2. destruct N2 as [N2 _]. constructor; [| exact N2].
    intros I. apply N1. apply in_or_app. left. exact I. }
  cbn [cells app] in ND. nodup_split.
  assert (Dqa : cq <> a) by nd. assert (Dqb : cq <> b) by nd. assert (Dab : a <> b) by nd.
  table_enter_as tb_remove remove_fn; cbn; rstep.
  eapply (wp_less dom); [exact SW | exact Dx | exact Dk |]; rewrite E1; cbn; rstep.
  eapply (wp_less dom); [exact SW | exact Dk | exact Dx |]; rewrite E2; cbn; rstep.
  eapply wp_mono;
    [ apply (rebalance_spec refuse tk tv less St _ (S n) cq gq cc pre post f p (Branch ll b kb vb hb lr));
      [ rewrite lookup_drop_other by lia; look; reflexivity | exact Ap
      | split; [exists gb; rewrite lookup_drop_other by lia; look; reflexivity |];
        split; (eapply nodes_in_frame; [| eassumption]); intros c I; rewrite lookup_drop_other by nd;
        rewrite !lookup_put_other by nd; reflexivity
      | exact (NDl : NoDup _) | apply below_dropped; below_tac | apply heights_low; [exact HSl | lia] ]
    | intros [M5 n5] r5 [Sp5 [To5 [Lq5 [N5 Hn5]]]] | intros ? ? [] ].
  cbn [memory next] in Sp5, To5, Lq5, N5, Hn5; rstep.
  unfold erased; cbn [memory next]; split; [lia|]; cbn [hremove]; rewrite E1, E2; cbv beta iota.
  split; [reflexivity|]; split; [rewrite Sp5; apply drop_spine; rewrite !map_fst_put; reflexivity|].
  split; [| split; [exact Lq5 | exact N5]].
  intros c Hc; rewrite To5; [rewrite lookup_drop_other by hc_tac Hc; rewrite !lookup_put_other by hc_tac Hc; reflexivity |].
  intros [E|I]; apply Hc; [left; exact E | right; cbn [cells]; apply in_or_app; left; exact I].
Qed.
