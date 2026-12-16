(* detail::OrderedTable::detach_first from its source: the leftmost node leaves the tree, which is rebalanced. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert NativeKernelOrderedTableRemovePure.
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

(* What detach_first leaves: the holder owns the tree left, the leftmost node c is returned, owned by no one in the
   heap, with no children; nothing is allocated or freed. *)
Definition detached (M : heap) (cq gq : nat) (cc : sym) (pre post : list (sym * value)) (f : sym) (p : option nat)
    (t : tree) (n : nat) (s : state) (r : rv) : Prop :=
  n <= next s /\ map fst (memory s) = map fst M /\ touches (cq :: cells t) M (memory s) /\
  match hdetach t with
  | Some (c, ck, cv, hc, t') => r = RVal (owner c) /\
      lookup cq (memory s) = Some (Cell gq (holder cc pre post f (owner_of t'))) /\ nodes_in (memory s) p t' /\
      exists g pc, lookup c (memory s) = Some (Cell g (node ck cv Leaf Leaf pc hc))
  | None => False
  end.

Lemma detach_leaf_spec : forall refuse tk tv less, steady less -> forall M n cq gq cc pre post f p a k v h r,
  lookup cq M = Some (Cell gq (holder cc pre post f (owner a))) -> apart f pre ->
  nodes_in M p (Branch Leaf a k v h r) -> NoDup (cq :: cells (Branch Leaf a k v h r)) -> below n M ->
  wp (table_run refuse tk tv less tb_detach_first [RLoc (member (at_cell cq) f)])
     (detached M cq gq cc pre post f p (Branch Leaf a k v h r) n) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n cq gq cc pre post f p a k v h r Lq Ap N ND B0.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct N as [[ga La] [_ Nr]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  cbn [cells app] in ND. pose proof ND as ND0. nodup_split.
  assert (Dqa : cq <> a) by nd.
  pose proof (fun c (I : In c (cells r)) => nodes_cells_below _ _ _ _ _ Nr B0 I) as Cr.
  destruct r as [|rl b kb vb hb rr].
  2: destruct Nr as [[gb Lb] [Nrl Nrr]]; assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb);
     nodup_split; assert (Dqb : cq <> b) by nd; assert (Dab : a <> b) by nd.
  all: table_enter_as tb_detach_first detach_fn; cbn; rstep.
  all: unfold detached; cbn [hdetach memory next].
  all: split; [lia|]; split; [rewrite ?map_fst_put; reflexivity|].
  all: split; [intros c Hc; rewrite !lookup_put_other by (intro E; subst; apply Hc; repeat (first [rewrite in_app_iff | progress cbn [cells In app]]); intuition); reflexivity|].
  all: split; [reflexivity|]; split; [look; reflexivity|]; split; [| eexists _, _; look; reflexivity].
  1: exact I.
  cbn [nodes_in]. split; [exists gb; look; reflexivity|].
  split; (eapply nodes_in_frame; [| eassumption]); intros c I; rewrite !lookup_put_other by nd; reflexivity.
Qed.

(* detach_first(root) on every nonempty tree: hdetach's node and tree. *)
Theorem detach_spec : forall refuse tk tv less, steady less -> forall t M n cq gq cc pre post f p,
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) -> below n M -> heights_ok t -> avl_balanced (shape t) ->
  (depth t < 2 ^ 28)%Z -> t <> Leaf ->
  wp (table_run refuse tk tv less tb_detach_first [RLoc (member (at_cell cq) f)])
     (detached M cq gq cc pre post f p t n) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St t. induction t as [|l IHl a k v h r _];
    intros M n cq gq cc pre post f p Lq Ap Nt ND B0 Hs Av Dt NL; [contradiction|].
  destruct l as [|ll b kb vb hb lr]; [eapply (detach_leaf_spec _ _ _ _ St); eassumption|].
  remember (Branch ll b kb vb hb lr) as l eqn:El. assert (Ln : l <> Leaf) by (rewrite El; discriminate).
change (owner_of (Branch l a k v h r)) with (owner a) in Lq.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct Nt as [[ga La] [Nl Nr]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  pose proof (fun c (I : In c (cells l)) => nodes_cells_below _ _ _ _ _ Nl B0 I) as Cl.
  pose proof (fun c (I : In c (cells r)) => nodes_cells_below _ _ _ _ _ Nr B0 I) as Cr.
  assert (Fq : ~ In cq (cells (Branch l a k v h r))) by (apply NoDup_cons_iff in ND; exact (proj1 ND)).
  assert (Dlr : forall c0, In c0 (cells l) -> ~ In c0 (a :: cells r))
    by (intros c0 I; apply nodup_tail in ND; cbn in ND; exact (nodup_app_apart _ _ _ ND I)).
  pose proof (nodup_child_left _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDl.
  pose proof (nodup_child_right _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDr.
  assert (Dar : ~ In a (cells r)) by (apply NoDup_cons_iff in NDr; exact (proj1 NDr)).
  assert (Dal : ~ In a (cells l)) by (apply NoDup_cons_iff in NDl; exact (proj1 NDl)).
  assert (Dqa : cq <> a) by (intros ->; apply Fq; cbn; apply in_or_app; right; left; reflexivity).
  destruct (heights_children _ _ _ _ _ _ Hs) as [Hdl Hdr]. rewrite depth_branch in Dt.
  destruct Hs as [HSl [HSr HSh]]. destruct Av as [AVl [AVr _]].
  destruct (hdetach_branch l Ln) as [c [ck [cv [hc [l' Ei]]]]].
  destruct (hdetach_parts _ _ _ _ _ _ Ei) as [Cc Rc].
  destruct (hdetach_avl _ _ _ _ _ _ HSl AVl Ei) as [HSl' [AVl' Dl']].
  assert (NDm : NoDup (cq :: cells (Branch l' a k v h r))).
  { apply (nodup_drop2 cq c). cbn [cells] in ND |- *. rewrite Cc in ND. exact ND. }
  assert (Cl' : forall x, In x (cells l') -> In x (cells l)) by (intros x I; rewrite Cc; right; exact I).
  assert (Cin : In c (cells l)) by (rewrite Cc; left; reflexivity).
  assert (Ol : owned l = Some (VPtr (Some (at_cell b)))) by (rewrite El; reflexivity).
  table_enter_as tb_detach_first detach_fn. cbn. rstep. rewrite Ol. cbn. rstep.
  eapply wp_mono;
    [ eapply (IHl M n a ga s_node [(s_row, VPair k v)] _ s_left (Some a));
      [ rewrite La, node_left_holder; reflexivity | apply apart_left | exact Nl | exact NDl | exact B0 | exact HSl
      | exact AVl | lia | exact Ln ]
    | intros [M3 n3] r3 Post | intros ? ? [] ].
  destruct Post as [Hn3 [Sp3 [To3 Post]]]; cbn [memory next] in Hn3, Sp3, To3, Post. rewrite Ei in Post.
  destruct Post as [-> [La3 [Nl3 [gc [pc Lc3]]]]].
  assert (B3 : below n3 M3) by (eapply below_spine_le; [exact Sp3 | exact B0 | exact Hn3]).
  rstep.
  eapply wp_mono;
    [ apply (rebalance_spec refuse tk tv less St _ _ cq gq cc pre post f p (Branch l' a k v h r));
      [ rewrite lookup_cons_ne by lia; rewrite To3; [exact Lq | intros [E|E]; [lia | apply Fq; cbn; apply in_or_app; left; exact E]]
      | exact Ap
      | apply nodes_in_cons; [| exact B3]; split; [exists ga; rewrite La3, node_left_holder; reflexivity |]; split;
          [ exact Nl3
          | eapply nodes_in_frame; [| exact Nr]; intros x I; rewrite To3; [reflexivity |];
            intros [E|E]; [subst; exact (Dar I) | exact (Dlr _ E (or_intror I))] ]
      | exact NDm | apply below_cons; [eapply below_le; [exact B3 | lia] | lia]
      | split; [lia | split; [apply heights_low; [exact HSl' | lia] | apply heights_low; [exact HSr | lia]]] ]
    | intros [M5 n5] r5 [Sp5 [To5 [Lq5 [N5 Hn5]]]] | intros ? ? [] ].
  cbn [memory next] in Sp5, To5, Lq5, N5, Hn5.
  assert (Out : forall x, In x (cq :: cells (Branch l' a k v h r)) -> x < n).
  { intros x [<-|I]; [exact Qn|]. cbn in I. apply in_app_or in I. destruct I as [I|[<-|I]];
      [exact (Cl _ (Cl' _ I)) | exact An | exact (Cr _ I)]. }
  assert (Rn5 : lookup n3 M5 = Some (Cell 0 (owner c)))
    by (rewrite To5; [apply lookup_cons_eq | intro I; specialize (Out _ I); lia]).
  destruct (spine_head M5 n3 (map fst M3) _ Sp5 Rn5) as [R [E5 SqR]]. subst M5.
  rstep.
  unfold detached; cbn [memory next]. split; [lia|]. split; [rewrite SqR, Sp3; reflexivity|].
  assert (Cq : ~ In c (cq :: cells (Branch l' a k v h r))).
  { cbn [cells] in ND. rewrite Cc in ND. apply NoDup_cons_iff in ND. destruct ND as [N1 N2].
    apply NoDup_cons_iff in N2. destruct N2 as [N2 _]. intros [E|I]; [subst; apply N1; left; reflexivity | exact (N2 I)]. }
  split.
  { intros x Hx. destruct (Nat.eq_dec x n3) as [->|Nx].
    - rewrite (absent_same n M R n3 B0 ltac:(rewrite SqR, Sp3; reflexivity) ltac:(lia)).
      symmetry. apply (lookup_none_below n); [exact B0 | lia].
    - transitivity (lookup x ((n3, Cell 0 (owner c)) :: R)); [rewrite lookup_cons_ne by lia; reflexivity|].
      rewrite To5; [rewrite lookup_cons_ne by lia; apply To3 |].
      + intros [E|I]; [subst; apply Hx; right; cbn; apply in_or_app; right; left; reflexivity|].
        apply Hx. right. cbn. apply in_or_app. left. exact I.
      + intros [E|I]; [subst; apply Hx; left; reflexivity|]. apply Hx. right. cbn in I |- *.
        apply in_app_or in I. apply in_or_app. destruct I as [I|I]; [left; exact (Cl' _ I) | right; exact I]. }
  rewrite hdetach_left by exact Ln. rewrite Ei. cbv beta iota.
  split; [reflexivity|]. rewrite lookup_cons_ne in Lq5 by lia. split; [exact Lq5|]. split.
  - eapply nodes_in_frame; [| exact N5]. intros x I. rewrite cells_rebalance in I.
    pose proof (Out x (or_intror I)). rewrite lookup_cons_ne by lia. reflexivity.
  - exists gc, pc. transitivity (lookup c ((n3, Cell 0 (owner c)) :: R)); [rewrite lookup_cons_ne by (specialize (Cl _ Cin); lia); reflexivity|].
    rewrite To5 by exact Cq. rewrite lookup_cons_ne by (specialize (Cl _ Cin); lia). exact Lc3.
Qed.
