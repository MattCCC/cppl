(* detail::OrderedTable::remove from its source on every tree: the key's node is freed and the tree rebalanced on the
   way back up, or nothing changes when the key is absent. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveDetach NativeKernelOrderedTableRemoveHere NativeKernelOrderedTableRemoveBoth.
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
#[local] Arguments erased : simpl never.

Definition remove_ok (refuse : nat -> nat -> bool) (tk tv : rty) (less : precedes) (dom : value -> Prop)
    (ltb : value -> value -> bool) (t : tree) : Prop := forall M n cq gq cc pre post f p kq x,
  strict_weak dom less ltb ->
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) -> below n M ->
  heights_ok t -> avl_balanced (shape t) -> (depth t < 2 ^ 28)%Z -> Forall (fun row => dom (fst row)) (rows t) -> dom x ->
  fetch M kq = Some x ->
  wp (table_run refuse tk tv less tb_remove [RLoc (member (at_cell cq) f); RLoc kq])
     (erased ltb x M cq gq cc pre post f p t n) (fun _ _ => False) (State M n).

(* The same for the keys x with C x. *)
Definition remove_case (refuse : nat -> nat -> bool) (tk tv : rty) (less : precedes) (dom : value -> Prop)
    (ltb : value -> value -> bool) (t : tree) (C : value -> Prop) : Prop := forall M n cq gq cc pre post f p kq x,
  C x ->
  strict_weak dom less ltb ->
  lookup cq M = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in M p t -> NoDup (cq :: cells t) -> below n M ->
  heights_ok t -> avl_balanced (shape t) -> (depth t < 2 ^ 28)%Z -> Forall (fun row => dom (fst row)) (rows t) -> dom x ->
  fetch M kq = Some x ->
  wp (table_run refuse tk tv less tb_remove [RLoc (member (at_cell cq) f); RLoc kq])
     (erased ltb x M cq gq cc pre post f p t n) (fun _ _ => False) (State M n).

(* The empty tree: nothing to remove. *)
Lemma remove_leaf : forall refuse tk tv less dom ltb, steady less -> remove_ok refuse tk tv less dom ltb Leaf.
Proof.
  intros refuse tk tv less dom ltb St M n cq gq cc pre post f p kq x SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Fk.
  change (owner_of Leaf) with (VUniq None) in Lq.
  table_enter_as tb_remove remove_fn; cbn; rstep.
  unfold erased; cbn [hremove memory next]. split; [lia|]. split; reflexivity.
Qed.

(* The key before the node's: removed from the left subtree, then the node rebalanced. *)
Lemma remove_left : forall refuse tk tv less dom ltb, steady less -> forall l a k v h r,
  remove_ok refuse tk tv less dom ltb l ->
  remove_case refuse tk tv less dom ltb (Branch l a k v h r) (fun x => ltb x k = true).
Proof.
  intros refuse tk tv less dom ltb St l a k v h r IHl M n cq gq cc pre post f p kq x E1 SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Fk.
  change (owner_of (Branch l a k v h r)) with (owner a) in Lq.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct Nt as [[ga La] [Nl Nr]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  pose proof (fun c (I : In c (cells l)) => nodes_cells_below _ _ _ _ _ Nl B0 I) as Cl.
  pose proof (fun c (I : In c (cells r)) => nodes_cells_below _ _ _ _ _ Nr B0 I) as Cr.
  assert (Fq : ~ In cq (cells (Branch l a k v h r))) by (apply NoDup_cons_iff in ND; exact (proj1 ND)).
  assert (Dlr : forall c0, In c0 (cells l) -> ~ In c0 (a :: cells r))
    by (intros c0 I; apply nodup_tail in ND; cbn in ND; exact (nodup_app_apart _ _ _ ND I)).
  destruct (heights_children _ _ _ _ _ _ Hs) as [Hdl Hdr]. rewrite depth_branch in Dt.
  destruct Hs as [HSl [HSr HSh]]. destruct Av as [AVl [AVr AVg]].
  cbn [rows] in Dr. apply Forall_app in Dr. destruct Dr as [Drl Dkr]. apply Forall_cons_iff in Dkr. destruct Dkr as [Dk Drr]. cbn in Dk.
  pose proof (nodup_child_left _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDl.
  pose proof (nodup_child_right _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDr.
  assert (Dar : ~ In a (cells r)) by (apply NoDup_cons_iff in NDr; exact (proj1 NDr)).
  assert (Dal : ~ In a (cells l)) by (apply NoDup_cons_iff in NDl; exact (proj1 NDl)).
  assert (Dqa : cq <> a) by (intros ->; apply Fq; cbn; apply in_or_app; right; left; reflexivity).
  table_enter_as tb_remove remove_fn; cbn; rstep.
  eapply (wp_less dom); [exact SW | exact Dx | exact Dk |]; rewrite E1; cbn; rstep.
  eapply wp_mono;
    [ apply (IHl M n a ga s_node [(s_row, VPair k v)]
        [(s_right, owner_of r); (s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h)] s_left (Some a) kq x);
      [ exact SW | rewrite La, node_left_holder; reflexivity | apply apart_left | exact Nl | exact NDl | exact B0
      | exact HSl | exact AVl | lia | exact Drl | exact Dx | exact Fk ]
    | intros [M3 n3] r3 Post | intros ? ? [] ].
  pose proof (hremove_cells ltb x l) as Pc. pose proof (hremove_avl ltb x l HSl AVl) as Hav.
  unfold erased in Post. cbn [memory next] in Post. destruct (hremove ltb x l) as [l' [c|]] eqn:Ei; cbn [fst] in Hav.
  2: { destruct Post as [Hn3 [-> ->]]. rstep. unfold erased; cbn [hremove memory next]; rewrite E1, Ei.
       split; [lia|]. split; reflexivity. }
  destruct Post as [Hn3 [-> [Sp3 [To3 [La3 Nl3]]]]]. destruct Hav as [HSl' [AVl' Dl']].
  assert (Inl : forall c0, In c0 (cells l') -> In c0 (cells l))
    by (intros c0 I; apply (Permutation_in _ (Permutation_sym Pc)); right; exact I).
  assert (Lq3 : lookup cq M3 = Some (Cell gq (holder cc pre post f (owner a)))).
  { rewrite To3; [exact Lq|]. intros [E|E]; [exact (Dqa (eq_sym E)) | apply Fq; cbn; apply in_or_app; left; exact E]. }
  assert (NDm : NoDup (cq :: cells (Branch l' a k v h r))).
  { apply (nodup_drop2 cq c). apply (Permutation_NoDup (l := cq :: cells (Branch l a k v h r))); [| exact ND].
    apply perm_skip. exact (Permutation_app_tail (a :: cells r) Pc). }
  assert (B3 : below n3 M3) by (eapply below_spine_le; [exact Sp3 | apply below_dropped; exact B0 | exact Hn3]).
  rstep.
  eapply wp_mono;
    [ apply (rebalance_spec refuse tk tv less St M3 n3 cq gq cc pre post f p (Branch l' a k v h r));
      [ exact Lq3 | exact Ap
      | split; [exists ga; exact La3 |]; split;
        [ exact Nl3
        | eapply nodes_in_frame; [| exact Nr]; intros c0 I; apply To3;
          intros [E|E]; [subst; exact (Dar I) | exact (Dlr _ E (or_intror I))] ]
      | exact NDm | exact B3
      | apply low_branch; [lia | apply heights_low; [exact HSl' | lia] | apply heights_low; [exact HSr | lia]] ]
    | intros [M5 n5] r5 [Sp5 [To5 [Lq5 [N5 Hn5]]]] | intros ? ? [] ].
  cbn [memory next] in Sp5, To5, Lq5, N5, Hn5. rstep.
  unfold erased; cbn [hremove memory next]; rewrite E1, Ei. split; [lia|]. split; [reflexivity|].
  split; [rewrite Sp5; exact Sp3|]. split; [| split; [exact Lq5 | exact N5]].
  intros y Hy. rewrite To5; [apply To3|].
  - intros [E|E]; apply Hy; [right; cbn; apply in_or_app; right; left; exact E | right; cbn; apply in_or_app; left; exact E].
  - intros [E|E]; apply Hy; [left; exact E | right]. cbn [cells] in E |- *. apply in_app_or in E. apply in_or_app.
    destruct E as [E|E]; [left; exact (Inl _ E) | right; exact E].
Qed.

Lemma perm_right : forall (l r r' : list nat) a c, Permutation r (c :: r') -> Permutation (l ++ a :: r) (c :: l ++ a :: r').
Proof.
  intros l r r' a c P. transitivity (l ++ a :: c :: r'); [exact (Permutation_app_head _ (perm_skip a P))|].
  transitivity (l ++ c :: a :: r'); [exact (Permutation_app_head _ (perm_swap c a _))|].
  symmetry. apply Permutation_middle.
Qed.

(* The key after the node's: removed from the right subtree, then the node rebalanced. *)
Lemma remove_right : forall refuse tk tv less dom ltb, steady less -> forall l a k v h r,
  remove_ok refuse tk tv less dom ltb r ->
  remove_case refuse tk tv less dom ltb (Branch l a k v h r) (fun x => ltb x k = false /\ ltb k x = true).
Proof.
  intros refuse tk tv less dom ltb St l a k v h r IHr M n cq gq cc pre post f p kq x [E1 E2] SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Fk.
  change (owner_of (Branch l a k v h r)) with (owner a) in Lq.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct Nt as [[ga La] [Nl Nr]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  assert (Fq : ~ In cq (cells (Branch l a k v h r))) by (apply NoDup_cons_iff in ND; exact (proj1 ND)).
  assert (Dlr : forall c0, In c0 (cells l) -> ~ In c0 (a :: cells r))
    by (intros c0 I; apply nodup_tail in ND; cbn in ND; exact (nodup_app_apart _ _ _ ND I)).
  destruct (heights_children _ _ _ _ _ _ Hs) as [Hdl Hdr]. rewrite depth_branch in Dt.
  destruct Hs as [HSl [HSr HSh]]. destruct Av as [AVl [AVr AVg]].
  cbn [rows] in Dr. apply Forall_app in Dr. destruct Dr as [Drl Dkr]. apply Forall_cons_iff in Dkr. destruct Dkr as [Dk Drr]. cbn in Dk.
  pose proof (nodup_child_left _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDl.
  pose proof (nodup_child_right _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDr.
  assert (Dar : ~ In a (cells r)) by (apply NoDup_cons_iff in NDr; exact (proj1 NDr)).
  assert (Dal : ~ In a (cells l)) by (apply NoDup_cons_iff in NDl; exact (proj1 NDl)).
  assert (Dqa : cq <> a) by (intros ->; apply Fq; cbn; apply in_or_app; right; left; reflexivity).
  table_enter_as tb_remove remove_fn; cbn; rstep.
  eapply (wp_less dom); [exact SW | exact Dx | exact Dk |]; rewrite E1; cbn; rstep.
  eapply (wp_less dom); [exact SW | exact Dk | exact Dx |]; rewrite E2; cbn; rstep.
  eapply wp_mono;
    [ apply (IHr M n a ga s_node [(s_row, VPair k v); (s_left, owner_of l)]
        [(s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h)] s_right (Some a) kq x);
      [ exact SW | rewrite La, node_right_holder; reflexivity | apply apart_right | exact Nr | exact NDr | exact B0
      | exact HSr | exact AVr | lia | exact Drr | exact Dx | exact Fk ]
    | intros [M3 n3] r3 Post | intros ? ? [] ].
  pose proof (hremove_cells ltb x r) as Pc. pose proof (hremove_avl ltb x r HSr AVr) as Hav.
  unfold erased in Post. cbn [memory next] in Post. destruct (hremove ltb x r) as [r' [c|]] eqn:Ei; cbn [fst] in Hav.
  2: { destruct Post as [Hn3 [-> ->]]. rstep. unfold erased; cbn [hremove memory next]; rewrite E1, E2, Ei.
       split; [lia|]. split; reflexivity. }
  destruct Post as [Hn3 [-> [Sp3 [To3 [La3 Nr3]]]]]. destruct Hav as [HSr' [AVr' Dr']].
  assert (Inr : forall c0, In c0 (cells r') -> In c0 (cells r))
    by (intros c0 I; apply (Permutation_in _ (Permutation_sym Pc)); right; exact I).
  assert (Lq3 : lookup cq M3 = Some (Cell gq (holder cc pre post f (owner a)))).
  { rewrite To3; [exact Lq|]. intros [E|E]; [exact (Dqa (eq_sym E)) | apply Fq; cbn; apply in_or_app; right; right; exact E]. }
  assert (NDm : NoDup (cq :: cells (Branch l a k v h r'))).
  { apply (nodup_drop2 cq c). apply (Permutation_NoDup (l := cq :: cells (Branch l a k v h r))); [| exact ND].
    apply perm_skip. exact (perm_right (cells l) (cells r) (cells r') a c Pc). }
  assert (B3 : below n3 M3) by (eapply below_spine_le; [exact Sp3 | apply below_dropped; exact B0 | exact Hn3]).
  rstep.
  eapply wp_mono;
    [ apply (rebalance_spec refuse tk tv less St M3 n3 cq gq cc pre post f p (Branch l a k v h r'));
      [ exact Lq3 | exact Ap
      | split; [exists ga; exact La3 |]; split;
        [ eapply nodes_in_frame; [| exact Nl]; intros c0 I; apply To3; exact (Dlr _ I)
        | exact Nr3 ]
      | exact NDm | exact B3
      | apply low_branch; [lia | apply heights_low; [exact HSl | lia] | apply heights_low; [exact HSr' | lia]] ]
    | intros [M5 n5] r5 [Sp5 [To5 [Lq5 [N5 Hn5]]]] | intros ? ? [] ].
  cbn [memory next] in Sp5, To5, Lq5, N5, Hn5. rstep.
  unfold erased; cbn [hremove memory next]; rewrite E1, E2, Ei. split; [lia|]. split; [reflexivity|].
  split; [rewrite Sp5; exact Sp3|]. split; [| split; [exact Lq5 | exact N5]].
  intros y Hy. rewrite To5; [apply To3|].
  - intros [E|E]; apply Hy; right; cbn; apply in_or_app; right; [left; exact E | right; exact E].
  - intros [E|E]; apply Hy; [left; exact E | right]. cbn [cells] in E |- *. apply in_app_or in E. apply in_or_app.
    destruct E as [E|[E|E]]; [left; exact E | right; left; exact E | right; right; exact (Inr _ E)].
Qed.

(* remove(root, key) on every tree: hremove's tree and freed node, or nothing changed. *)
Theorem remove_spec : forall refuse tk tv less dom ltb, steady less -> forall t, remove_ok refuse tk tv less dom ltb t.
Proof.
  intros refuse tk tv less dom ltb St t. induction t as [|l IHl a k v h r IHr];
    intros M n cq gq cc pre post f p kq x SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Fk.
  { exact (remove_leaf refuse tk tv less dom ltb St M n cq gq cc pre post f p kq x SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Fk). }
  destruct (ltb x k) eqn:E1.
  { exact (remove_left refuse tk tv less dom ltb St l a k v h r IHl M n cq gq cc pre post f p kq x E1
      SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Fk). }
  destruct (ltb k x) eqn:E2.
  { exact (remove_right refuse tk tv less dom ltb St l a k v h r IHr M n cq gq cc pre post f p kq x (conj E1 E2)
      SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Fk). }
  assert (Dk : dom k) by (rewrite Forall_forall in Dr; apply (Dr (k, v)); cbn; apply in_or_app; right; left; reflexivity).
  rewrite depth_branch in Dt. change (owner_of (Branch l a k v h r)) with (owner a) in Lq.
  destruct l as [|ll b kb vb hb lr].
  { exact (remove_here_right refuse tk tv less dom ltb St M n cq gq cc pre post f p a k v h r kq x
      SW E1 E2 Lq Ap Nt ND B0 Hs Dt Dk Dx Fk). }
  destruct r as [|rl d kd vd hd rr].
  { exact (remove_here_left refuse tk tv less dom ltb St M n cq gq cc pre post f p ll b kb vb hb lr a k v h kq x
      SW E1 E2 Lq Ap Nt ND B0 Hs Dt Dk Dx Fk). }
  exact (remove_here_both refuse tk tv less dom ltb St M n cq gq cc pre post f p ll b kb vb hb lr rl d kd vd hd rr a k v h kq x
      SW E1 E2 Lq Ap Nt ND B0 Hs Av Dt Dk Dx Fk).
Qed.
