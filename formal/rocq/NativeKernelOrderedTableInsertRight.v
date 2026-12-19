(* detail::OrderedTable insertion from its source: insert into the right subtree, and insert on every tree. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert NativeKernelOrderedTableInsertLeft.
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
#[local] Arguments dereference_heap : simpl never.

#[local] Arguments depth : simpl never.
#[local] Arguments owner_of : simpl never.
#[local] Arguments refreshed : simpl never.
#[local] Arguments forwarding : simpl never.
#[local] Arguments class_templates : simpl never.
#[local] Arguments blank : simpl never.

(* A key after the node's: insert into the right subtree, then rebalance. *)
Lemma insert_right : forall refuse tk tv less dom ltb, steady less -> forall l a k v h r,
  insert_ok refuse tk tv less dom ltb r ->
  insert_case refuse tk tv less dom ltb (Branch l a k v h r) (fun x => ltb x k = false /\ ltb k x = true).
Proof.
  intros refuse tk tv less dom ltb St l a k v h r IHr
    M n cq gq cc pre post f p kq rk x rs xv M1 M2 [E1 E2] SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Rk Fk Tk Sk Mv Away.
  change (owner_of (Branch l a k v h r)) with (owner a) in Lq.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  destruct Nt as [[ga La] [Nl Nr]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  pose proof (fetch_below _ _ _ _ B0 Fk) as Kn. assert (B1 : below n M1) by exact (taken_below _ _ _ _ _ Tk B0).
  assert (Vn : forall c, In c (sources rs) -> c < n) by (intros c Ic; exact (made_root _ _ _ _ _ _ _ Mv B1 Ic)).
  assert (Fm : forall c0, c0 = cq \/ In c0 (cells (Branch l a k v h r)) -> lookup c0 M2 = lookup c0 M).
  { intros c0 I.
    assert (S1 : ~ In c0 (sources rs)) by (intro I'; apply (Away c0 (or_intror I')); destruct I as [<-|I]; [left; reflexivity | right; exact I]).
    assert (S2 : c0 <> source rk) by (intro E; apply (Away c0 (or_introl (eq_sym E))); destruct I as [<-|I]; [left; reflexivity | right; exact I]).
    rewrite (made_other _ _ _ _ _ _ Mv S1), (taken_other _ _ _ _ _ Tk S2). reflexivity. }
  assert (Lq2 : lookup cq M2 = Some (Cell gq (holder cc pre post f (owner a)))) by (rewrite (Fm cq (or_introl eq_refl)); exact Lq).
  assert (B2 : below n M2) by exact (made_below _ _ _ _ _ _ Mv B1).
  pose proof (fun c (I : In c (cells l)) => nodes_cells_below _ _ _ _ _ Nl B0 I) as Cl.
  pose proof (fun c (I : In c (cells r)) => nodes_cells_below _ _ _ _ _ Nr B0 I) as Cr.
  assert (Fq : ~ In cq (cells (Branch l a k v h r))) by (apply NoDup_cons_iff in ND; exact (proj1 ND)).
  assert (Dlr : forall c0, In c0 (cells l) -> ~ In c0 (a :: cells r))
    by (intros c0 I; apply nodup_tail in ND; cbn in ND; exact (nodup_app_apart _ _ _ ND I)).
  destruct (heights_children _ _ _ _ _ _ Hs) as [Hdl Hdr]. rewrite depth_branch in Dt.
  destruct Hs as [HSl [HSr HSh]]. destruct Av as [AVl [AVr AVg]].
  cbn [rows] in Dr. apply Forall_app in Dr. destruct Dr as [Drl Dkr]. apply Forall_cons_iff in Dkr. destruct Dkr as [Dk Drr]. cbn in Dk.
  assert (NDt : kept (NoDup (cq :: cells (Branch l a k v h r)))) by exact ND.
  pose proof (nodup_child_left _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDl.
  pose proof (nodup_child_right _ _ _ _ _ _ (nodup_tail _ _ ND)) as NDr.
  assert (Dar : ~ In a (cells r)) by (apply NoDup_cons_iff in NDr; exact (proj1 NDr)).
  assert (Dal : ~ In a (cells l)) by (apply NoDup_cons_iff in NDl; exact (proj1 NDl)).
  assert (Awr : forall c, In c (source rk :: sources rs) -> ~ In c (a :: cells r)).
  { intros c Ic Il. apply (Away c Ic). right. cbn. apply in_or_app. destruct Il as [<- | Il]; [right; left; reflexivity | right; right; exact Il]. }
  table_enter_as tb_insert insert_fn. cbn.
  destruct Rk as [-> | ->]; istep.
  all: eapply (wp_less dom); [exact SW | exact Dx | exact Dk |]; rewrite E1; cbn; istep.
  all: eapply (wp_less dom); [exact SW | exact Dk | exact Dx |]; rewrite E2; cbn; istep.
  all: rewrite app_nil_r; eapply wp_mono;
    [ eapply (IHr _ _ a ga s_node [(s_row, VPair k v); (s_left, owner_of l)] _ s_right (Some a) kq _ x rs xv);
      [ exact SW | rewrite !lookup_cons_ne by lia; rewrite La, node_right_holder; reflexivity | apply apart_right
      | apply nodes_in_cons; [apply nodes_in_cons; [exact Nr | exact B0] | apply below_cons; [eapply below_le; [exact B0 | lia] | lia]]
      | exact NDr | apply below_cons; [apply below_cons; [eapply below_le; [exact B0 | lia] | lia] | lia]
      | exact HSr | exact AVr | lia | exact Drr | exact Dx | first [left; reflexivity | right; reflexivity]
      | rewrite !fetch_cons_other by (cbn; lia); exact Fk
      | apply taken_cons; [apply taken_cons; [exact Tk | cbn; lia] | cbn; lia] | exact Sk
      | apply made_cons; [apply made_cons; [exact Mv | intros Ic; specialize (Vn _ Ic); lia] | intros Ic; specialize (Vn _ Ic); lia]
      | exact Awr ]
    | intros [M3 n3] r3 Post | intros [M3 n3] e3 Exc ].
  all: cycle 1.
  1,3: destruct Exc as [Miss [[Em He] | [Em He]]]; cbn in Em; subst M3; cbn [popping memory next];
    (refine (conj eq_refl (conj eq_refl _)); split;
    [cbn [hinsert]; rewrite E1, E2; destruct (hinsert ltb x xv 0 r) as [[? ?] flag];
     cbn [snd] in Miss; subst flag; reflexivity
    |first [right; exact (conj eq_refl He) | left; split; [reflexivity|];
        destruct He as [[j [Time F]]|H]; [left; exists j; split; [cbn [next] in *; lia|exact F]|right; exact H]]]).
  all: destruct Post as [Hn3 [Bs3 [b [Hb Hins]]]]; cbn [memory next] in Hn3, Bs3, Hins.
  all: pose proof (hinsert_cells ltb x xv b r) as Pc; destruct (hinsert ltb x xv b r) as [[r' c] [|]] eqn:Ei.
  all: try solve [destruct Hins as [Hr3 Em]; subst M3; destruct Hr3 as [-> | ->]; (istep;
    unfold inserted; cbn [memory next]; split; [lia|]; split; [eapply below_le; [exact B0 | lia]|];
    exists b; split; [lia|]; cbn [hinsert]; rewrite E1, E2, Ei; split; [right; reflexivity | reflexivity])].
  all: destruct Hins as [Hr3 [Grant [Sp3 [To3 [La3 Nr3]]]]].
  all: assert (Rs : lookup (S n) M3 = Some (Cell 0 (VObj s_pair [(s_first, VPtr None); (s_second, VInt KBool 0)])))
    by (rewrite To3; [apply lookup_cons_eq | intros [E|[E|E]]; [lia | lia | specialize (Cr _ E); lia]]).
  all: assert (Rp : lookup n M3 = Some (Cell 0 (VPtr (option_map at_cell p))))
    by (rewrite To3; [rewrite lookup_cons_ne by lia; apply lookup_cons_eq | intros [E|[E|E]]; [lia | lia | specialize (Cr _ E); lia]]).
  all: assert (Inr : forall c0, In c0 (cells r') -> c0 = b \/ In c0 (cells r))
    by (intros c0 I; apply (Permutation_in _ Pc) in I; destruct I as [<-|I]; [left; reflexivity | right; exact I]).
  all: pose proof (hinsert_avl ltb x xv b r HSr AVr) as Hav; rewrite Ei in Hav; cbn [fst] in Hav; destruct Hav as [HSr' [AVr' Dr']].
  all: assert (Lq3 : lookup cq M3 = Some (Cell gq (holder cc pre post f (owner a))))
    by (rewrite To3; [rewrite !lookup_cons_ne by lia; exact Lq2 |];
    intros [E|[E|E]]; [lia | subst; apply Fq; cbn; apply in_or_app; right; left; reflexivity | apply Fq; cbn; apply in_or_app; right; right; exact E]).
  all: assert (Fl : forall c0, In c0 (cells l) -> lookup c0 M3 = lookup c0 M).
  all: try (intros c0 I; rewrite To3;
    [ rewrite !lookup_cons_ne by (specialize (Cl _ I); lia); apply Fm; right; cbn; apply in_or_app; left; exact I
    | intros [E|[E|E]]; [specialize (Cl _ I); lia | subst; exact (Dal I) | exact (Dlr _ I (or_intror E))] ]).
  all: assert (NDm : NoDup (cq :: cells (Branch l a k v h r'))).
  all: try (apply (Permutation_NoDup (l := cq :: b :: cells (Branch l a k v h r)));
    [ apply perm_skip; cbn [cells]; eapply perm_trans; [exact (Permutation_middle (cells l) (a :: cells r) b) |];
      apply Permutation_app_head; eapply perm_trans; [apply perm_swap |]; apply perm_skip; exact (Permutation_sym Pc)
    | apply nodup_insert2; [exact ND | intros [E|E]; [lia | cbn in E; apply in_app_or in E;
        destruct E as [E|[E|E]]; [specialize (Cl _ E) | | specialize (Cr _ E)]; lia]] ]).
  all: destruct Hr3 as [-> | ->]; istep.
  all: eapply wp_mono;
    [ apply (rebalance_spec refuse tk tv less St _ _ cq gq cc pre post f p (Branch l a k v h r'));
      [ rewrite lookup_update_other by lia; exact Lq3 | exact Ap
      | split; [exists ga; rewrite lookup_update_other by lia; rewrite La3, node_right_holder; reflexivity |]; split;
        [ eapply nodes_in_frame; [| exact Nl]; intros c0 I; rewrite lookup_update_other by (specialize (Cl _ I); lia); exact (Fl _ I)
        | eapply nodes_in_frame; [| exact Nr3]; intros c0 I; apply lookup_update_other;
          destruct (Inr _ I) as [<-|I']; [lia | specialize (Cr _ I'); lia] ]
      | exact NDm | apply below_update; exact Bs3
      | split; [lia | split; [apply heights_low; [exact HSl | lia] | apply heights_low; [exact HSr' | lia]]] ]
    | intros [M5 n5] r5 [Sp5 [To5 [Lq5 [N5 Hn5]]]] | intros ? ? [] ].
  all: cbn [memory next] in Sp5, To5, Lq5, N5, Hn5.
  all: assert (Out : forall c0, In c0 (cq :: cells (Branch l a k v h r')) -> c0 = cq \/ c0 = b \/ c0 < n).
  all: try (intros c0 [<-|I]; [left; reflexivity | right]; cbn in I; apply in_app_or in I;
    destruct I as [I|[<-|I]]; [right; exact (Cl _ I) | right; exact An | destruct (Inr _ I) as [<-|I']; [left; reflexivity | right; exact (Cr _ I')]]).
  all: assert (Rs5 : lookup (S n) M5 = Some (Cell 1 (result_pair c true)))
    by (rewrite To5; [eapply lookup_update_same; exact Rs | intro I; destruct (Out _ I) as [E|[E|E]]; lia]).
  all: assert (Rp5 : lookup n M5 = Some (Cell 0 (VPtr (option_map at_cell p))))
    by (rewrite To5; [rewrite lookup_update_other by lia; exact Rp | intro I; destruct (Out _ I) as [E|[E|E]]; lia]).
  all: assert (Sq5 : map fst M5 = S n :: n :: map fst M2 ++ [b]) by (rewrite Sp5, update_spine, Sp3; reflexivity).
  all: assert (Bl5 : below n5 M5) by (eapply below_spine_le; [rewrite Sp5, update_spine; reflexivity | exact Bs3 | exact Hn5]).
  all: destruct (spine_head _ _ _ _ Sq5 Rs5) as [R1 [E5 Sq1]]; subst M5.
  all: rewrite lookup_cons_ne in Rp5 by lia.
  all: destruct (spine_head _ _ _ _ Sq1 Rp5) as [R [E6 SqR]]; subst R1.
  all: istep.
  all: unfold inserted; cbn [memory next]; split; [lia|]; split; [exact (below_tail _ _ _ _ (below_tail _ _ _ _ Bl5))|].
  all: exists b; split; [lia|]; cbn [hinsert]; rewrite E1, E2, Ei.
  all: split; [right; reflexivity|]; split; [eapply node_grant_before; [|exact Grant]; lia|]; split; [exact SqR|].
  all: rewrite !lookup_cons_ne in Lq5 by lia.
  all: split; [|split; [exact Lq5|]].
  all: try solve [eapply nodes_in_frame; [| exact N5]; intros c0 I; rewrite cells_rebalance in I;
    destruct (Out c0 (or_intror I)) as [E|[E|E]]; rewrite !lookup_cons_ne by lia; reflexivity].
  all: intros c0 Hc0.
  all: assert (Ht : ~ In c0 (cells (Branch l a k v h r))) by (intro I; apply Hc0; right; right; exact I).
  all: destruct (Nat.eq_dec c0 (S n)) as [->|N1]; [|destruct (Nat.eq_dec c0 n) as [->|N0]].
  all: try solve [rewrite (absent_spine n M2 R b (S n) B2 SqR ltac:(lia) ltac:(lia)), (lookup_none_below n M2 (S n) B2 ltac:(lia)); reflexivity].
  all: try solve [rewrite (absent_spine n M2 R b n B2 SqR ltac:(lia) ltac:(lia)), (lookup_none_below n M2 n B2 ltac:(lia)); reflexivity].
  all: transitivity (lookup c0 ((S n, Cell 1 (result_pair c true)) :: (n, Cell 0 (VPtr (option_map at_cell p))) :: R));
    [rewrite !lookup_cons_ne by lia; reflexivity |].
  all: rewrite To5; [rewrite lookup_update_other by lia; rewrite To3; [rewrite !lookup_cons_ne by lia; reflexivity |] |].
  all: first
    [ intros [E|[E|E]];
      [ apply Hc0; left; exact E
      | apply Ht; subst; cbn; apply in_or_app; right; left; reflexivity
      | apply Ht; cbn; apply in_or_app; right; right; exact E ]
    | intros [E|I];
      [ apply Hc0; right; left; exact E
      | cbn in I; apply in_app_or in I; destruct I as [I|[E|I]];
        [ apply Ht; cbn; apply in_or_app; left; exact I
        | apply Ht; subst; cbn; apply in_or_app; right; left; reflexivity
        | destruct (Inr _ I) as [E|I']; [apply Hc0; left; exact (eq_sym E) | apply Ht; cbn; apply in_or_app; right; right; exact I'] ] ] ].
Qed.

(* insert(root, parent, key, args...) on every tree: hinsert's tree and node, or the source's failures. *)
Theorem insert_spec : forall refuse tk tv less dom ltb, steady less -> forall t, insert_ok refuse tk tv less dom ltb t.
Proof.
  intros refuse tk tv less dom ltb St t. induction t as [|l IHl a k v h r IHr];
    intros M n cq gq cc pre post f p kq rk x rs xv M1 M2 SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Rk Fk Tk Sk Mv Away.
  { eapply insert_leaf; eassumption. }
  destruct (ltb x k) eqn:E1.
  { exact (insert_left refuse tk tv less dom ltb St l a k v h r IHl M n cq gq cc pre post f p kq rk x rs xv M1 M2 E1
      SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Rk Fk Tk Sk Mv Away). }
  destruct (ltb k x) eqn:E2.
  - exact (insert_right refuse tk tv less dom ltb St l a k v h r IHr M n cq gq cc pre post f p kq rk x rs xv M1 M2
      (conj E1 E2) SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Rk Fk Tk Sk Mv Away).
  - exact (insert_found refuse tk tv less dom ltb St l a k v h r M n cq gq cc pre post f p kq rk x rs xv M1 M2
      (conj E1 E2) SW Lq Ap Nt ND B0 Hs Av Dt Dr Dx Rk Fk Tk Sk Mv Away).
Qed.
