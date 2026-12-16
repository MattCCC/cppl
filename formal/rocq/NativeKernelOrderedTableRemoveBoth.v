(* detail::OrderedTable::remove from its source where the key is in the root and both children are there: the first
   node of the right subtree is detached and takes the root's place. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveDetach NativeKernelOrderedTableRemoveHere.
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
#[local] Arguments detached : simpl never.


Lemma hdetach_height : forall t c ck cv hc t', heights_ok t -> hdetach t = Some (c, ck, cv, hc, t') -> (0 < hc <= depth t)%Z.
Proof.
  induction t as [|l IHl a k v h r _]; intros c ck cv hc t' H E; [discriminate|].
  destruct (heights_children _ _ _ _ _ _ H) as [Dl Dr]. rewrite depth_branch. destruct H as [Hl _].
  destruct l as [|ll b kb vb hb lr].
  - cbn in E. injection E as <- <- <- <- <-. lia.
  - rewrite hdetach_left in E by discriminate.
    destruct (hdetach (Branch ll b kb vb hb lr)) as [[[[[c0 ck0] cv0] hc0] l0]|] eqn:El; [|discriminate].
    injection E as <- <- <- <- <-. specialize (IHl _ _ _ _ _ Hl eq_refl). lia.
Qed.

(* The key found in a node with both children: the first node of the right subtree takes its place. *)
Lemma remove_here_both : forall refuse tk tv less dom ltb, steady less -> forall M n cq gq cc pre post f p
    ll b kb vb hb lr rl d kd vd hd rr a k v h kq x,
  strict_weak dom less ltb -> ltb x k = false -> ltb k x = false ->
  lookup cq M = Some (Cell gq (holder cc pre post f (owner a))) -> apart f pre ->
  nodes_in M p (Branch (Branch ll b kb vb hb lr) a k v h (Branch rl d kd vd hd rr)) ->
  NoDup (cq :: cells (Branch (Branch ll b kb vb hb lr) a k v h (Branch rl d kd vd hd rr))) -> below n M ->
  heights_ok (Branch (Branch ll b kb vb hb lr) a k v h (Branch rl d kd vd hd rr)) ->
  avl_balanced (shape (Branch (Branch ll b kb vb hb lr) a k v h (Branch rl d kd vd hd rr))) ->
  (h < 2 ^ 28)%Z -> dom k -> dom x -> fetch M kq = Some x ->
  wp (table_run refuse tk tv less tb_remove [RLoc (member (at_cell cq) f); RLoc kq])
     (erased ltb x M cq gq cc pre post f p (Branch (Branch ll b kb vb hb lr) a k v h (Branch rl d kd vd hd rr)) n)
     (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less dom ltb St M n cq gq cc pre post f p ll b kb vb hb lr rl d kd vd hd rr a k v h kq x
    SW E1 E2 Lq Ap N ND B0 Hs Av Dt Dk Dx Fk.
  assert (Qn : cq < n) by exact (lookup_below _ _ _ _ B0 Lq).
  pose proof (fun c (I : In c (cells (Branch (Branch ll b kb vb hb lr) a k v h (Branch rl d kd vd hd rr))))
    => nodes_cells_below _ _ _ _ _ N B0 I) as Call.
  destruct N as [[ga La] [Nl Nr]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  pose proof Nr as Nr0. destruct Nl as [[gb Lb] [Nll Nlr]]. assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb).
  assert (Fq : ~ In cq (cells (Branch ll b kb vb hb lr) ++ a :: cells (Branch rl d kd vd hd rr)))
    by exact (proj1 (proj1 (NoDup_cons_iff _ _) ND)).
  assert (Dlr : forall y, In y (cells (Branch ll b kb vb hb lr)) -> ~ In y (a :: cells (Branch rl d kd vd hd rr)))
    by (intros y I; exact (nodup_app_apart (cells (Branch ll b kb vb hb lr)) (a :: cells (Branch rl d kd vd hd rr)) y
          (nodup_tail _ _ ND) I)).
  assert (NDr : kept (NoDup (a :: cells (Branch rl d kd vd hd rr))))
    by exact (nodup_child_right _ _ _ _ _ _ (nodup_tail _ _ ND)).
  destruct (heights_children _ _ _ _ _ _ Hs) as [Hdl Hdr]. destruct Hs as [HSl [HSr _]]. destruct Av as [AVl [AVr _]].
  destruct (hdetach_branch (Branch rl d kd vd hd rr) ltac:(discriminate)) as [c [ck [cv [hc [r' Ei]]]]].
  destruct (hdetach_parts _ _ _ _ _ _ Ei) as [Cc Rc].
  destruct (hdetach_avl _ _ _ _ _ _ HSr AVr Ei) as [HSr' [AVr' Dr']].
  pose proof (hdetach_height _ _ _ _ _ _ HSr Ei) as Hc.
  assert (ND1 : NoDup (cq :: cells (Branch ll b kb vb hb lr) ++ a :: c :: cells r')) by (rewrite <- Cc; exact ND).
  assert (NDn : kept (NoDup (cq :: cells (Branch (Branch ll b kb vb hb lr) c ck cv hc r'))))
    by exact (NoDup_remove_1 (cq :: cells (Branch ll b kb vb hb lr)) (c :: cells r') a ND1).
  assert (Cn : c < n) by (apply Call; change (In c (cells (Branch ll b kb vb hb lr) ++ a :: cells (Branch rl d kd vd hd rr)));
    rewrite Cc; apply in_or_app; right; right; left; reflexivity).
  assert (Dqa : cq <> a) by (intros ->; apply Fq; apply in_or_app; right; left; reflexivity).
  assert (Rn : forall y, In y (a :: cells (Branch rl d kd vd hd rr)) -> y < n).
  { intros y [<-|I]; [exact An|]. apply Call.
    change (In y (cells (Branch ll b kb vb hb lr) ++ a :: cells (Branch rl d kd vd hd rr))). apply in_or_app. right. right. exact I. }
  assert (ND9 : kept (NoDup (cq :: cells (Branch ll b kb vb hb lr) ++ a :: c :: cells r'))) by exact ND1.
  pose proof ND1 as ND2. nodup_split.
  assert (Dqb : cq <> b) by nd2. assert (Dqc : cq <> c) by nd2. assert (Dab : a <> b) by nd2. assert (Dac : a <> c) by nd2.
  assert (Dbc : b <> c) by nd2.
  assert (Fr : forall y, In y (cells r') -> y <> cq /\ y <> a /\ y <> b /\ y <> c /\ y < n).
  { intros y I. split; [nd2|]. split; [nd2|]. split; [nd2|]. split; [nd2|]. apply Rn. right. rewrite Cc. right. exact I. }
  table_enter_as tb_remove remove_fn; cbn; rstep.
  eapply (wp_less dom); [exact SW | exact Dx | exact Dk |]; rewrite E1; cbn; rstep.
  eapply (wp_less dom); [exact SW | exact Dk | exact Dx |]; rewrite E2; cbn; rstep.
  lazymatch goal with |- wp _ ?K ?X _ => set (Kc := K); set (Xc := X) end.
  eapply wp_mono;
    [ apply (detach_spec refuse tk tv less St (Branch rl d kd vd hd rr) _ (S n) a ga s_node
        [(s_row, VPair k v); (s_left, owner_of (Branch ll b kb vb hb lr))]
        [(s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h)] s_right (Some a));
      [ look; reflexivity | apply apart_right
      | apply nodes_in_cons; [| apply below_put; exact B0]; eapply nodes_in_frame; [| exact Nr0]; intros y I;
        apply lookup_put_other; intros ->; apply Fq; apply in_or_app; right; right; exact I
      | exact NDr | below_tac | exact HSr | exact AVr | lia | discriminate ]
    | intros [M3 n3] r3 Post | intros ? ? [] ].
  destruct Post as [Hn3 [Sp3 [To3 Post]]]; cbn [memory next] in Hn3, Sp3, To3, Post. rewrite Ei in Post.
  destruct Post as [-> [La3 [Nr3 [gc [pc Lc3]]]]].
  assert (Ln3 : lookup n M3 = Some (Cell 0 (owner a))) by (rewrite To3; [apply lookup_cons_eq | intros I; specialize (Rn _ I); lia]).
  cbn [map fst] in Sp3. destruct (spine_head M3 n _ _ Sp3 Ln3) as [R3 [E3 SqR]]. subst M3.
  assert (T3 : forall y, y <> n -> ~ In y (a :: cells (Branch rl d kd vd hd rr)) ->
    lookup y R3 = lookup y (put cq (holder cc pre post f (VUniq None)) M)).
  { intros y Nn Ny. specialize (To3 y Ny). rewrite !lookup_cons_ne in To3 by exact Nn. exact To3. }
  assert (FL : forall y, In y (cells (Branch ll b kb vb hb lr)) -> lookup y R3 = lookup y M).
  { intros y I. rewrite T3; [apply lookup_put_other | | exact (Dlr y I)].
    - intros ->. apply Fq. apply in_or_app. left. exact I.
    - assert (y < n); [|lia]. apply Call.
      change (In y (cells (Branch ll b kb vb hb lr) ++ a :: cells (Branch rl d kd vd hd rr))). apply in_or_app. left. exact I. }
  assert (Lq3 : lookup cq R3 = Some (Cell gq (holder cc pre post f (VUniq None)))).
  { rewrite T3; [erewrite lookup_put_same by exact Lq; reflexivity | lia |].
    intros [E|I]; apply Fq; apply in_or_app; right; [left; exact E | right; exact I]. }
  assert (Lb3 : lookup b R3 = Some (Cell gb (node kb vb ll lr (Some a) hb))).
  { rewrite FL; [exact Lb|]. change (In b (cells ll ++ b :: cells lr)). apply in_or_app. right. left. reflexivity. }
  rewrite lookup_cons_ne in La3, Lc3 by lia.
  assert (La3' : lookup a R3 = Some (Cell ga (node k v (Branch ll b kb vb hb lr) r' p h))) by (rewrite La3; reflexivity).
  clear La3. rename La3' into La3.
  assert (Nr3' : nodes_in R3 (Some a) r').
  { eapply nodes_in_frame; [| exact Nr3]. intros y I. symmetry. apply lookup_cons_ne.
    assert (y < n); [|lia]. apply Rn. right. rewrite Cc. right. exact I. }
  clear Nr3. rename Nr3' into Nr3.
  subst Kc Xc. cbn. rstep.
  rewrite map_fst_put in SqR.
  assert (B3 : below n3 R3) by (eapply below_spine_le; [exact SqR | exact B0 | lia]).
  assert (Lo : low (Branch (Branch ll b kb vb hb lr) c ck cv hc r')).
  { apply low_branch; [lia | apply heights_low; [exact HSl | lia] | apply heights_low; [exact HSr' | lia]]. }
  assert (Out : forall y, ~ In y (cq :: cells (Branch (Branch ll b kb vb hb lr) a k v h (Branch rl d kd vd hd rr))) ->
    ~ In y (cq :: a :: cells (Branch (Branch ll b kb vb hb lr) c ck cv hc r'))).
  { intros y Hy I. apply Hy. destruct I as [E|[E|I]]; [left; exact E | right | right].
    - change (In y (cells (Branch ll b kb vb hb lr) ++ a :: cells (Branch rl d kd vd hd rr))). apply in_or_app. right. left. exact E.
    - change (In y (cells (Branch ll b kb vb hb lr) ++ c :: cells r')) in I.
      change (In y (cells (Branch ll b kb vb hb lr) ++ a :: cells (Branch rl d kd vd hd rr))). rewrite Cc.
      apply in_app_or in I. apply in_or_app. destruct I as [I|I]; [left; exact I | right; right; exact I]. }
  assert (Away : forall y, ~ In y (cq :: cells (Branch (Branch ll b kb vb hb lr) a k v h (Branch rl d kd vd hd rr))) ->
    ~ In y (a :: cells (Branch rl d kd vd hd rr))).
  { intros y Hy I. apply Hy. right. change (In y (cells (Branch ll b kb vb hb lr) ++ a :: cells (Branch rl d kd vd hd rr))).
    apply in_or_app. right. exact I. }
  assert (NDL : NoDup (cells ll ++ b :: cells lr)) by exact (nodup_app_left _ _ (nodup_tail _ _ ND9)).
  assert (NDR : NoDup (cells r')) by exact (nodup_tail _ _ (nodup_tail _ _ (nodup_app_right _ _ (nodup_tail _ _ ND9)))).
  assert (FLd : forall y, In y (cells ll) \/ In y (cells lr) -> y <> cq /\ y <> a /\ y <> b /\ y <> c /\ ~ In y (cells r')).
  { intros y I. assert (IL : In y (cells (Branch ll b kb vb hb lr)))
      by (destruct I as [I|I]; change (In y (cells ll ++ b :: cells lr)); apply in_or_app; [left | right; right]; exact I).
    pose proof (nodup_app_apart _ _ y (nodup_tail _ _ ND9) IL) as Ap1.
    assert (Hq : y <> cq) by (intros ->; apply (proj1 (proj1 (NoDup_cons_iff _ _) ND9)); apply in_or_app; left; exact IL).
    assert (Hb : y <> b).
    { intros ->. destruct I as [I|I]; [exact (nodup_app_apart _ _ b NDL I (or_introl eq_refl)) |].
      pose proof (nodup_app_right _ _ NDL) as N2. apply NoDup_cons_iff in N2. exact (proj1 N2 I). }
    split; [exact Hq|]. split; [intros ->; apply Ap1; left; reflexivity|]. split; [exact Hb|].
    split; [intros ->; apply Ap1; right; left; reflexivity | intros I'; apply Ap1; right; right; exact I']. }
  destruct r' as [|r1 e ke ve he r2].
  2: destruct Nr3 as [[ge Le] [Nr1 Nr2]]; destruct (Fr e ltac:(cbn [cells]; apply in_or_app; right; left; reflexivity)) as [Deq [Dea [Deb [Dec Den]]]];
     pose proof (nodup_child_left _ _ _ _ _ _ NDR) as NR1; pose proof (nodup_child_right _ _ _ _ _ _ NDR) as NR2;
     apply NoDup_cons_iff in NR1, NR2;
     assert (FRd : forall y, In y (cells r1) \/ In y (cells r2) -> y <> cq /\ y <> a /\ y <> b /\ y <> c /\ y <> e)
       by (intros y I; assert (I' : In y (cells (Branch r1 e ke ve he r2)))
             by (destruct I as [I|I]; cbn [cells]; apply in_or_app; [left | right; right]; exact I);
           destruct (Fr y I') as [F1 [F2 [F3 [F4 _]]]]; split; [exact F1|]; split; [exact F2|]; split; [exact F3|];
           split; [exact F4|]; intros ->; destruct I as [I|I]; [exact (proj1 NR1 I) | exact (proj1 NR2 I)]).
  all: cbn; rstep.
  1: eapply wp_mono;
    [ apply (rebalance_spec refuse tk tv less St _ n3 cq gq cc pre post f p (Branch (Branch ll b kb vb hb lr) c ck cv hc Leaf));
      [ rlook; reflexivity | exact Ap | | exact NDn | apply below_dropped; below_tac | exact Lo ]
    | intros [M5 n5] r5 [Sp5 [To5 [Lq5 [N5 Hn5]]]] | intros ? ? [] ].
  3: eapply wp_mono;
    [ apply (rebalance_spec refuse tk tv less St _ n3 cq gq cc pre post f p (Branch (Branch ll b kb vb hb lr) c ck cv hc (Branch r1 e ke ve he r2)));
      [ rlook; reflexivity | exact Ap | | exact NDn | apply below_dropped; below_tac | exact Lo ]
    | intros [M5 n5] r5 [Sp5 [To5 [Lq5 [N5 Hn5]]]] | intros ? ? [] ].
  1,3: cbn [nodes_in]; split; [eexists; rlook; reflexivity|]; split;
       [ split; [eexists; rlook; reflexivity|]; split; (eapply nodes_in_frame; [| eassumption]); intros y I;
         destruct (FLd y ltac:(first [left; exact I | right; exact I])) as [Y1 [Y2 [Y3 [Y4 Y5]]]];
         try (assert (Y6 : y <> e) by (intros ->; apply Y5; cbn [cells]; apply in_or_app; right; left; reflexivity));
         frame_neq; apply FL; change (In y (cells ll ++ b :: cells lr)); apply in_or_app; first [left; exact I | right; right; exact I] | ].
  1: exact I.
  1: split; [eexists; rlook; reflexivity|]; split; (eapply nodes_in_frame; [| eassumption]); intros y I;
     destruct (FRd y ltac:(first [left; exact I | right; exact I])) as [Y1 [Y2 [Y3 [Y4 Y6]]]]; frame_neq; reflexivity.
  all: cbn [memory next] in Sp5, To5, Lq5, N5, Hn5; rstep.
  all: unfold erased; cbn [memory next]; split; [lia|]; cbn [hremove]; rewrite E1, E2; cbv beta iota; rewrite Ei; cbv beta iota.
  all: split; [reflexivity|]; split; [rewrite Sp5; apply drop_spine; rewrite !map_fst_put; exact SqR|].
  all: split; [| split; [exact Lq5 | exact N5]].
  all: intros y Hy; pose proof (Out y Hy) as Hy'; pose proof (Away y Hy) as Ha.
  all: rewrite To5 by (intros [E|I]; apply Hy'; [left; exact E | right; right; exact I]).
  all: assert (Y1 : y <> cq) by (intros ->; apply Hy'; left; reflexivity); assert (Y2 : y <> a) by (intros ->; apply Hy'; right; left; reflexivity);
       assert (Y3 : y <> b) by (intros ->; apply Hy'; in_fast); assert (Y4 : y <> c) by (intros ->; apply Hy'; in_fast).
  2: assert (Y6 : y <> e) by (intros ->; apply Hy'; in_fast).
  all: frame_neq.
  all: destruct (Nat.eq_dec y n) as [->|Nn];
    [ rewrite (absent_same n M R3 n B0 SqR ltac:(lia)); symmetry; apply (lookup_none_below n); [exact B0 | lia]
    | rewrite (T3 y Nn Ha); apply lookup_put_other; exact Y1 ].
Qed.
