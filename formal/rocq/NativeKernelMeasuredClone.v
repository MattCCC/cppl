From Stdlib Require Import ZArith String List Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert.
From CppL Require Import NativeKernelOrderedTableCopy NativeKernelLinearState
  NativeKernelSubscriptAllocation NativeKernelSubtractSchedule.
From CppL Require Import NativeKernelScalarCloneNode NativeKernelCloneCalls.
From CppL Require Import NativeKernelCloneSchedule NativeKernelRefreshClock.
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

#[local] Arguments cloned : simpl never.
#[local] Arguments copy_denied : simpl never.
#[local] Arguments completed_clone : simpl never.
#[local] Arguments stopped_clone : simpl never.

(* Specialize the source clone proof to shallow fields and keep the
   service decision at acquire. Count the left subtree before the right. *)
Ltac measured_step :=
  repeat (first [lazymatch goal with
    | |- wp (acquire _ _) _ _ _ =>
      apply acquire_node_at; [intro Granted | intros denied Refused Kind] end
    | cstep1 | progress rewrite ?Nat.eqb_refl | settle_forwarding]; cbn).

Definition node_count t := length (cells t).
#[local] Arguments node_count : simpl never.
Lemma branch_count : forall l a k v h r,
  node_count (Branch l a k v h r) = S (length (cells l) + length (cells r)).
Proof. intros. unfold node_count. cbn [cells]. rewrite length_app. cbn [length]. lia. Qed.

Definition measured_clone (refuse : NativeCxxPlatform.platform) (tk tv : rty) (less : precedes) (t : tree) : Prop :=
  forall M n q sp p,
  fetch M q = Some (owner_of t) -> nodes_in M sp t -> below n M -> heights_ok t ->
  (depth t < 2 ^ 31)%Z -> copyable tk tv t -> shallow_tree t ->
  wp (table_run refuse tk tv less tb_clone [RLoc q; RVal (VPtr (option_map at_cell p))])
     (fun s r => clone_calls refuse n (next s) (node_count t) /\
       completed_clone refuse t n (next s) /\ cloned M p t n s r)
     (fun s e => memory s = M /\ n <= next s /\ copy_denied refuse n (next s) (node_count t) e /\
       stopped_clone refuse t n (next s) e)
     (State M n).

Lemma measured_leaf : forall refuse tk tv less, steady less -> measured_clone refuse tk tv less Leaf.
Proof.
  intros refuse tk tv less St M n q sp p F Nt B0 Hs Dt Cp Small.
  pose proof (fetch_below _ _ _ _ B0 F) as Qn. change (owner_of Leaf) with (VUniq None) in F.
  table_enter_as tb_clone clone_fn. cbn. cstep.
  split;[apply NoCalls;cbn [next];lia|].
  split;[split;[reflexivity|constructor]|].
  unfold cloned. cbn [memory next]. split; [lia|]. split; [eapply below_le; [exact B0 | lia]|].
  exists Leaf, []. rewrite app_nil_r. repeat split; constructor.
Qed.

Lemma measured_branch : forall refuse tk tv less, steady less -> forall l a k v h r,
  measured_clone refuse tk tv less l -> measured_clone refuse tk tv less r -> measured_clone refuse tk tv less (Branch l a k v h r).
Proof.
  intros refuse tk tv less St l a k v h r IHl IHr M n q sp p F Nt B0 Hs Dt Cp Small.
  destruct (shallow_branch _ _ _ _ _ _ Small) as (ShL & ShK & ShV & ShR).
  pose proof (fetch_below _ _ _ _ B0 F) as Qn. change (owner_of (Branch l a k v h r)) with (owner a) in F.
  destruct Nt as [[ga La] [Nl Nr]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  table_enter_as tb_clone clone_fn. cbn. measured_step.
  destruct (copyable_branch _ _ _ _ _ _ _ _ Cp) as [Cpl [Cpr [Sk [Sv [Ck Cv]]]]].
  2: { cbn [popping memory next]. repeat (split;[reflexivity|]). split;[lia|].
       split;[rewrite branch_count;eapply denied_here;[| |exact Refused];lia|].
       unfold stopped_clone. cbn [clone_schedule]. apply reject_head;[exact Refused|lia]. }
  assert (Fk : fetch ((n, Cell 0 (VPtr (option_map at_cell p))) :: M) (member (member (at_cell a) s_row) s_first) = Some k)
    by (rewrite fetch_cons_other by (cbn; lia); eapply fetch_member; [rewrite (fetch_field _ _ _ _ _ _ La); reflexivity | reflexivity]).
  assert (Fv : fetch ((n, Cell 0 (VPtr (option_map at_cell p))) :: M) (member (member (at_cell a) s_row) s_second) = Some v)
    by (rewrite fetch_cons_other by (cbn; lia); eapply fetch_member; [rewrite (fetch_field _ _ _ _ _ _ La); reflexivity | reflexivity]).
  eapply (shallow_node _ _ _ _ St _ _ (at_cell n) p _ k _ v); [ifetch | apply below_cons; [eapply below_le; [exact B0 | lia] | lia]
    | split; [exact Fk | split; [exact Ck | reflexivity]] | exact (copyable_key_ready _ _ Ck Sk) | split; [split; [exact Fv | split; [exact Cv | reflexivity]] | exact Sv]
    | exact ShK | exact ShV | intros m Hm].
  assert (NodeTime : 6+n = S (S m)) by lia.
  cstep.
  pose proof (fun c (I : In c (cells l)) => nodes_cells_below _ _ _ _ _ Nl B0 I) as Cl.
  pose proof (fun c (I : In c (cells r)) => nodes_cells_below _ _ _ _ _ Nr B0 I) as Cr.
  assert (Ln : lookup m M = None) by (eapply lookup_none_below; [exact B0 | lia]).
  assert (Bm : below (S m) (M ++ [(m, Cell 0 (node k v Leaf Leaf p 1))])) by (apply below_app; [eapply below_le; [exact B0 | lia] | lia]).
  assert (Fq1 : fetch (M ++ [(m, Cell 0 (node k v Leaf Leaf p 1))]) q = Some (owner a)) by exact (fetch_app_old _ _ _ _ F).
  destruct Hs as [HSl [HSr HSh]]. pose proof (heights_children l a k v h r (conj HSl (conj HSr HSh))) as [Dl Dr].
  rewrite depth_branch in Dt.
  cstep.
  eapply wp_mono; [eapply (IHl _ (S (S m)) (member (at_cell a) s_left) (Some a) (Some m));
    [ ofetch | apply nodes_in_cons_out; [apply nodes_in_cons_out; [apply nodes_in_app; exact Nl | intro I; specialize (Cl _ I); lia] | intro I; specialize (Cl _ I); lia]
    | apply below_cons; [apply below_cons; [eapply below_le; [exact Bm | lia] | lia] | lia] | exact HSl | lia | exact Cpl | exact ShL ]
    | intros [M3 n3] r3 Post | intros [M3 n3] e3 Exc ].
  2: { destruct Exc as [EM3 [Hn3 [Fl StopL]]]. cbn [memory next] in EM3, Hn3. subst M3.
       apply wp_chain. eapply wp_peek; [ifetch|]. cbn.
       eapply (delete_tree_spec (Branch Leaf m k v 1 Leaf) _ n3 p).
       - split; [exists 0; look; reflexivity | split; exact I].
       - constructor; [intros [] | constructor].
       - rewrite (dropped_locals _ _ _ _ _ M [(m, Cell 0 (node k v Leaf Leaf p 1))] n); [| reflexivity | constructor; [intros [] | constructor] | exact B0 | ].
         2: { intros c [<-|[]]. lia. }
         cbn [popping memory next]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
         split;[rewrite branch_count;exact (denial_left refuse n (S n) (S (S m)) _ l r _
           ltac:(lia) ltac:(lia) Granted Fl)|].
         unfold stopped_clone in *. cbn [clone_schedule]. rewrite NodeTime.
         apply (reject_suffix refuse [S n]);[constructor;[exact Granted|constructor]|].
         apply reject_prefix. cbn [next] in StopL. eapply reject_later;[exact StopL|lia]. }
  destruct Post as [PaidL [[EndL AllL] Post]]. cbn [next] in PaidL,EndL.
  destruct Post as [Hn3 [Bs3 [l' [Ll [-> [Cl' [EM3 [SpL [NDl' [Fl' Nl']]]]]]]]]]. cbn [memory next] in *. subst M3.
  cbn [app] in Bs3, Nl' |- *. rewrite <- app_assoc in Bs3, Nl' |- *. cbn [app] in Bs3, Nl' |- *.
  assert (Il' : forall c, In c (cells l') -> S (S m) <= c).
  { intros c I. apply (Permutation_in _ (Permutation_sym (preorder_cells l'))) in I. rewrite Forall_forall in Fl'. exact (Fl' c I). }
  apply nodes_in_uncons in Nl'; [| intro I; specialize (Il' _ I); lia]. apply nodes_in_uncons in Nl'; [| intro I; specialize (Il' _ I); lia].
  assert (Fq2 : fetch (M ++ (m, Cell 0 (node k v Leaf Leaf p 1)) :: Ll) q = Some (owner a)) by exact (fetch_app_old _ _ _ _ F).
  rewrite owner_owned. cstep.
  apply below_put with (a := m) (v := VObj s_node [(s_row, VPair k v); (s_left, VUniq (owned l')); (s_right, owner_of Leaf);
    (s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) 1)]) in Bs3.
  rewrite node_owned_left in Bs3 |- *. rewrite !put_cons_ne, put_mid in Bs3 |- * by (first [exact Ln | lia]).
  assert (Fq3 : fetch (M ++ (m, Cell 0 (node k v l' Leaf p 1)) :: Ll) q = Some (owner a)) by exact (fetch_app_old _ _ _ _ F).
  pose proof (nodes_in_put _ _ _ m (node k v l' Leaf p 1) Nl' ltac:(intro I; specialize (Il' _ I); lia)) as Nl3.
  rewrite put_mid in Nl3 by exact Ln.
  cstep.
  eapply wp_mono; [eapply (IHr _ n3 (member (at_cell a) s_right) (Some a) (Some m));
    [ ofetch | apply nodes_in_cons_out; [apply nodes_in_cons_out; [apply nodes_in_app; exact Nr | intro I; specialize (Cr _ I); lia] | intro I; specialize (Cr _ I); lia]
    | exact Bs3 | exact HSr | lia | exact Cpr | exact ShR ]
    | intros [M5 n5] r5 Post | intros [M5 n5] e5 Exc ].
  2: { destruct Exc as [EM5 [Hn5 [Fr StopR]]]. cbn [memory next] in EM5, Hn5. subst M5.
       apply wp_chain. eapply wp_peek; [ifetch|]. cbn.
       eapply (delete_tree_spec (Branch l' m k v 1 Leaf) _ n5 p).
       - split; [exists 0; look; reflexivity | split; [apply nodes_in_cons_out; [apply nodes_in_cons_out; [exact Nl3 | intro I; specialize (Il' _ I); lia] | intro I; specialize (Il' _ I); lia] | exact I]].
       - cbn [cells]. apply (Permutation_NoDup (Permutation_cons_append (cells l') m)). constructor; [intro I; specialize (Il' _ I); lia|].
         apply (Permutation_NoDup (preorder_cells l')). exact NDl'.
       - rewrite (dropped_locals _ _ _ _ _ M ((m, Cell 0 (node k v l' Leaf p 1)) :: Ll) n).
         + cbn [popping memory next]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
           split;[rewrite branch_count;exact (denial_right refuse n (S n) (S (S m)) n3 _ l r _
             ltac:(lia) ltac:(lia) Granted PaidL Fr)|].
           unfold stopped_clone in *. cbn [clone_schedule]. rewrite NodeTime,<- EndL.
           apply (reject_suffix refuse [S n]);[constructor;[exact Granted|constructor]|].
           apply reject_suffix;[exact AllL|]. cbn [next] in StopR. eapply reject_later;[exact StopR|lia].
         + cbn [preorder map fst]. rewrite app_nil_r, SpL. reflexivity.
         + cbn [preorder]. rewrite app_nil_r. constructor; [| exact NDl'].
           intro I. rewrite Forall_forall in Fl'. specialize (Fl' _ I). lia.
         + exact B0.
         + cbn [preorder]. rewrite app_nil_r. intros c [<-|I]; [lia|]. rewrite Forall_forall in Fl'. specialize (Fl' _ I). lia. }
  destruct Post as [PaidR [[EndR AllR] Post]]. cbn [next] in PaidR,EndR.
  destruct Post as [Hn5 [Bs5 [r' [Lr [-> [Cr' [EM5 [SpR [NDr' [Fr' Nr']]]]]]]]]]. cbn [memory next] in *. subst M5.
  cbn [app] in Bs5, Nr' |- *. rewrite <- app_assoc in Bs5, Nr' |- *. cbn [app] in Bs5, Nr' |- *.
  assert (Ir' : forall c, In c (cells r') -> n3 <= c).
  { intros c I. apply (Permutation_in _ (Permutation_sym (preorder_cells r'))) in I. rewrite Forall_forall in Fr'. exact (Fr' c I). }
  apply nodes_in_uncons in Nr'; [| intro I; specialize (Ir' _ I); lia]. apply nodes_in_uncons in Nr'; [| intro I; specialize (Ir' _ I); lia].
  rewrite owner_owned. cstep.
  apply below_put with (a := m) (v := VObj s_node [(s_row, VPair k v); (s_left, owner_of l'); (s_right, VUniq (owned r'));
    (s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) 1)]) in Bs5.
  rewrite node_owned_right in Bs5 |- *. rewrite !put_cons_ne, put_mid in Bs5 |- * by (first [exact Ln | lia]).
  pose proof (nodes_in_put _ _ _ m (node k v l' r' p 1) Nr' ltac:(intro I; specialize (Ir' _ I); lia)) as Nr5.
  rewrite put_mid in Nr5 by exact Ln.
  pose proof (nodes_in_put _ _ _ m (node k v l' r' p 1) (nodes_in_app _ Lr _ _ Nl3) ltac:(intro I; specialize (Il' _ I); lia)) as Nl5.
  rewrite <- app_assoc in Nl5. cbn [app] in Nl5. rewrite put_mid in Nl5 by exact Ln.
  cstep.
  destruct (copy_depth l l' Cl' HSl) as [HSl' Dl']. destruct (copy_depth r r' Cr' HSr) as [HSr' Dr'].
  assert (Hm5 : S (S n) <= m /\ S m < n3 /\ n3 <= n5) by lia.
  eapply wp_mono; [eapply (refresh_clock _ _ _ _ St _ n5 m 0 k v l' r' p 1);
    [ look; reflexivity
    | apply (nodes_heighted _ (Some m)); apply nodes_in_cons_out; [apply nodes_in_cons_out; [exact Nl5 | intro I; specialize (Il' _ I); lia] | intro I; specialize (Il' _ I); lia]
    | apply (nodes_heighted _ (Some m)); apply nodes_in_cons_out; [apply nodes_in_cons_out; [exact Nr5 | intro I; specialize (Ir' _ I); lia] | intro I; specialize (Ir' _ I); lia]
    | rewrite Dl'; lia | rewrite Dr'; lia | exact Bs5 ]
    | intros [M6 n6] r6 [EM6 Hn6] | intros ? ? [] ].
  cbn [memory next] in EM6, Hn6. subst M6. rewrite !put_cons_ne, put_mid by (first [exact Ln | lia]).
  cstep.
  assert (Cl3 : forall c, In c (cells l') -> c < n3).
  { intros c I. eapply (nodes_cells_below _ _ _ _ _ Nl3); [exact (below_tail _ _ _ _ (below_tail _ _ _ _ Bs3)) | exact I]. }
  pose proof (below_put _ m (node k v l' r' p (refreshed l' r')) _ (below_tail _ _ _ _ (below_tail _ _ _ _ Bs5))) as B6.
  rewrite put_mid in B6 by exact Ln.
  pose proof (nodes_in_put _ _ _ m (node k v l' r' p (refreshed l' r')) Nl5 ltac:(intro I; specialize (Il' _ I); lia)) as Nl6.
  pose proof (nodes_in_put _ _ _ m (node k v l' r' p (refreshed l' r')) Nr5 ltac:(intro I; specialize (Ir' _ I); lia)) as Nr6.
  rewrite put_mid in Nl6, Nr6 by exact Ln.
  split.
  { rewrite branch_count. cbn [next].
    pose proof (join_calls _ _ _ _ PaidL _ _ PaidR) as Children.
    eapply (AddCall _ _ (S n));[lia|exact Granted|].
    eapply extend_calls;[exact Children|lia|lia]. }
  split.
  { unfold completed_clone. cbn [finish_clone clone_schedule next]. rewrite NodeTime,<- EndL.
    split;[now rewrite Hn6,EndR|]. constructor;[exact Granted|]. now apply Forall_app. }
  unfold cloned. cbn [memory next]. split; [lia|]. split; [eapply below_le; [exact B6 | lia]|].
  exists (Branch l' m k v (refreshed l' r') r'), ((m, Cell 0 (node k v l' r' p (refreshed l' r'))) :: Ll ++ Lr).
  split; [reflexivity|]. split; [split; [reflexivity | split; [reflexivity | split; [reflexivity | split; assumption]]]|].
  split; [reflexivity|]. split; [cbn [map fst preorder]; rewrite map_app, SpL, SpR; reflexivity|].
  rewrite Forall_forall in Fl', Fr'.
  split; [|split].
  - cbn [preorder]. constructor.
    + intro I. apply in_app_or in I. destruct I as [I|I]; [specialize (Fl' _ I) | specialize (Fr' _ I)]; lia.
    + apply nodup_app_iff. split; [exact NDl'|]. split; [exact NDr'|]. intros c I J.
      apply (Permutation_in _ (preorder_cells l')) in I. specialize (Cl3 _ I). specialize (Fr' _ J). lia.
  - cbn [preorder]. constructor; [lia|]. apply Forall_app. split; rewrite Forall_forall; intros c I; [specialize (Fl' _ I) | specialize (Fr' _ I)]; lia.
  - split; [exists 0; look; reflexivity | split; assumption].
Qed.


Theorem measured_clone_spec : forall refuse tk tv less, steady less -> forall t, measured_clone refuse tk tv less t.
Proof.
  intros refuse tk tv less St t. induction t as [|l IHl a k v h r IHr].
  - exact (measured_leaf refuse tk tv less St).
  - exact (measured_branch refuse tk tv less St l a k v h r IHl IHr).
Qed.
