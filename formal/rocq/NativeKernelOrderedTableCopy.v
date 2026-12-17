(* detail::OrderedTable copying from its source: clone, the copy constructor and the copy assignment, against a
   fresh copy of the node tree with every height refreshed, no leak on failure and nothing freed twice. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxDepth NativeCxxHeap NativeCxxHeapLogic NativeCxxHeapDepth
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance NativeKernelOrderedTableRebalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableInsert.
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
#[local] Arguments call_member : simpl never.
#[local] Arguments hmethod : simpl never.
#[local] Arguments dereference_heap : simpl never.

#[local] Arguments depth : simpl never.
#[local] Arguments owner_of : simpl never.
#[local] Arguments refreshed : simpl never.
#[local] Arguments forwarding : simpl never.
#[local] Arguments class_templates : simpl never.
#[local] Arguments blank : simpl never.

Definition tb_clone := Eval vm_compute in table_function "detail::OrderedTable::clone".
Definition clone_fn := Eval vm_compute in function_of tb_clone.


(* The copy t' of the tree t: the same rows in the same shape, in fresh cells, each height refreshed from its children. *)
Fixpoint copy_of (t t' : tree) : Prop :=
  match t, t' with
  | Leaf, Leaf => True
  | Branch l _ k v _ r, Branch l' _ k' v' h' r' => k' = k /\ v' = v /\ h' = refreshed l' r' /\ copy_of l l' /\ copy_of r r'
  | _, _ => False
  end.
(* The cells of a tree in the order clone allocates them: the node, then its left subtree, then its right. *)
Fixpoint preorder (t : tree) : list nat :=
  match t with Leaf => [] | Branch l a _ _ _ r => a :: preorder l ++ preorder r end.
(* Every key and value is a live element of its type, which can be copied. *)
Definition copyable (tk tv : rty) (t : tree) : Prop :=
  Forall (fun row => settled kernel_layout tk (fst row) /\ settled kernel_layout tv (snd row) /\
                     copying (fst row) <> CopyMoved /\ copying (snd row) <> CopyMoved) (rows t).
(* Why copying the rows of t can fail: an allocation refused, or a row holding an empty box. *)
Definition copy_fails (t : tree) (e : exception_kind) : Prop :=
  e = AllocationFailure \/
  e = InvalidBoxFailure /\ Exists (fun row => copying (fst row) = CopyEmptyBox \/ copying (snd row) = CopyEmptyBox) (rows t).
(* What clone leaves: the copy t' in new cells appended to the heap in preorder, nothing else changed. *)
Definition cloned (M : heap) (p : option nat) (t : tree) (n : nat) (s : state) (r : rv) : Prop :=
  n <= next s /\ below (next s) (memory s) /\ exists t' L,
  r = RVal (owner_of t') /\ copy_of t t' /\ memory s = M ++ L /\ map fst L = preorder t' /\
  NoDup (preorder t') /\ Forall (fun c => n <= c) (preorder t') /\ nodes_in (memory s) p t'.
#[local] Arguments cloned : simpl never.
#[local] Arguments copy_fails : simpl never.

Lemma fetch_app_old : forall M L q x, fetch M q = Some x -> fetch (M ++ L) q = Some x.
Proof.
  intros M L q x F. unfold fetch in *. destruct (lookup (root q) M) as [c|] eqn:E; [|discriminate].
  rewrite (lookup_app_old _ _ _ _ E). exact F.
Qed.
Lemma nodes_in_app : forall M L p t, nodes_in M p t -> nodes_in (M ++ L) p t.
Proof.
  intros M L p t N. eapply nodes_in_frame; [| exact N]. intros c I.
  destruct (nodes_in_cells _ _ _ _ N I) as [y Ly]. rewrite (lookup_app_old _ _ _ _ Ly). exact (eq_sym Ly).
Qed.
Lemma copy_depth : forall t t', copy_of t t' -> heights_ok t -> heights_ok t' /\ depth t' = depth t.
Proof.
  induction t as [|l IHl a k v h r IHr]; intros [|l' a' k' v' h' r'] C H; try contradiction; [split; reflexivity|].
  destruct C as [-> [-> [-> [Cl Cr]]]]. destruct H as [Hl [Hr ->]].
  destruct (IHl l' Cl Hl) as [Hl' Dl]. destruct (IHr r' Cr Hr) as [Hr' Dr].
  split; [split; [exact Hl' | split; [exact Hr' | reflexivity]]|]. rewrite !depth_branch. unfold refreshed. rewrite Dl, Dr. reflexivity.
Qed.
Lemma copy_rows : forall t t', copy_of t t' -> rows t' = rows t /\ shape t' = shape t.
Proof.
  induction t as [|l IHl a k v h r IHr]; intros [|l' a' k' v' h' r'] C; try contradiction; [split; reflexivity|].
  destruct C as [-> [-> [_ [Cl Cr]]]]. destruct (IHl l' Cl) as [Rl Sl]. destruct (IHr r' Cr) as [Rr Sr].
  cbn [rows shape]. rewrite Rl, Rr, Sl, Sr. split; reflexivity.
Qed.
Lemma preorder_cells : forall t, Permutation (preorder t) (cells t).
Proof.
  induction t as [|l IHl a k v h r IHr]; [constructor|]. cbn [preorder cells].
  apply Permutation_cons_app. apply Permutation_app; assumption.
Qed.
Lemma fetch_put_other : forall a v M q, root q <> a -> fetch (put a v M) q = fetch M q.
Proof. intros a v M q N. unfold fetch. rewrite lookup_put_other by exact N. reflexivity. Qed.
Lemma nodes_in_cons_out : forall c x M p t, nodes_in M p t -> ~ In c (cells t) -> nodes_in ((c, x) :: M) p t.
Proof.
  intros c x M p t N O. eapply nodes_in_frame; [| exact N]. intros d I. apply lookup_cons_ne. intros ->. exact (O I).
Qed.
Lemma nodes_in_uncons : forall c x M p t, nodes_in ((c, x) :: M) p t -> ~ In c (cells t) -> nodes_in M p t.
Proof.
  intros c x M p t N O. eapply nodes_in_frame; [| exact N]. intros d I. symmetry. apply lookup_cons_ne. intros ->. exact (O I).
Qed.
Lemma put_mid : forall m w g x M L, lookup m M = None -> put m w (M ++ (m, Cell g x) :: L) = M ++ (m, Cell g w) :: L.
Proof.
  intros m w g x M L. induction M as [|[b c] M IH]; intros H; cbn [app] in *; [rewrite put_cons_eq; reflexivity|].
  destruct (Nat.eq_dec m b) as [->|D]; [rewrite lookup_cons_eq in H; discriminate|]. rewrite lookup_cons_ne in H by exact D. rewrite put_cons_ne by exact D. f_equal. exact (IH H).
Qed.
Lemma lookup_mid : forall m c M L, lookup m M = None -> lookup m (M ++ (m, c) :: L) = Some c.
Proof. intros. rewrite lookup_app_new by exact H. apply lookup_cons_eq. Qed.
(* Freeing the nodes of t from a heap that ends with exactly the cells of t, in preorder, leaves the rest. *)
Lemma dropped_preorder : forall t X Y, map fst Y = preorder t -> NoDup (preorder t) ->
  (forall c, In c (preorder t) -> ~ In c (map fst X)) -> dropped t (X ++ Y) = X.
Proof.
  induction t as [|l IHl a k v h r IHr]; intros X Y S U O.
  - destruct Y; [rewrite app_nil_r; reflexivity | discriminate].
  - destruct Y as [|[b c] Y]; [discriminate|]. cbn in S. injection S as -> S.
    apply map_eq_app in S. destruct S as [Yl [Yr [-> [Sl Sr]]]].
    cbn [preorder] in U, O. apply NoDup_cons_iff in U. destruct U as [Na U].
    apply nodup_app_iff in U. destruct U as [Ul [Ur Dlr]].
    cbn [dropped]. replace (X ++ (a, c) :: Yl ++ Yr) with ((X ++ (a, c) :: Yl) ++ Yr) by (rewrite <- app_assoc; reflexivity).
    rewrite IHr; [| exact Sr | exact Ur |].
    2: { intros d I J. rewrite map_app in J. cbn in J. apply in_app_or in J. destruct J as [J|[J|J]].
         - exact (O d (or_intror (in_or_app _ _ _ (or_intror I))) J).
         - subst. apply Na. apply in_or_app. right. exact I.
         - rewrite Sl in J. exact (Dlr d J I). }
    replace (X ++ (a, c) :: Yl) with ((X ++ [(a, c)]) ++ Yl) by (rewrite <- app_assoc; reflexivity).
    rewrite IHl; [| exact Sl | exact Ul |].
    2: { intros d I J. rewrite map_app in J. cbn in J. apply in_app_or in J. destruct J as [J|[J|[]]].
         - exact (O d (or_intror (in_or_app _ _ _ (or_introl I))) J).
         - subst. apply Na. apply in_or_app. left. exact I. }
    apply drop_app_new. apply lookup_absent. intro J. exact (O a (or_introl eq_refl) J).
Qed.
Lemma dropped_locals : forall t c1 x1 c2 x2 X Y n, map fst Y = preorder t -> NoDup (preorder t) -> below n X ->
  (forall c, In c (preorder t) -> n <= c /\ c <> c1 /\ c <> c2) ->
  dropped t ((c1, x1) :: (c2, x2) :: X ++ Y) = (c1, x1) :: (c2, x2) :: X.
Proof.
  intros t c1 x1 c2 x2 X Y n S U B O. apply (dropped_preorder t ((c1, x1) :: (c2, x2) :: X) Y S U).
  intros c I J. destruct (O c I) as [L [N1 N2]]. destruct J as [J|[J|J]]; [exact (N1 (eq_sym J)) | exact (N2 (eq_sym J)) |].
  pose proof (spine_below _ _ _ B J). lia.
Qed.
Lemma node_owned_left : forall k v l r p h, VObj s_node [(s_row, VPair k v); (s_left, VUniq (owned l)); (s_right, owner_of r);
  (s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h)] = node k v l r p h.
Proof. intros. destruct l, r; reflexivity. Qed.
Lemma node_owned_right : forall k v l r p h, VObj s_node [(s_row, VPair k v); (s_left, owner_of l); (s_right, VUniq (owned r));
  (s_parent, VPtr (option_map at_cell p)); (s_height, VInt (KI 32) h)] = node k v l r p h.
Proof. intros. destruct l, r; reflexivity. Qed.
Lemma wp_hinto_uniq_move : forall layout refuse M q c a M1 (Q : state -> value -> Prop) E n,
  fetch M q = Some (owner a) -> assign false M q (VUniq None) = Some M1 -> Q (State M1 n) (owner a) ->
  wp (hinto layout refuse (RUniq c) (RMove q)) Q E (State M n).
Proof.
  intros. unfold hinto, hobtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | reflexivity |]. cbn.
  apply wp_chain. eapply wp_store; [exact H0 |]. apply wp_ret. apply wp_ret. unfold initialize. cbn.
  first [exact H1 | apply wp_ret; exact H1 | eapply wp_of_option; [reflexivity | exact H1]].
Qed.
Lemma dropped_cons : forall t c x Y, ~ In c (cells t) -> dropped t ((c, x) :: Y) = (c, x) :: dropped t Y.
Proof.
  induction t as [|l IHl a k v h r IHr]; intros c x Y N; [reflexivity|]. cbn [cells] in N. cbn [dropped].
  rewrite IHr by (intro I; apply N; apply in_or_app; right; right; exact I).
  rewrite IHl by (intro I; apply N; apply in_or_app; left; exact I).
  apply drop_cons_ne. intros ->. apply N. apply in_or_app. right. left. reflexivity.
Qed.
Lemma lookup_drop_some : forall a c M x, lookup c (drop a M) = Some x -> exists y, lookup c M = Some y.
Proof.
  intros a c M. induction M as [|[b d] M IH]; intros x H; [discriminate|].
  change (drop a ((b, d) :: M)) with (if Nat.eqb a b then M else (b, d) :: drop a M) in H.
  destruct (Nat.eq_dec c b) as [->|N]; [exists d; apply lookup_cons_eq|]. rewrite lookup_cons_ne by exact N.
  destruct (Nat.eqb a b); [exists x; exact H|]. rewrite lookup_cons_ne in H by exact N. exact (IH x H).
Qed.
Lemma below_dropped : forall t n M, below n M -> below n (dropped t M).
Proof.
  induction t as [|l IHl a k v h r IHr]; intros n M B; [exact B|]. cbn [dropped].
  intros c x L. destruct (lookup_drop_some _ _ _ _ L) as [y Ly]. exact (IHl n _ (IHr n M B) c y Ly).
Qed.
Lemma copyable_branch : forall tk tv l a k v h r, copyable tk tv (Branch l a k v h r) ->
  copyable tk tv l /\ copyable tk tv r /\ settled kernel_layout tk k /\ settled kernel_layout tv v /\
  copying k <> CopyMoved /\ copying v <> CopyMoved.
Proof.
  unfold copyable. intros tk tv l a k v h r C. cbn [rows] in C. apply Forall_app in C. destruct C as [Cl Ckr].
  apply Forall_cons_iff in Ckr. destruct Ckr as [[Sk [Sv [Ck Cv]]] Cr]. cbn [fst snd] in *. tauto.
Qed.
Lemma copy_fails_alloc : forall t, copy_fails t AllocationFailure.
Proof. intros t. left. reflexivity. Qed.
Lemma copy_fails_key : forall l a k v h r kq e, throws (RLoc kq) k e -> copy_fails (Branch l a k v h r) e.
Proof.
  intros l a k v h r kq e [E | [C E]]; [left; exact E | right; split; [exact E|]].
  cbn [rows]. apply Exists_app. right. apply Exists_cons_hd. left. exact C.
Qed.
Lemma copy_fails_value : forall l a k v h r vq e, fails [RLoc vq] v e -> copy_fails (Branch l a k v h r) e.
Proof.
  intros l a k v h r vq e [E | [C E]]; [left; exact E | right; split; [exact E|]].
  cbn [rows]. apply Exists_app. right. apply Exists_cons_hd. right. exact C.
Qed.
Lemma copy_fails_left : forall l a k v h r e, copy_fails l e -> copy_fails (Branch l a k v h r) e.
Proof.
  intros l a k v h r e [E | [E X]]; [left; exact E | right; split; [exact E|]].
  cbn [rows]. apply Exists_app. left. exact X.
Qed.
Lemma copy_fails_right : forall l a k v h r e, copy_fails r e -> copy_fails (Branch l a k v h r) e.
Proof.
  intros l a k v h r e [E | [E X]]; [left; exact E | right; split; [exact E|]].
  cbn [rows]. apply Exists_app. right. apply Exists_cons_tl. exact X.
Qed.

Ltac cstep1 :=
  lazymatch goal with
  | |- wp (htruth (RLoc _)) _ _ _ => first [eapply wp_htruth_owner; [ifetch |] | eapply wp_htruth_pointer; [ifetch |] | istep1]
  | |- wp (local (owner _) _) _ _ _ => apply wp_local_owner
  | |- wp (hassign _ _ _ (RVal (VUniq _))) _ _ _ => eapply wp_hassign_owner_value; [ifetch | oassign |]
  | |- wp (hinto _ _ (RUniq _) (RMove _)) _ _ _ => eapply wp_hinto_uniq_move; [ifetch | oassign |]
  | _ => istep1
  end.
Ltac cstep := repeat (first [cstep1 | progress rewrite ?Nat.eqb_refl | settle_forwarding]; cbn).
Definition clone_ok (refuse : nat -> nat -> bool) (tk tv : rty) (less : precedes) (t : tree) : Prop :=
  forall M n q sp p,
  fetch M q = Some (owner_of t) -> nodes_in M sp t -> below n M -> heights_ok t -> (depth t < 2 ^ 31)%Z -> copyable tk tv t ->
  wp (table_run refuse tk tv less tb_clone [RLoc q; RVal (VPtr (option_map at_cell p))])
     (cloned M p t n) (fun s e => memory s = M /\ n <= next s /\ copy_fails t e) (State M n).

Lemma clone_leaf : forall refuse tk tv less, steady less -> clone_ok refuse tk tv less Leaf.
Proof.
  intros refuse tk tv less St M n q sp p F Nt B0 Hs Dt Cp.
  pose proof (fetch_below _ _ _ _ B0 F) as Qn. change (owner_of Leaf) with (VUniq None) in F.
  table_enter_as tb_clone clone_fn. cbn. cstep.
  unfold cloned. cbn [memory next]. split; [lia|]. split; [eapply below_le; [exact B0 | lia]|].
  exists Leaf, []. rewrite app_nil_r. repeat split; constructor.
Qed.

Lemma clone_branch : forall refuse tk tv less, steady less -> forall l a k v h r,
  clone_ok refuse tk tv less l -> clone_ok refuse tk tv less r -> clone_ok refuse tk tv less (Branch l a k v h r).
Proof.
  intros refuse tk tv less St l a k v h r IHl IHr M n q sp p F Nt B0 Hs Dt Cp.
  pose proof (fetch_below _ _ _ _ B0 F) as Qn. change (owner_of (Branch l a k v h r)) with (owner a) in F.
  destruct Nt as [[ga La] [Nl Nr]]. assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  table_enter_as tb_clone clone_fn. cbn. cstep.
  destruct (copyable_branch _ _ _ _ _ _ _ _ Cp) as [Cpl [Cpr [Sk [Sv [Ck Cv]]]]].
  all: try (cbn [popping memory next]; split; [reflexivity|]; split; [reflexivity|]; split; [lia | apply copy_fails_alloc]).
  assert (Fk : fetch ((n, Cell 0 (VPtr (option_map at_cell p))) :: M) (member (member (at_cell a) s_row) s_first) = Some k)
    by (rewrite fetch_cons_other by (cbn; lia); eapply fetch_member; [rewrite (fetch_field _ _ _ _ _ _ La); reflexivity | reflexivity]).
  assert (Fv : fetch ((n, Cell 0 (VPtr (option_map at_cell p))) :: M) (member (member (at_cell a) s_row) s_second) = Some v)
    by (rewrite fetch_cons_other by (cbn; lia); eapply fetch_member; [rewrite (fetch_field _ _ _ _ _ _ La); reflexivity | reflexivity]).
  eapply (wp_node _ _ _ _ St _ _ (at_cell n) p _ k [_] v _ _); [ifetch | apply below_cons; [eapply below_le; [exact B0 | lia] | lia]
    | split; [exact Fk | split; [exact Ck | reflexivity]] | exact (copyable_key_ready _ _ Ck Sk) | split; [split; [exact Fv | split; [exact Cv | reflexivity]] | exact Sv]
    | intros m Hm | intros m e Hm He | intros m e Hm He].
  2,3: cbn [popping memory next]; split; [reflexivity|]; split; [reflexivity|]; split; [lia|]; first [eapply copy_fails_key; exact He | eapply copy_fails_value; exact He].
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
    | apply below_cons; [apply below_cons; [eapply below_le; [exact Bm | lia] | lia] | lia] | exact HSl | lia | exact Cpl ]
    | intros [M3 n3] r3 Post | intros [M3 n3] e3 Exc ].
  2: { destruct Exc as [EM3 [Hn3 Fl]]. cbn [memory next] in EM3, Hn3. subst M3.
       apply wp_chain. eapply wp_peek; [ifetch|]. cbn.
       eapply (delete_tree_spec (Branch Leaf m k v 1 Leaf) _ n3 p).
       - split; [exists 0; look; reflexivity | split; exact I].
       - constructor; [intros [] | constructor].
       - rewrite (dropped_locals _ _ _ _ _ M [(m, Cell 0 (node k v Leaf Leaf p 1))] n); [| reflexivity | constructor; [intros [] | constructor] | exact B0 | ].
         2: { intros c [<-|[]]. lia. }
         cbn [popping memory next]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
         apply copy_fails_left. exact Fl. }
  2: { split; [lia|]. apply copy_fails_alloc. }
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
    | exact Bs3 | exact HSr | lia | exact Cpr ]
    | intros [M5 n5] r5 Post | intros [M5 n5] e5 Exc ].
  2: { destruct Exc as [EM5 [Hn5 Fr]]. cbn [memory next] in EM5, Hn5. subst M5.
       apply wp_chain. eapply wp_peek; [ifetch|]. cbn.
       eapply (delete_tree_spec (Branch l' m k v 1 Leaf) _ n5 p).
       - split; [exists 0; look; reflexivity | split; [apply nodes_in_cons_out; [apply nodes_in_cons_out; [exact Nl3 | intro I; specialize (Il' _ I); lia] | intro I; specialize (Il' _ I); lia] | exact I]].
       - cbn [cells]. apply (Permutation_NoDup (Permutation_cons_append (cells l') m)). constructor; [intro I; specialize (Il' _ I); lia|].
         apply (Permutation_NoDup (preorder_cells l')). exact NDl'.
       - rewrite (dropped_locals _ _ _ _ _ M ((m, Cell 0 (node k v l' Leaf p 1)) :: Ll) n).
         + cbn [popping memory next]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [lia|].
           apply copy_fails_right. exact Fr.
         + cbn [preorder map fst]. rewrite app_nil_r, SpL. reflexivity.
         + cbn [preorder]. rewrite app_nil_r. constructor; [| exact NDl'].
           intro I. rewrite Forall_forall in Fl'. specialize (Fl' _ I). lia.
         + exact B0.
         + cbn [preorder]. rewrite app_nil_r. intros c [<-|I]; [lia|]. rewrite Forall_forall in Fl'. specialize (Fl' _ I). lia. }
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
  eapply wp_mono; [eapply (refresh_spec _ _ _ _ St _ n5 m 0 k v l' r' p 1);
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

Theorem clone_spec : forall refuse tk tv less, steady less -> forall t, clone_ok refuse tk tv less t.
Proof.
  intros refuse tk tv less St t. induction t as [|l IHl a k v h r IHr].
  - exact (clone_leaf refuse tk tv less St).
  - exact (clone_branch refuse tk tv less St l a k v h r IHl IHr).
Qed.

Definition tb_copy_construct := Eval vm_compute in table_function "detail::OrderedTable::constructor".
Definition tb_copy_assign := Eval vm_compute in kernel_named table_file "detail::OrderedTable::operator=" 0.
Definition copy_construct_fn := Eval vm_compute in function_of tb_copy_construct.
Definition copy_assign_fn := Eval vm_compute in function_of tb_copy_assign.

(* What the copy assignment leaves: the old nodes of this table freed, its root owning a copy u' of the other's tree
   in new cells appended to the heap. *)
Definition copy_assigned (M : heap) (a : nat) (t u : tree) (n : nat) (s : state) (r : rv) : Prop :=
  r = RLoc (at_cell a) /\ n <= next s /\ below (next s) (memory s) /\ exists u' L,
  copy_of u u' /\ map fst L = preorder u' /\ NoDup (preorder u') /\ Forall (fun c => n <= c) (preorder u') /\
  nodes_in (M ++ L) None u' /\ memory s = dropped t (put a (VObj s_table [(s_root, owner_of u')]) M ++ L).

(* operator=(const OrderedTable&) with another table. *)
Theorem table_copy_assign_spec : forall refuse tk tv less, steady less -> forall M n a b t u dom ltb,
  table_holds dom ltb M a t -> table_holds dom ltb M b u -> a <> b -> below n M -> copyable tk tv u ->
  wp (table_run refuse tk tv less tb_copy_assign [RLoc (at_cell a); RLoc (at_cell b)])
     (copy_assigned M a t u n) (fun s e => memory s = M /\ copy_fails u e) (State M n).
Proof.
  intros refuse tk tv less St M n a b t u dom ltb Ha Hb D B0 Cp.
  destruct Ha as [[ga La] Nt NDt _ _ Bt]. destruct Hb as [[gb Lb] Nu NDu _ _ Bu].
  destruct (balanced_parts _ Bu) as [HSu _].
  assert (Du : (depth u < 2 ^ 31)%Z) by (pose proof (depth_word _ Bu); lia).
  assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La). assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb).
  table_enter_as tb_copy_assign copy_assign_fn. cbn. cstep.
  apply wp_compare_cells; [eexists; exact La | eexists; exact Lb |]. rewrite (proj2 (Nat.eqb_neq a b) D). cbn. cstep.
  eapply wp_mono; [eapply (clone_spec _ _ _ _ St u M n (member (at_cell b) s_root) None None);
    [ rewrite (fetch_field _ _ _ _ _ _ Lb); reflexivity | exact Nu | exact B0 | exact HSu | exact Du | exact Cp ]
    | intros [M3 n3] r3 Post | intros [M3 n3] e3 Exc ].
  2: { destruct Exc as [EM3 [_ Fu]]. cbn [memory] in EM3 |- *. exact (conj EM3 Fu). }
  destruct Post as [Hn3 [Bs3 [u' [L [-> [Cu' [EM3 [SpL [NDu' [Fu' Nu']]]]]]]]]]. cbn [memory next] in *. subst M3.
  rewrite owner_owned. cstep.
  rewrite put_cons_eq, put_cons_ne, (put_app_old _ _ _ _ _ La) by lia. cbn [generation].
  rewrite <- (owner_owned u'), <- (owner_owned t).
  apply NoDup_cons_iff in NDt. destruct NDt as [Na NDt].
  pose proof (fun c (I : In c (cells t)) => nodes_cells_below _ _ _ _ _ Nt B0 I) as Ct.
  eapply (delete_tree_spec t _ _ None); [| exact NDt |].
  { apply nodes_in_cons_out; [| intro I; specialize (Ct _ I); lia]. apply nodes_in_app. apply nodes_in_put; [exact Nt | exact Na]. }
  rewrite dropped_cons by (intro I; specialize (Ct _ I); lia).
  cstep. apply wp_this. cstep.
  unfold copy_assigned. cbn [memory next]. split; [reflexivity|]. split; [lia|].
  split; [eapply below_le; [apply below_dropped; rewrite <- (put_app_old _ _ _ _ _ La); apply below_put; exact Bs3 | lia]|].
  exists u', L. repeat split; assumption.
Qed.

(* operator=(const OrderedTable&) with the table itself: nothing changes. *)
Theorem table_copy_assign_self : forall refuse tk tv less, steady less -> forall M n a t dom ltb,
  table_holds dom ltb M a t ->
  wp (table_run refuse tk tv less tb_copy_assign [RLoc (at_cell a); RLoc (at_cell a)])
     (fun s r => memory s = M /\ r = RLoc (at_cell a)) (fun _ _ => False) (State M n).
Proof.
  intros refuse tk tv less St M n a t dom ltb Ha.
  table_enter_as tb_copy_assign copy_assign_fn. cbn. cstep.
  destruct (table_object _ _ _ _ _ Ha) as [ga La].
  apply wp_compare_cells; [eexists; exact La | eexists; exact La |]. rewrite Nat.eqb_refl. cbn. cstep. apply wp_this. cstep.
  split; reflexivity.
Qed.

(* A table object is not a node. *)
Lemma nodes_in_node : forall M p t c, nodes_in M p t -> In c (cells t) ->
  exists g k v l r p' h, lookup c M = Some (Cell g (node k v l r p' h)).
Proof.
  intros M p t. revert p. induction t as [|l IHl a k v h r IHr]; intros p c N I; [destruct I|].
  destruct N as [[g L] [Nl Nr]]. cbn [cells] in I. apply in_app_or in I. destruct I as [I|[<-|I]].
  - exact (IHl _ _ Nl I).
  - exists g, k, v, l, r, p, h. exact L.
  - exact (IHr _ _ Nr I).
Qed.
Lemma table_not_node : forall dom ltb M a t p u, table_holds dom ltb M a t -> nodes_in M p u -> ~ In a (cells u).
Proof.
  intros dom ltb M a t p u [[g L] _ _ _ _ _] N I. destruct (nodes_in_node _ _ _ _ N I) as [g' [k [v [l [r [p' [h L']]]]]]].
  rewrite L in L'. unfold node in L'. injection L' as _ E _. vm_compute in E. discriminate.
Qed.

(* After the copy assignment this table holds a copy of the other's rows, balanced, in new nodes, and the other is
   unchanged. *)
Corollary table_copy_assign_keeps : forall refuse tk tv less, steady less -> forall M n a b t u dom ltb,
  table_holds dom ltb M a t -> table_holds dom ltb M b u -> a <> b -> below n M -> copyable tk tv u ->
  (forall c, In c (cells t) -> ~ In c (cells u)) ->
  wp (table_run refuse tk tv less tb_copy_assign [RLoc (at_cell a); RLoc (at_cell b)])
     (fun s r => r = RLoc (at_cell a) /\ exists u', copy_of u u' /\ rows u' = rows u /\
        table_holds dom ltb (memory s) a u' /\ table_holds dom ltb (memory s) b u)
     (fun s e => memory s = M /\ copy_fails u e) (State M n).
Proof.
  intros refuse tk tv less St M n a b t u dom ltb Ha Hb D B0 Cp Apart.
  eapply wp_mono; [exact (table_copy_assign_spec refuse tk tv less St M n a b t u dom ltb Ha Hb D B0 Cp) | | auto].
  intros s r [R [_ [_ [u' [L [Cu' [SpL [NDu' [Fu' [Nu' Ms]]]]]]]]]]. split; [exact R|]. exists u'.
  destruct (copy_rows _ _ Cu') as [Ru' Su']. split; [exact Cu'|]. split; [exact Ru'|].
  pose proof Ha as Ha'. pose proof Hb as Hb'.
  destruct Ha' as [[ga La] Nt NDt _ _ _]. destruct Hb' as [[gb Lb] Nu NDu Ku So Bu].
  assert (An : a < n) by exact (lookup_below _ _ _ _ B0 La).
  pose proof (fun c (I : In c (cells t)) => nodes_cells_below _ _ _ _ _ Nt B0 I) as Ct.
  assert (Iu' : forall c, In c (cells u') -> n <= c).
  { intros c I. apply (Permutation_in _ (Permutation_sym (preorder_cells u'))) in I. rewrite Forall_forall in Fu'. exact (Fu' c I). }
  assert (Bt : ~ In b (cells t)) by exact (table_not_node _ _ _ _ _ _ _ Hb Nt).
  assert (Au : ~ In a (cells u)) by exact (table_not_node _ _ _ _ _ _ _ Ha Nu).
  (* Every cell outside t and other than a reads as before the assignment, in M ++ L. *)
  assert (Fr : forall c, ~ In c (cells t) -> c <> a -> lookup c (memory s) = lookup c (M ++ L)).
  { intros c I N. rewrite Ms, lookup_dropped_other by exact I. rewrite <- (put_app_old _ _ _ _ _ La).
    apply lookup_put_other. exact N. }
  split.
  - constructor.
    + exists ga. rewrite Ms, lookup_dropped_other by (apply NoDup_cons_iff in NDt; exact (proj1 NDt)).
      apply lookup_app_old with (c := Cell ga (VObj s_table [(s_root, owner_of u')])). eapply lookup_put_same. exact La.
    + eapply nodes_in_frame; [| exact Nu']. intros c I. specialize (Iu' _ I).
      apply Fr; [intro J; specialize (Ct _ J); lia | lia].
    + constructor; [intro I; specialize (Iu' _ I); lia|]. exact (Permutation_NoDup (preorder_cells u') NDu').
    + rewrite Ru'. exact Ku.
    + rewrite Ru'. exact So.
    + destruct (balanced_parts _ Bu) as [HSu Avu]. destruct (copy_depth _ _ Cu' HSu) as [HSu' Du'].
      apply balanced_of_parts; [exact HSu' | rewrite Su'; exact Avu | rewrite Du'; pose proof (depth_word _ Bu); lia].
  - constructor.
    + exists gb. rewrite Fr by (first [exact Bt | intros ->; exact (D eq_refl)]). exact (lookup_app_old _ _ _ _ Lb).
    + eapply nodes_in_frame; [| exact Nu]. intros c I. rewrite Fr.
      * destruct (nodes_in_cells _ _ _ _ Nu I) as [y Ly]. rewrite (lookup_app_old _ _ _ _ Ly). exact (eq_sym Ly).
      * intro J. exact (Apart c J I).
      * intros ->. exact (Au I).
    + exact NDu.
    + exact Ku.
    + exact So.
    + exact Bu.
Qed.

(* OrderedTable(const OrderedTable&): a new table whose root owns a copy u' of the other's tree, in new cells. The
   other table, and everything else that was there, is as it was; a failure leaves no new cell. *)
Definition copy_constructed (M : heap) (u : tree) (n : nat) (s : state) (r : rv) : Prop :=
  n <= next s /\ below (next s) (memory s) /\ exists u' L,
  r = RVal (VObj s_table [(s_root, owner_of u')]) /\ copy_of u u' /\ memory s = M ++ L /\
  map fst L = preorder u' /\ NoDup (preorder u') /\ Forall (fun c => n <= c) (preorder u') /\ nodes_in (memory s) None u'.
Lemma copy_construct_kind : forall tk tv,
  hkind kernel_names [("Key"%string, tk); ("Value"%string, tv)] (scope_of copy_construct_fn) (fn_return copy_construct_fn) =
  Some (ByValue (RClass s_table)).
Proof. intros. vm_compute. reflexivity. Qed.
Lemma wp_hinto_owner : forall refuse t u (Q : state -> value -> Prop) E s,
  Q s (VUniq (owned u)) -> wp (hinto kernel_layout refuse (RUniq t) (RVal (VUniq (owned u)))) Q E s.
Proof.
  intros refuse t u Q E s H. apply wp_hinto_value. unfold initialize. destruct u; cbn;
    first [apply wp_ret; exact H | eapply wp_of_option; [reflexivity | exact H]].
Qed.
Theorem table_copy_construct_spec : forall refuse tk tv less, steady less -> forall M n b u dom ltb,
  table_holds dom ltb M b u -> below n M -> copyable tk tv u ->
  wp (table_run refuse tk tv less tb_copy_construct [RLoc (at_cell b)])
     (copy_constructed M u n) (fun s e => memory s = M /\ copy_fails u e) (State M n).
Proof.
  intros refuse tk tv less St M n b u dom ltb Hb B0 Cp.
  destruct Hb as [[gb Lb] Nu NDu _ _ Bu]. destruct (balanced_parts _ Bu) as [HSu _].
  assert (Du : (depth u < 2 ^ 31)%Z) by (pose proof (depth_word _ Bu); lia).
  assert (Bn : b < n) by exact (lookup_below _ _ _ _ B0 Lb).
  pose proof (fun c (I : In c (cells u)) => nodes_cells_below _ _ _ _ _ Nu B0 I) as Cb.
  table_enter_as tb_copy_construct copy_construct_fn. cbn. cstep.
  eapply wp_mono; [eapply (clone_spec _ _ _ _ St u _ (S n) (member (at_cell b) s_root) None None);
    [ rewrite fetch_cons_other by (cbn; lia); rewrite (fetch_field _ _ _ _ _ _ Lb); reflexivity
    | apply nodes_in_cons_out; [exact Nu | intro I; specialize (Cb _ I); lia]
    | apply below_cons; [eapply below_le; [exact B0 | lia] | lia] | exact HSu | exact Du | exact Cp ]
    | intros [M3 n3] r3 Post | intros [M3 n3] e3 Exc ].
  2: { destruct Exc as [EM3 [_ Fu]]. cbn [memory next] in EM3 |- *. subst M3. cbn [popping memory next].
       split; [reflexivity|]. exact (conj eq_refl Fu). }
  destruct Post as [Hn3 [Bs3 [u' [L [-> [Cu' [EM3 [SpL [NDu' [Fu' Nu']]]]]]]]]]. cbn [memory next] in *. subst M3.
  cbn [app] in *. rewrite owner_owned. cstep. apply wp_hinto_owner. cbn. cstep.
  rewrite <- (owner_owned u').
  assert (Iu' : forall c, In c (cells u') -> S n <= c).
  { intros c I. apply (Permutation_in _ (Permutation_sym (preorder_cells u'))) in I. rewrite Forall_forall in Fu'. exact (Fu' c I). }
  apply nodes_in_uncons in Nu'; [| intro I; specialize (Iu' _ I); lia].
  unfold copy_constructed. cbn [memory next]. split; [lia|]. split; [exact (below_tail _ _ _ _ Bs3)|].
  exists u', L. split; [reflexivity|]. split; [exact Cu'|]. split; [reflexivity|]. split; [exact SpL|]. split; [exact NDu'|].
  split; [|exact Nu']. eapply Forall_impl; [|exact Fu']. cbv beta. intros c I. lia.
Qed.
