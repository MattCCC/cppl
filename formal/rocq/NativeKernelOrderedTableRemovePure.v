(* detail::OrderedTable removal on the node tree: detach_first and remove as functions of the tree, their rows,
   cells and AVL shape, and the steps of the machine the removal proofs share. *)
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

(* detach_first on the node tree: the leftmost node with its row and recorded height, and the tree left. *)
Fixpoint hdetach (t : tree) : option (nat * value * value * Z * tree) :=
  match t with
  | Leaf => None
  | Branch l a k v h r =>
      match l with
      | Leaf => Some (a, k, v, h, r)
      | Branch _ _ _ _ _ _ =>
          match hdetach l with
          | Some (c, ck, cv, hc, l') => Some (c, ck, cv, hc, hrebalance (Branch l' a k v h r))
          | None => None
          end
      end
  end.
Lemma hdetach_left : forall l a k v h r, l <> Leaf -> hdetach (Branch l a k v h r) =
  match hdetach l with Some (c, ck, cv, hc, l') => Some (c, ck, cv, hc, hrebalance (Branch l' a k v h r)) | None => None end.
Proof. intros [|ll b kb vb hb lr] a k v h r N; [contradiction | reflexivity]. Qed.
Lemma hdetach_branch : forall t, t <> Leaf -> exists c ck cv hc t', hdetach t = Some (c, ck, cv, hc, t').
Proof.
  induction t as [|l IHl a k v h r _]; intros N; [contradiction|].
  destruct l as [|ll b kb vb hb lr]; [eexists _, _, _, _, _; reflexivity|].
  rewrite hdetach_left by discriminate. destruct (IHl ltac:(discriminate)) as [c [ck [cv [hc [l' E]]]]].
  rewrite E. eexists _, _, _, _, _; reflexivity.
Qed.
Lemma hdetach_parts : forall t c ck cv hc t', hdetach t = Some (c, ck, cv, hc, t') ->
  cells t = c :: cells t' /\ rows t = (ck, cv) :: rows t'.
Proof.
  induction t as [|l IHl a k v h r _]; intros c ck cv hc t' E; [discriminate|].
  destruct l as [|ll b kb vb hb lr].
  - cbn in E. injection E as <- <- <- <- <-. split; reflexivity.
  - rewrite hdetach_left in E by discriminate.
    destruct (hdetach (Branch ll b kb vb hb lr)) as [[[[[c0 ck0] cv0] hc0] l0]|] eqn:El; [|discriminate].
    injection E as <- <- <- <- <-. destruct (IHl _ _ _ _ _ eq_refl) as [Cl Rl].
    rewrite cells_rebalance, rows_rebalance. cbn [cells rows] in Cl, Rl |- *. rewrite Cl, Rl. split; reflexivity.
Qed.
Lemma shape_rebalance_any : forall t, heights_ok t -> shape (hrebalance t) = tree_rebalance (shape t).
Proof. intros [|l a k v h r] H; [reflexivity|]. destruct H as [Hl [Hr _]]. apply shape_rebalance; assumption. Qed.
Lemma heights_rebalance_any : forall t, heights_ok t -> heights_ok (hrebalance t).
Proof. intros [|l a k v h r] H; [exact I|]. destruct H as [Hl [Hr _]]. apply heights_rebalance; assumption. Qed.
Lemma hdetach_shape : forall t c ck cv hc t', heights_ok t -> hdetach t = Some (c, ck, cv, hc, t') ->
  tree_detach_first (shape t) = Some ((ck, cv), shape t') /\ heights_ok t'.
Proof.
  induction t as [|l IHl a k v h r _]; intros c ck cv hc t' H E; [discriminate|].
  destruct H as [Hl [Hr _]]. destruct l as [|ll b kb vb hb lr].
  - cbn in E. injection E as <- <- <- <- <-. split; [reflexivity | exact Hr].
  - rewrite hdetach_left in E by discriminate.
    destruct (hdetach (Branch ll b kb vb hb lr)) as [[[[[c0 ck0] cv0] hc0] l0]|] eqn:El; [|discriminate].
    injection E as <- <- <- <- <-. destruct (IHl _ _ _ _ _ Hl eq_refl) as [Sl Hl0].
    split; [| apply heights_rebalance; assumption]. rewrite shape_rebalance by assumption.
    change (match @tree_detach_first value value (shape (Branch ll b kb vb hb lr)) with
      | Some (old, rest) => Some (old, tree_rebalance (OTNode rest (k, v) (shape r))) | None => None end =
      Some (ck0, cv0, tree_rebalance (OTNode (shape l0) (k, v) (shape r)))).
    rewrite Sl. reflexivity.
Qed.
Lemma hdetach_avl : forall t c ck cv hc t', heights_ok t -> avl_balanced (shape t) -> hdetach t = Some (c, ck, cv, hc, t') ->
  heights_ok t' /\ avl_balanced (shape t') /\ (depth t' <= depth t + 1)%Z.
Proof.
  intros t c ck cv hc t' H A E. destruct (hdetach_shape t c ck cv hc t' H E) as [S H'].
  destruct (tree_detach_avl _ _ _ A S) as [A' G]. split; [exact H'|]. split; [exact A'|].
  rewrite (depth_height _ H), (depth_height _ H'). unfold height_gap in G. lia.
Qed.

(* remove on the node tree: the tree left and the node freed, if any. *)
Fixpoint hremove (ltb : value -> value -> bool) (x : value) (t : tree) : tree * option nat :=
  match t with
  | Leaf => (Leaf, None)
  | Branch l a k v h r =>
      if ltb x k then
        match hremove ltb x l with
        | (l', Some c) => (hrebalance (Branch l' a k v h r), Some c)
        | (_, None) => (t, None)
        end
      else if ltb k x then
        match hremove ltb x r with
        | (r', Some c) => (hrebalance (Branch l a k v h r'), Some c)
        | (_, None) => (t, None)
        end
      else
        match l, r with
        | Leaf, _ => (hrebalance r, Some a)
        | _, Leaf => (hrebalance l, Some a)
        | _, _ =>
            match hdetach r with
            | Some (c, ck, cv, hc, r') => (hrebalance (Branch l c ck cv hc r'), Some a)
            | None => (t, None)
            end
        end
  end.
Definition removed (o : option nat) : bool := match o with Some _ => true | None => false end.

(* The node tree's remove is tree_remove of NativeOrderedTable on its rows. *)
Lemma hremove_shape : forall ltb x t, heights_ok t ->
  heights_ok (fst (hremove ltb x t)) /\ shape (fst (hremove ltb x t)) = fst (tree_remove (cmp_of ltb) x (shape t)) /\
  removed (snd (hremove ltb x t)) = snd (tree_remove (cmp_of ltb) x (shape t)).
Proof.
  intros ltb x t. induction t as [|l IHl a k v h r IHr]; intros H; [repeat split|].
  pose proof H as H0. destruct H0 as [Hl [Hr Hh]]. cbn [hremove shape tree_remove].
  destruct (ltb x k) eqn:E1; [rewrite (cmp_lt ltb x k E1) |].
  - destruct (IHl Hl) as [H1 [S1 S2]].
    destruct (hremove ltb x l) as [l' [c|]]; destruct (tree_remove (cmp_of ltb) x (shape l)) as [sl [|]];
      cbn [fst snd removed] in *; subst; try discriminate.
    + split; [apply heights_rebalance; assumption|]. rewrite shape_rebalance by assumption. split; reflexivity.
    + repeat split; assumption.
  - destruct (ltb k x) eqn:E2; [rewrite (cmp_gt ltb x k E1 E2) | rewrite (cmp_same ltb x k E1 E2)].
    + destruct (IHr Hr) as [H1 [S1 S2]].
      destruct (hremove ltb x r) as [r' [c|]]; destruct (tree_remove (cmp_of ltb) x (shape r)) as [sr [|]];
        cbn [fst snd removed] in *; subst; try discriminate.
      * split; [apply heights_rebalance; assumption|]. rewrite shape_rebalance by assumption. split; reflexivity.
      * repeat split; assumption.
    + destruct l as [|ll b kb vb hb lr]; [cbn [fst snd removed shape];
        split; [apply heights_rebalance_any; exact Hr | split; [apply shape_rebalance_any; exact Hr | reflexivity]]|].
      destruct r as [|rl c kc vc hc rr]; [cbn [fst snd removed shape];
        split; [apply heights_rebalance_any; exact Hl | split; [apply shape_rebalance_any; exact Hl | reflexivity]]|].
      destruct (hdetach_branch (Branch rl c kc vc hc rr) ltac:(discriminate)) as [d [dk [dv [dh [r' E]]]]].
      destruct (hdetach_shape _ _ _ _ _ _ Hr E) as [Sd Hr'].
      change (shape (Branch rl c kc vc hc rr)) with (OTNode (shape rl) (kc, vc) (shape rr)) in Sd.
      change (shape (Branch ll b kb vb hb lr)) with (OTNode (shape ll) (kb, vb) (shape lr)).
      change (shape (Branch rl c kc vc hc rr)) with (OTNode (shape rl) (kc, vc) (shape rr)).
      cbn [fst snd]. rewrite E, Sd. cbn [fst snd removed].
      split; [apply heights_rebalance; assumption|]. rewrite shape_rebalance by assumption. split; reflexivity.
Qed.
Lemma hremove_avl : forall ltb x t, heights_ok t -> avl_balanced (shape t) ->
  heights_ok (fst (hremove ltb x t)) /\ avl_balanced (shape (fst (hremove ltb x t))) /\
  (depth (fst (hremove ltb x t)) <= depth t + 1)%Z.
Proof.
  intros ltb x t H A. destruct (hremove_shape ltb x t H) as [H' [S _]].
  destruct (tree_remove_avl (cmp_of ltb) x (shape t) A) as [A' G]. rewrite <- S in A', G.
  split; [exact H'|]. split; [exact A'|]. rewrite (depth_height _ H), (depth_height _ H').
  unfold height_gap in G. lia.
Qed.

(* The cells of the tree remove leaves: those of the tree but the freed node's. *)
Lemma hremove_cells : forall ltb x t,
  match hremove ltb x t with (t', Some c) => Permutation (cells t) (c :: cells t') | (t', None) => t' = t end.
Proof.
  intros ltb x t. induction t as [|l IHl a k v h r IHr]; [reflexivity|]. cbn [hremove].
  destruct (ltb x k).
  - destruct (hremove ltb x l) as [l' [c|]]; [|subst; reflexivity]. rewrite cells_rebalance.
    exact (Permutation_app_tail (a :: cells r) IHl).
  - destruct (ltb k x).
    + destruct (hremove ltb x r) as [r' [c|]]; [|subst; reflexivity]. rewrite cells_rebalance.
      change (Permutation (cells l ++ a :: cells r) (c :: cells l ++ a :: cells r')).
      transitivity (cells l ++ a :: c :: cells r'); [exact (Permutation_app_head _ (perm_skip a IHr))|].
      transitivity (cells l ++ c :: a :: cells r'); [exact (Permutation_app_head _ (perm_swap c a _))|].
      symmetry. apply Permutation_middle.
    + destruct l as [|ll b kb vb hb lr]; [rewrite cells_rebalance; apply Permutation_refl|].
      destruct r as [|rl d kd vd hd rr].
      * rewrite cells_rebalance. change (Permutation (cells (Branch ll b kb vb hb lr) ++ [a]) (a :: cells (Branch ll b kb vb hb lr))).
        symmetry. apply Permutation_cons_append.
      * destruct (hdetach_branch (Branch rl d kd vd hd rr) ltac:(discriminate)) as [c [ck [cv [hc [r' E]]]]].
        rewrite E. destruct (hdetach_parts _ _ _ _ _ _ E) as [Cc _]. rewrite cells_rebalance.
        change (Permutation (cells (Branch ll b kb vb hb lr) ++ a :: cells (Branch rl d kd vd hd rr))
          (a :: cells (Branch ll b kb vb hb lr) ++ c :: cells r')).
        rewrite Cc. symmetry. apply Permutation_middle.
Qed.

Lemma remove_at_app : forall A m (L1 L2 : list A), m < List.length L1 -> remove_at m (L1 ++ L2) = remove_at m L1 ++ L2.
Proof.
  intros. unfold remove_at. rewrite firstn_app, skipn_app. replace (m - List.length L1) with 0 by lia.
  replace (S m - List.length L1) with 0 by lia. cbn. rewrite app_nil_r, <- app_assoc. reflexivity.
Qed.
Lemma remove_at_shift : forall A m (L1 L2 : list A), remove_at (List.length L1 + m) (L1 ++ L2) = L1 ++ remove_at m L2.
Proof.
  intros. unfold remove_at. rewrite firstn_app, skipn_app. rewrite firstn_all2 by lia. rewrite (skipn_all2 L1) by lia.
  replace (List.length L1 + m - List.length L1) with m by lia.
  replace (S (List.length L1 + m) - List.length L1) with (S m) by lia. rewrite <- app_assoc. reflexivity.
Qed.
Lemma remove_at_mid : forall A (L1 L2 : list A) y, remove_at (List.length L1) (L1 ++ y :: L2) = L1 ++ L2.
Proof. intros. replace (List.length L1) with (List.length L1 + 0) by lia. rewrite remove_at_shift. reflexivity. Qed.

Lemma hremove_rows : forall dom less ltb x t i, strict_weak dom less ltb -> dom x ->
  Forall (fun row => dom (fst row)) (rows t) -> StronglySorted (before ltb) (rows t) ->
  match hremove ltb x t with
  | (t', Some c) => exists m, locate ltb x (rows t) i = (i + m, true) /\ nth_error (cells t) m = Some c /\
       rows t' = remove_at m (rows t) /\ cells t' = remove_at m (cells t)
  | (t', None) => t' = t /\ exists m, locate ltb x (rows t) i = (i + m, false)
  end.
Proof.
  intros dom less ltb x t. induction t as [|l IHl c0 k v h r IHr]; intros i SW Dx D So.
  - cbn. split; [reflexivity|]. exists 0. rewrite Nat.add_0_r. reflexivity.
  - cbn [rows] in D, So. apply Forall_app in D. destruct D as [Dl Dkr]. inversion Dkr as [|? ? Dk Dr]; subst. cbn in Dk.
    destruct (strongly_app _ _ _ So) as [Sl [Skr Fl]]. apply StronglySorted_inv in Skr. destruct Skr as [Sr Fr].
    assert (Lk : Forall (fun row => ltb (fst row) k = true) (rows l)).
    { rewrite Forall_forall in Fl, Dl |- *. intros row Hr. specialize (Fl row Hr). inversion Fl. assumption. }
    assert (Bl : forall row, In row (rows l) -> dom (fst row)) by (rewrite Forall_forall in Dl; exact Dl).
    pose proof (cells_length l) as Cl. cbn [hremove rows cells].
    destruct (ltb x k) eqn:E1.
    + specialize (IHl i SW Dx Dl Sl). pose proof (locate_bound ltb x (rows l) i) as Bd.
      destruct (hremove ltb x l) as [l' [c|]].
      * destruct IHl as [m [Lm [Nm [Rm Cm]]]].
        assert (Mm : m < List.length (rows l)) by (rewrite <- Cl; apply nth_error_Some; congruence).
        exists m. split; [|split; [|split]].
        -- rewrite locate_app, Lm. cbn [fst].
           replace (Nat.eqb (i + m) (i + List.length (rows l))) with false by (symmetry; apply Nat.eqb_neq; lia). reflexivity.
        -- rewrite nth_error_app1 by lia. exact Nm.
        -- rewrite rows_rebalance. cbn [rows]. rewrite Rm. symmetry. apply remove_at_app. lia.
        -- rewrite cells_rebalance. cbn [cells]. rewrite Cm. symmetry. apply remove_at_app. lia.
      * destruct IHl as [-> [m Lm]]. split; [reflexivity|]. exists m. rewrite Lm in Bd. cbn [fst] in Bd.
        rewrite locate_app, Lm. cbn [fst]. destruct (Nat.eqb_spec (i + m) (i + List.length (rows l))); [|reflexivity].
        cbn. rewrite (order_asymmetric _ _ _ _ _ SW Dx Dk E1), E1. cbn. f_equal. lia.
    + destruct (ltb k x) eqn:E2.
      * rewrite locate_app, locate_all_before.
        2: { rewrite Forall_forall in Lk |- *. intros row Hr. exact (order_transitive _ _ _ SW _ _ _ (Bl row Hr) Dk Dx (Lk row Hr) E2). }
        cbn [fst]. rewrite Nat.eqb_refl. cbn [locate]. rewrite E2.
        specialize (IHr (S (i + List.length (rows l))) SW Dx Dr Sr).
        destruct (hremove ltb x r) as [r' [c|]].
        -- destruct IHr as [m [Lm [Nm [Rm Cm]]]]. exists (List.length (rows l) + S m). split; [|split; [|split]].
           ++ rewrite Lm. f_equal. lia.
           ++ rewrite nth_error_app2 by lia. rewrite Cl.
              replace (List.length (rows l) + S m - List.length (rows l)) with (S m) by lia. exact Nm.
           ++ rewrite rows_rebalance. cbn [rows]. rewrite Rm, remove_at_shift. reflexivity.
           ++ rewrite cells_rebalance. cbn [cells]. rewrite Cm, <- Cl, remove_at_shift. reflexivity.
        -- destruct IHr as [-> [m Lm]]. split; [reflexivity|]. exists (List.length (rows l) + S m). rewrite Lm. f_equal. lia.
      * assert (Lc : locate ltb x (rows l ++ (k, v) :: rows r) i = (i + List.length (rows l), true)).
        { rewrite locate_app, locate_all_before.
          2: { rewrite Forall_forall in Lk |- *. intros row Hr.
               exact (order_before_equivalent _ _ _ _ _ _ SW (Bl row Hr) Dk Dx (Lk row Hr) E1 E2). }
          cbn [fst]. rewrite Nat.eqb_refl. cbn. rewrite E2, E1. reflexivity. }
        assert (Nc : nth_error (cells l ++ c0 :: cells r) (List.length (rows l)) = Some c0)
          by (rewrite nth_error_app2 by lia; rewrite Cl, Nat.sub_diag; reflexivity).
        assert (Rr : remove_at (List.length (rows l)) (rows l ++ (k, v) :: rows r) = rows l ++ rows r) by apply remove_at_mid.
        assert (Cr : remove_at (List.length (rows l)) (cells l ++ c0 :: cells r) = cells l ++ cells r)
          by (rewrite <- Cl; apply remove_at_mid).
        destruct l as [|ll b kb vb hb lr]; [| destruct r as [|rl d kd vd hd rr]]; cbv beta iota.
        -- exists (List.length (rows Leaf)). split; [exact Lc|]. split; [exact Nc|].
           rewrite rows_rebalance, cells_rebalance, Rr, Cr. split; reflexivity.
        -- exists (List.length (rows (Branch ll b kb vb hb lr))). split; [exact Lc|]. split; [exact Nc|].
           rewrite rows_rebalance, cells_rebalance, Rr, Cr. split; symmetry; apply app_nil_r.
        -- destruct (hdetach_branch (Branch rl d kd vd hd rr) ltac:(discriminate)) as [e [ek [ev [eh [r' E]]]]].
           rewrite E. destruct (hdetach_parts _ _ _ _ _ _ E) as [Ce Re].
           exists (List.length (rows (Branch ll b kb vb hb lr))). split; [exact Lc|]. split; [exact Nc|].
           rewrite rows_rebalance, cells_rebalance, Rr, Cr, Ce, Re. split; reflexivity.
Qed.

Lemma wp_hinto_unique_move : forall layout refuse u M q o M1 (Q : state -> value -> Prop) E n,
  fetch M q = Some (VUniq o) -> assign false M q (VUniq None) = Some M1 -> Q (State M1 n) (VUniq o) ->
  wp (hinto layout refuse (RUniq u) (RMove q)) Q E (State M n).
Proof.
  intros. unfold hinto, hobtain. apply wp_chain. apply wp_chain. eapply wp_load; [exact H | reflexivity |]. cbn.
  first [apply wp_then | apply wp_chain]. eapply wp_store; [exact H0 |]. apply wp_ret. unfold initialize. cbn.
  first [apply wp_ret; exact H1 | exact H1 | (eapply wp_of_option; [reflexivity | exact H1])].
Qed.
Lemma absent_same : forall n M R c, below n M -> map fst R = map fst M -> n <= c -> lookup c R = None.
Proof.
  intros n M R c B S L. apply lookup_absent. rewrite S. intros I. pose proof (spine_below n M c B I). lia.
Qed.
Lemma nodup_drop2 : forall (q b : nat) L, NoDup (q :: b :: L) -> NoDup (q :: L).
Proof.
  intros q b L H. apply NoDup_cons_iff in H. destruct H as [N H]. apply NoDup_cons_iff in H. destruct H as [_ H].
  constructor; [intros I; apply N; right; exact I | exact H].
Qed.
Lemma drop_spine : forall a M M', map fst M' = map fst M -> map fst (drop a M') = map fst (drop a M).
Proof.
  intros a M. induction M as [|[b c] M IH]; intros [|[b' c'] M'] S; cbn in S; try discriminate; [reflexivity|].
  injection S as -> S.
  change (drop a ((b, c') :: M')) with (if Nat.eqb a b then M' else (b, c') :: drop a M').
  change (drop a ((b, c) :: M)) with (if Nat.eqb a b then M else (b, c) :: drop a M).
  destruct (Nat.eqb a b); [exact S | cbn [map fst]; f_equal; exact (IH _ S)].
Qed.
Lemma wp_delete_node : forall M n a g k v p h (Q : state -> unit -> Prop) E,
  lookup a M = Some (Cell g (node k v Leaf Leaf p h)) -> Q (State (drop a M) n) tt ->
  wp (deleting (owner a)) Q E (State M n).
Proof.
  intros M n a g k v p h Q E L H. apply (delete_tree_spec (Branch Leaf a k v h Leaf) M n p Q E).
  - split; [exists g; exact L | split; exact I].
  - repeat constructor. intros [].
  - exact H.
Qed.
Lemma wp_hinto_bool : forall layout refuse b (Q : state -> value -> Prop) E s,
  Q s (VBool b) -> wp (hinto layout refuse (RInt KBool) (RVal (VBool b))) Q E s.
Proof.
  intros. apply wp_hinto_value. unfold initialize. destruct b; cbn;
    first [apply wp_ret; exact H | exact H | (eapply wp_of_option; [reflexivity | exact H])].
Qed.
(* A statement with no return in it goes on with the next one: the dead return branches of wp_then are not built. *)
Lemma wp_then_next : forall m k Q E s, wp m (fun t c => c = CNext /\ wp k Q E t) E s -> wp (then_ m k) Q E s.
Proof. intros m k Q E s H. apply wp_then. eapply wp_mono; [exact H | | auto]. intros t c [-> W]. exact W. Qed.
Ltac rstep := repeat (first [ lazymatch goal with
  | |- wp (then_ ?m _) _ _ _ => lazymatch m with context [CReturn] => apply wp_then | _ => apply wp_then_next end
  | |- wp (hinto _ _ (RUniq _) (RMove _)) _ _ _ => eapply wp_hinto_unique_move; [ofetch | oassign |]
  | |- wp (pointed (VPtr (Some _))) _ _ _ => apply wp_pointed_cell
  | |- wp (hinto _ _ (RInt KBool) (RVal (VBool _))) _ _ _ => apply wp_hinto_bool
  | |- wp (local (owner _) _) _ _ _ => apply wp_local_owner
  | |- wp (deleting (owner _)) _ _ _ => eapply wp_delete_node; [look; reflexivity |]
  | |- wp (deleting (VUniq (Some (VPtr (Some (at_cell _)))))) _ _ _ => eapply wp_delete_node; [look; reflexivity |]
  | |- popping _ _ _ _ => repeat (first [rewrite put_cons_ne by lia | rewrite put_cons_eq | rewrite drop_cons_ne by lia]);
      cbn [popping memory next generation]; split; [reflexivity|]
  end
  | istep1 | progress rewrite ?Nat.eqb_refl | progress resolve_calls | resolve_named ]; cbn).
Lemma low_branch : forall l a k v h r, (0 <= h < 2 ^ 29)%Z -> low l -> low r -> low (Branch l a k v h r).
Proof. intros l a k v h r H Hl Hr. exact (conj H (conj Hl Hr)). Qed.
(* Lookups and frames through put and drop, with the disequalities taken from the context before lia. *)
Ltac neq := first [assumption | apply not_eq_sym; assumption | lia].
Ltac rlook :=
  repeat (first [ rewrite lookup_cons_eq | rewrite lookup_cons_ne by neq | rewrite lookup_put_other by neq
                | erewrite lookup_put_same by (rlook; reflexivity) | rewrite lookup_drop_other by neq
                | match goal with Hl : lookup ?x ?m = _ |- context [lookup ?x ?m] => rewrite Hl end ]).
Ltac frame_neq := repeat (first [rewrite lookup_drop_other by neq | rewrite lookup_put_other by neq]).
Lemma lookup_drop_some : forall a x d M, lookup x (drop a M) = Some d -> exists d', lookup x M = Some d'.
Proof.
  intros a x d M. induction M as [|[b c] M IH]; intros L; [discriminate|].
  change (drop a ((b, c) :: M)) with (if Nat.eqb a b then M else (b, c) :: drop a M) in L.
  change (lookup x ((b, c) :: M)) with (if Nat.eqb x b then Some c else lookup x M).
  destruct (Nat.eqb x b) eqn:Ex; [eexists; reflexivity|].
  destruct (Nat.eqb a b); [eexists; exact L|].
  change (lookup x ((b, c) :: drop a M)) with (if Nat.eqb x b then Some c else lookup x (drop a M)) in L.
  rewrite Ex in L. exact (IH L).
Qed.
Lemma below_dropped : forall n a M, below n M -> below n (drop a M).
Proof. intros n a M B x d L. destruct (lookup_drop_some a x d M L) as [d' L']. exact (B x d' L'). Qed.

Definition tb_detach_first := Eval vm_compute in table_function "detail::OrderedTable::detach_first".
Definition tb_remove := Eval vm_compute in table_function "detail::OrderedTable::remove".
Definition tb_erase := Eval vm_compute in table_function "detail::OrderedTable::erase".
Definition detach_fn := Eval vm_compute in function_of tb_detach_first.
Definition remove_fn := Eval vm_compute in function_of tb_remove.
Definition erase_fn := Eval vm_compute in function_of tb_erase.
