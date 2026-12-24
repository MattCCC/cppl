(* remove of ordered_table.hpp on the table machine.

   Purpose: the contract of remove (code_119) under `opens`, where every
   comparison `Less{}(a, b)` is answered from outside and client code may
   have changed its own part of the store. It is the transliteration of the
   removal proofs of the corpus (NativeKernelOrderedTableRemove, RemoveHere,
   RemoveBoth), by induction on the tree: the row is sought to the left or
   to the right, where the node is rebalanced after the call if a row went,
   or it is the row of the node, whose place is taken by nothing, by its
   only child, or by the first node of its right subtree (detach_first).

   Two statements are proved:

   - remove_holds: the post `removal`, which says what the corpus says of the
     storage left, `map fst (memory (blocks h')) = map fst (drop a B)`, and
     bounds the depth on both sides (the induction needs the lower bound).
     It asks neither that the names of the storage are apart nor that the
     key lies outside the automatic objects.
   - remove_goal_holds: NativeUnrTableGoals.remove_goal, which says of the
     node taken out `lookup a (memory (blocks h')) = None`. It follows from
     remove_holds because the names of the storage are apart: the machine
     gives back the first cell of a name only.

   Premises of remove_holds: the owner is a member of an object in a cell,
   the tree lies in storage with its cells apart from that cell, its heights
   are the recorded ones, it is balanced and lower than 2^28, what the key's
   place holds satisfies X for every part of client code that a comparison
   may leave, under std::less the key and the keys of the tree are integers
   of one kind read where no record is kept, and the end of a key or a
   mapped value frees nothing.

   Place under M7: row `library-primitives`, OrderedTable; the member behind
   erase. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic NativeKernelProgram
  NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableBalance
  NativeKernelOrderedTableHeights NativeKernelOrderedTableRemovePure NativeKernelOrderedTableCopy
  NativeUnrTarget NativeUnrBufferMachine NativeUnrTableMachine NativeUnrTableLibrary
  NativeUnrTableSource NativeUnrTableCode NativeUnrTableLogic NativeUnrTableTree NativeUnrTableGoals
  NativeUnrTableHeights NativeUnrTableRotate NativeUnrTableRebalance NativeUnrTableDelete NativeUnrTableDetach.
From CppL Require NativeUnrBufferLogic NativeKernelOrderedTableRemoveBoth.
Import ListNotations.
Local Open Scope list_scope.

Local Abbreviation hshape := NativeKernelOrderedTableHeights.shape.

(* ------------------------------------------------------------------------ *)
(* A list without its element at a rank. *)
Lemma without_left : forall A (xs ys : list A) i, i < List.length xs ->
  firstn i (xs ++ ys) ++ skipn (S i) (xs ++ ys) = (firstn i xs ++ skipn (S i) xs) ++ ys.
Proof.
  intros A xs ys. induction xs as [|y xs IH]; intros i Hi; [cbn [List.length] in Hi; lia|].
  destruct i as [|i]; [reflexivity|].
  change (y :: (firstn i (xs ++ ys) ++ skipn (S i) (xs ++ ys)) = y :: ((firstn i xs ++ skipn (S i) xs) ++ ys)).
  f_equal. apply IH. cbn [List.length] in Hi. lia.
Qed.
Lemma without_right : forall A (xs ys : list A) x i,
  firstn (S (List.length xs) + i) (xs ++ x :: ys) ++ skipn (S (S (List.length xs) + i)) (xs ++ x :: ys) =
  xs ++ x :: (firstn i ys ++ skipn (S i) ys).
Proof.
  intros A xs ys x i. induction xs as [|y xs IH]; [reflexivity|].
  change (y :: (firstn (S (List.length xs) + i) (xs ++ x :: ys) ++ skipn (S (S (List.length xs) + i)) (xs ++ x :: ys)) =
          y :: (xs ++ x :: (firstn i ys ++ skipn (S i) ys))).
  f_equal. exact IH.
Qed.
Lemma without_here : forall A (xs ys : list A) x,
  firstn (List.length xs) (xs ++ x :: ys) ++ skipn (S (List.length xs)) (xs ++ x :: ys) = xs ++ ys.
Proof.
  intros A xs ys x. induction xs as [|y xs IH]; [reflexivity|].
  change (y :: (firstn (List.length xs) (xs ++ x :: ys) ++ skipn (S (List.length xs)) (xs ++ x :: ys)) = y :: (xs ++ ys)).
  f_equal. exact IH.
Qed.

(* A search that ends on a node ends at a rank of the tree. *)
Lemma descent_found : forall key X t ms i a, descent key X t ms i (Some a) -> i < List.length (cells t).
Proof.
  intros key X t ms i a D. remember (Some a) as fo eqn:Ef. revert Ef.
  induction D as [|l b k v h r x ms i fo Hx D IH|l b k v h r x x' ms i fo Hx Hx' D IH|l b k v h r x x' Hx Hx'];
    intros Ef; cbn [cells]; rewrite ?length_app; cbn [List.length].
  - discriminate Ef.
  - specialize (IH Ef). lia.
  - specialize (IH Ef). lia.
  - lia.
Qed.

(* A cell whose name the storage does not have, and the names left when the
   cell of a name is given back where the names are apart. *)
Lemma absent_lookup : forall a (M : heap), ~ In a (map fst M) -> lookup a M = None.
Proof.
  intros a M. induction M as [|[b c] M IH]; intros N; [reflexivity|]. cbn [lookup].
  destruct (Nat.eqb_spec a b) as [->|D]; [exfalso; apply N; left; reflexivity|].
  apply IH. intros I0. apply N. right. exact I0.
Qed.
Lemma absent_dropped : forall a (M : heap), NoDup (map fst M) -> ~ In a (map fst (drop a M)).
Proof.
  intros a M. induction M as [|[b c] M IH]; intros U; [intros []|].
  cbn [map fst] in U. apply NoDup_cons_iff in U. destruct U as [U1 U2]. cbn [drop].
  destruct (Nat.eqb_spec a b) as [->|D]; [exact U1|].
  cbn [map fst]. intros [E0|I0]; [exact (D (eq_sym E0)) | exact (IH U2 I0)].
Qed.
Lemma spine_gone : forall a (B M : heap), NoDup (map fst B) -> map fst M = map fst (drop a B) -> lookup a M = None.
Proof. intros a B M U S. apply absent_lookup. rewrite S. apply absent_dropped. exact U. Qed.

(* ------------------------------------------------------------------------ *)
(* Heights. A node one of whose subtrees has lost at most one level, and has
   not grown, is balanced again by rebalance, and the tree it leaves has
   lost at most one level and has not grown. *)
Lemma mended : forall l r l' r' a' k' v' h',
  heights_ok l -> heights_ok r -> height_gap (hshape l) (hshape r) 1 ->
  heights_ok l' -> avl_balanced (hshape l') -> heights_ok r' -> avl_balanced (hshape r') ->
  (depth l - 1 <= depth l' <= depth l)%Z -> (depth r - 1 <= depth r' <= depth r)%Z ->
  (depth l' = depth l \/ depth r' = depth r) ->
  heights_ok (hrebalance (Branch l' a' k' v' h' r')) /\
  avl_balanced (hshape (hrebalance (Branch l' a' k' v' h' r'))) /\
  (refreshed l r - 1 <= depth (hrebalance (Branch l' a' k' v' h' r')) <= refreshed l r)%Z.
Proof.
  intros l r l' r' a' k' v' h' Hl Hr G Hl' Al' Hr' Ar' Dl Dr Same.
  pose proof (heights_rebalance l' a' k' v' h' r' Hl' Hr') as Hn.
  pose proof (shape_rebalance l' a' k' v' h' r' Hl' Hr') as Sn.
  pose proof (depth_height _ Hl) as El. pose proof (depth_height _ Hr) as Er.
  pose proof (depth_height _ Hl') as El'. pose proof (depth_height _ Hr') as Er'.
  pose proof (depth_height _ Hn) as En. rewrite Sn in En.
  assert (G1 : height_gap (hshape l) (hshape l') 1) by (unfold height_gap; lia).
  assert (G2 : height_gap (hshape r) (hshape r') 1) by (unfold height_gap; lia).
  assert (G3 : tree_height (hshape l) = tree_height (hshape l') \/ tree_height (hshape r) = tree_height (hshape r'))
    by (destruct Same; [left | right]; lia).
  destruct (rebalance_after_single_change _ (hshape l) (hshape r) (hshape l') (hshape r') (k', v') (k', v')
              Al' Ar' G G1 G2 G3) as [Av Gap].
  assert (G4 : height_gap (hshape l') (hshape r') 2) by (unfold height_gap in *; destruct G3; lia).
  destruct (rebalance_local_avl _ (hshape l') (hshape r') (k', v') Al' Ar' G4) as [_ [_ High]].
  split; [exact Hn|]. split; [rewrite Sn; exact Av|].
  unfold height_gap in Gap. cbn [tree_height] in Gap. unfold refreshed. lia.
Qed.

(* detach_first takes at most one level off and adds none. *)
Lemma hdetach_depth : forall t c ck cv hc t', heights_ok t -> avl_balanced (hshape t) ->
  hdetach t = Some (c, ck, cv, hc, t') -> (depth t - 1 <= depth t' <= depth t)%Z.
Proof.
  induction t as [|l IHl a k v h r _]; intros c ck cv hc t' H Av E; [discriminate|].
  destruct (heights_children _ _ _ _ _ _ H) as [Dl Dr].
  destruct H as [Hl [Hr Hh]]. destruct Av as [Al [Ar G]].
  destruct l as [|ll b kb vb hb lr].
  - cbn in E. injection E as <- <- <- <- <-. cbn [depth] in *. unfold refreshed in Hh. cbn [depth] in Hh. lia.
  - rewrite hdetach_left in E by discriminate.
    destruct (hdetach (Branch ll b kb vb hb lr)) as [[[[[c0 ck0] cv0] hc0] l0]|] eqn:El; [|discriminate].
    injection E as <- <- <- <- <-.
    destruct (hdetach_avl _ _ _ _ _ _ Hl Al El) as [Hl0 [Al0 _]].
    pose proof (IHl _ _ _ _ _ Hl Al eq_refl) as Dl0.
    destruct (mended (Branch ll b kb vb hb lr) r l0 r a k v h Hl Hr G Hl0 Al0 Hr Ar Dl0
                ltac:(lia) ltac:(right; reflexivity)) as [_ [_ D]].
    assert (Fin : (h - 1 <= depth (hrebalance (Branch l0 a k v h r)) <= h)%Z)
      by (unfold refreshed in *; cbn [depth] in *; lia).
    exact Fin.
Qed.

(* rebalance leaves a balanced tree as high as it was. *)
Lemma rebalance_kept : forall t, heights_ok t -> avl_balanced (hshape t) ->
  heights_ok (hrebalance t) /\ avl_balanced (hshape (hrebalance t)) /\ depth (hrebalance t) = depth t.
Proof.
  intros t H Av. pose proof (heights_rebalance_any t H) as Hn.
  pose proof (shape_rebalance_any t H) as Sn. rewrite (balanced_tree_unchanged _ _ Av) in Sn.
  split; [exact Hn|]. split; [rewrite Sn; exact Av|].
  rewrite (depth_height _ Hn), (depth_height _ H), Sn. reflexivity.
Qed.

(* What remove leaves of the tree, case by case: its rows without the one at
   the rank found, its cells without the one taken out, its heights. *)
Lemma removed_left : forall l a k v h r l' (x : nat) i,
  heights_ok (Branch l a k v h r) -> avl_balanced (hshape (Branch l a k v h r)) ->
  heights_ok l' -> avl_balanced (hshape l') -> (depth l - 1 <= depth l' <= depth l)%Z ->
  i < List.length (cells l) -> rows l' = firstn i (rows l) ++ skipn (S i) (rows l) ->
  Permutation (x :: cells l') (cells l) ->
  rows (hrebalance (Branch l' a k v h r)) =
    firstn i (rows (Branch l a k v h r)) ++ skipn (S i) (rows (Branch l a k v h r)) /\
  Permutation (x :: cells (hrebalance (Branch l' a k v h r))) (cells (Branch l a k v h r)) /\
  heights_ok (hrebalance (Branch l' a k v h r)) /\ avl_balanced (hshape (hrebalance (Branch l' a k v h r))) /\
  (depth (Branch l a k v h r) - 1 <= depth (hrebalance (Branch l' a k v h r)) <= depth (Branch l a k v h r))%Z.
Proof.
  intros l a k v h r l' x i Hs Av Hl' Al' Dl' Fi Rw Pm. destruct Hs as [Hl [Hr Hh]]. destruct Av as [Al [Ar G]].
  destruct (mended l r l' r a k v h Hl Hr G Hl' Al' Hr Ar Dl' ltac:(lia) ltac:(right; reflexivity)) as (M1 & M2 & M3).
  split.
  { rewrite rows_rebalance. cbn [rows]. rewrite without_left by (rewrite <- cells_length; exact Fi).
    rewrite Rw. reflexivity. }
  split.
  { rewrite cells_rebalance. cbn [cells]. exact (Permutation_app_tail (a :: cells r) Pm). }
  split; [exact M1|]. split; [exact M2|]. unfold refreshed in *. cbn [depth] in *. lia.
Qed.
Lemma removed_right : forall l a k v h r r' (x : nat) i,
  heights_ok (Branch l a k v h r) -> avl_balanced (hshape (Branch l a k v h r)) ->
  heights_ok r' -> avl_balanced (hshape r') -> (depth r - 1 <= depth r' <= depth r)%Z ->
  rows r' = firstn i (rows r) ++ skipn (S i) (rows r) ->
  Permutation (x :: cells r') (cells r) ->
  rows (hrebalance (Branch l a k v h r')) =
    firstn (S (List.length (cells l)) + i) (rows (Branch l a k v h r)) ++
    skipn (S (S (List.length (cells l)) + i)) (rows (Branch l a k v h r)) /\
  Permutation (x :: cells (hrebalance (Branch l a k v h r'))) (cells (Branch l a k v h r)) /\
  heights_ok (hrebalance (Branch l a k v h r')) /\ avl_balanced (hshape (hrebalance (Branch l a k v h r'))) /\
  (depth (Branch l a k v h r) - 1 <= depth (hrebalance (Branch l a k v h r')) <= depth (Branch l a k v h r))%Z.
Proof.
  intros l a k v h r r' x i Hs Av Hr' Ar' Dr' Rw Pm. destruct Hs as [Hl [Hr Hh]]. destruct Av as [Al [Ar G]].
  destruct (mended l r l r' a k v h Hl Hr G Hl Al Hr' Ar' ltac:(lia) Dr' ltac:(left; reflexivity)) as (M1 & M2 & M3).
  split.
  { rewrite rows_rebalance. cbn [rows]. rewrite (cells_length l), without_right, Rw. reflexivity. }
  split.
  { rewrite cells_rebalance. cbn [cells].
    eapply perm_trans; [apply Permutation_middle|]. apply Permutation_app_head.
    eapply perm_trans; [apply perm_swap|]. apply perm_skip. exact Pm. }
  split; [exact M1|]. split; [exact M2|]. unfold refreshed in *. cbn [depth] in *. lia.
Qed.
Lemma removed_first : forall a k v h r, heights_ok (Branch Leaf a k v h r) ->
  avl_balanced (hshape (Branch Leaf a k v h r)) ->
  rows (hrebalance r) = firstn 0 (rows (Branch Leaf a k v h r)) ++ skipn 1 (rows (Branch Leaf a k v h r)) /\
  Permutation (a :: cells (hrebalance r)) (cells (Branch Leaf a k v h r)) /\
  heights_ok (hrebalance r) /\ avl_balanced (hshape (hrebalance r)) /\
  (depth (Branch Leaf a k v h r) - 1 <= depth (hrebalance r) <= depth (Branch Leaf a k v h r))%Z.
Proof.
  intros a k v h r Hs Av. destruct (heights_children _ _ _ _ _ _ Hs) as [_ Dr].
  destruct Hs as [_ [Hr Hh]]. destruct Av as [_ [Ar _]].
  destruct (rebalance_kept r Hr Ar) as (H1 & H2 & H3).
  split; [rewrite rows_rebalance; reflexivity|]. split; [rewrite cells_rebalance; apply Permutation_refl|].
  split; [exact H1|]. split; [exact H2|]. rewrite H3. unfold refreshed in *. cbn [depth] in *. lia.
Qed.
Lemma removed_last : forall l a k v h, heights_ok (Branch l a k v h Leaf) ->
  avl_balanced (hshape (Branch l a k v h Leaf)) ->
  rows (hrebalance l) = firstn (List.length (cells l)) (rows (Branch l a k v h Leaf)) ++
                        skipn (S (List.length (cells l))) (rows (Branch l a k v h Leaf)) /\
  Permutation (a :: cells (hrebalance l)) (cells (Branch l a k v h Leaf)) /\
  heights_ok (hrebalance l) /\ avl_balanced (hshape (hrebalance l)) /\
  (depth (Branch l a k v h Leaf) - 1 <= depth (hrebalance l) <= depth (Branch l a k v h Leaf))%Z.
Proof.
  intros l a k v h Hs Av. destruct (heights_children _ _ _ _ _ _ Hs) as [Dl _].
  destruct Hs as [Hl [_ Hh]]. destruct Av as [Al _].
  destruct (rebalance_kept l Hl Al) as (H1 & H2 & H3).
  split.
  { rewrite rows_rebalance. cbn [rows]. rewrite (cells_length l), without_here, app_nil_r. reflexivity. }
  split; [rewrite cells_rebalance; cbn [cells]; apply Permutation_cons_append|].
  split; [exact H1|]. split; [exact H2|]. rewrite H3. unfold refreshed in *. cbn [depth] in *. lia.
Qed.
Lemma removed_both : forall l a k v h r c ck cv hc r', heights_ok (Branch l a k v h r) ->
  avl_balanced (hshape (Branch l a k v h r)) -> hdetach r = Some (c, ck, cv, hc, r') ->
  rows (hrebalance (Branch l c ck cv hc r')) =
    firstn (List.length (cells l)) (rows (Branch l a k v h r)) ++
    skipn (S (List.length (cells l))) (rows (Branch l a k v h r)) /\
  Permutation (a :: cells (hrebalance (Branch l c ck cv hc r'))) (cells (Branch l a k v h r)) /\
  heights_ok (hrebalance (Branch l c ck cv hc r')) /\ avl_balanced (hshape (hrebalance (Branch l c ck cv hc r'))) /\
  (depth (Branch l a k v h r) - 1 <= depth (hrebalance (Branch l c ck cv hc r')) <= depth (Branch l a k v h r))%Z.
Proof.
  intros l a k v h r c ck cv hc r' Hs Av Ei. destruct Hs as [Hl [Hr Hh]]. destruct Av as [Al [Ar G]].
  destruct (hdetach_parts _ _ _ _ _ _ Ei) as [Cc Rc].
  destruct (hdetach_avl _ _ _ _ _ _ Hr Ar Ei) as [Hr' [Ar' _]].
  pose proof (hdetach_depth _ _ _ _ _ _ Hr Ar Ei) as Dr'.
  destruct (mended l r l r' c ck cv hc Hl Hr G Hl Al Hr' Ar' ltac:(lia) Dr' ltac:(left; reflexivity)) as (M1 & M2 & M3).
  split.
  { rewrite rows_rebalance. cbn [rows]. rewrite Rc, (cells_length l), without_here. reflexivity. }
  split.
  { rewrite cells_rebalance. cbn [cells]. rewrite Cc. apply Permutation_middle. }
  split; [exact M1|]. split; [exact M2|]. unfold refreshed in *. cbn [depth] in *. lia.
Qed.

(* ------------------------------------------------------------------------ *)
(* The machine under `opens`. *)

(* A call of a member whose contract is one of `twp`. *)
Lemma opens_called_twp : forall (Pl : platform) T b T' i args (m : tprog hrv) k K h Q (R : list mark -> tconfig -> Prop),
  kernel_table b T' i args = m TReturn -> twp Pl kernel_table m h Q ->
  (forall ns h' r, Q ns h' r -> opens Pl kernel_table T (lands k K h' r) (fun ms' => R (noting ns ++ ms'))) ->
  opens Pl kernel_table T (TRunning (TCall b T' i args k) K h) R.
Proof.
  intros Pl T b T' i args m k K h Q R Is W Next. eapply opens_called; [exact Is | apply twp_otwp; exact W |].
  intros ms h' r (ns & -> & HQ). exact (Next ns h' r HQ).
Qed.

(* The end of the node taken out: it owns nothing by then, and its cell is
   given back. *)
Lemma opens_delete_one : forall (Pl : platform) T a g kk v p hh k K h (R : list mark -> tconfig -> Prop),
  lookup a (memory (blocks h)) = Some (Cell g (node kk v Leaf Leaf p hh)) -> inert Pl kk -> inert Pl v ->
  opens Pl kernel_table T (TRunning k K (HStore (client h) (autos h)
      (State (drop a (memory (blocks h))) (next (blocks h))) (operation h) (asked h))) R ->
  opens Pl kernel_table T (TRunning (TDelete (owner a) k) K h) R.
Proof.
  intros Pl T a g kk v p hh k K h R La Ik Iv H. eapply opens_quiet; [|exact H].
  intros R0 H0. apply (delete_goal_holds Pl (Branch Leaf a kk v hh Leaf) p k K h R0).
  - cbn [nodes_in]. split; [exists g; exact La|]. split; exact I.
  - cbn [cells app]. constructor; [intros []|constructor].
  - cbn [rows app]. constructor; [split; assumption|constructor].
  - exact H0.
Qed.

(* Storage from which a cell has been given back. *)
Ltac looks ::= first
  [ eassumption
  | apply lookup_cons_eq
  | (rewrite lookup_cons_ne by lia; looks)
  | (rewrite lookup_put_other by lia; looks)
  | (rewrite lookup_drop_other by lia; looks)
  | (eapply lookup_put_same; looks) ].
Ltac touched ::= let c := fresh "c" in let Hc := fresh "Hc" in
  intros c Hc; cbn [In tops] in Hc; cbn [blocks memory];
  repeat first [rewrite lookup_put_other by lia | rewrite lookup_drop_other by lia]; reflexivity.
(* `walk` under `opens`. *)
Ltac omore1 := first
  [ eapply opens_quiet; [let R0 := fresh "R0" in let H0 := fresh "H0" in intros R0 H0; more1; exact H0 |]
  | eapply opens_onward; [let R0 := fresh "R0" in let H0 := fresh "H0" in intros R0 H0; more1; exact H0 |] ]; tidy.
Ltac owalk := repeat first
  [ omore1 | ogo1 | progress (cbv beta iota delta [owner VBool]) | progress (cbn [owner_of])
  | progress (cbn [Z.eqb negb Z.b2z]) ].
(* After a call that keeps everything but the storage, with the names given. *)
Ltac settles_as Kept Nx n1 M1 Le :=
  destruct (kept_stores _ _ Kept Nx) as (n1 & M1 & Le & ->); clear Kept Nx;
  cbn [client autos memory next blocks operation asked] in *; tidy.

(* ------------------------------------------------------------------------ *)
(* What remove leaves. It is the post of remove_goal but for two conjuncts:
   the names of the storage are those of B without the first cell named `a`
   (remove_goal: `lookup a (memory (blocks h')) = None`), and the tree has
   lost at most one level (remove_goal: it has not grown). *)
Definition removal (T : instance) (key : spot) (X : option value -> Prop) C A n B m op q cq gq cc pre post f p
    (t : tree) (ms : list mark) (h' : hstore) (x : ending hrv) : Prop :=
  memory (autos h') = A /\ n <= next (autos h') /\ operation h' = op /\ asked h' = q /\
  (i_order T = None -> client h' = C) /\ next (blocks h') = m /\
  match x with
  | Normal r => exists i found, descent key X t ms i found /\
      match found with
      | None => r = HVal (VBool false) /\ memory (blocks h') = B
      | Some a => r = HVal (VBool true) /\ exists t',
          lookup cq (memory (blocks h')) = Some (Cell gq (holder cc pre post f (owner_of t'))) /\
          nodes_in (memory (blocks h')) p t' /\
          rows t' = firstn i (rows t) ++ skipn (S i) (rows t) /\
          Permutation (a :: cells t') (cells t) /\ map fst (memory (blocks h')) = map fst (drop a B) /\
          touches (cq :: cells t) B (memory (blocks h')) /\
          heights_ok t' /\ avl_balanced (hshape t') /\ (depth t - 1 <= depth t' <= depth t)%Z
      end
  | Thrown e => refused key X t ms e /\ memory (blocks h') = B
  end.
(* The part of it that every way out shows alike. *)
Ltac ended := unfold removal; cbn [autos blocks memory next client operation asked];
  split; [reflexivity|]; split; [lia|]; split; [reflexivity|]; split; [reflexivity|].

Theorem remove_holds : forall (Pl : platform) batch T A n B m op q key (X : option value -> Prop) t C cq gq cc pre post f p,
  lookup cq B = Some (Cell gq (holder cc pre post f (owner_of t))) -> apart f pre ->
  nodes_in B p t -> NoDup (cq :: cells t) -> heights_ok t -> avl_balanced (hshape t) -> (depth t < 2 ^ 28)%Z ->
  (forall C', (i_order T = None -> C' = C) -> X (spot_fetch (HStore C' (State A n) (State B m) op q) key)) ->
  (i_order T = None -> exists c z,
     spot_fetch (HStore C (State A n) (State B m) op q) key = Some (VInt c z) /\
     is_seen key = false /\ kinded c t) ->
  Forall (fun row => inert Pl (fst row) /\ inert Pl (snd row)) (rows t) ->
  otwp Pl kernel_table T (code_119 batch T (kernel_ops batch T) (Slot (member (at_cell cq) f)) key)
    (HStore C (State A n) (State B m) op q)
    (removal T key X C A n B m op q cq gq cc pre post f p t).
Proof.
  (* The platform is not named E: the tactics of the corpus introduce that name. *)
  intros Pl batch T A n B m op q key X t.
  induction t as [|l IHl a kk v hh r IHr]; intros C cq gq cc pre post f p Lq Ap Nt ND Hs Av Dt HX Ord Ine k K.
  - (* An empty tree: no row. *)
    cbn [owner_of] in Lq. unfold code_119. begin. owalk. oreturns. ended.
    split; [intros _; reflexivity|]. split; [reflexivity|].
    exists 0, None. split; [apply DLeaf | split; reflexivity].
  - (* A node. *)
    pose proof Hs as Hs0. pose proof Av as Av0.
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
    destruct Hs as [HSl [HSr HSh]]. destruct Av as [AVl [AVr AVg]].
    cbn [rows] in Ine. apply Forall_app in Ine. destruct Ine as [Il Ine].
    apply Forall_cons_iff in Ine. destruct Ine as [[Ik Iv] Ir]. cbn [fst snd] in Ik, Iv.
    assert (Okl : i_order T = None -> exists c z,
      spot_fetch (HStore C (State A n) (State B m) op q) key = Some (VInt c z) /\
      is_seen key = false /\ kinded c l).
    { intros Hn. destruct (Ord Hn) as (c & z & Kc & Us & Kd). exists c, z. split; [exact Kc|]. split; [exact Us|].
      exact (proj1 (kinded_branch _ _ _ _ _ _ _ Kd)). }
    assert (Okr : i_order T = None -> exists c z,
      spot_fetch (HStore C (State A n) (State B m) op q) key = Some (VInt c z) /\
      is_seen key = false /\ kinded c r).
    { intros Hn. destruct (Ord Hn) as (c & z & Kc & Us & Kd). exists c, z. split; [exact Kc|]. split; [exact Us|].
      exact (proj2 (proj2 (kinded_branch _ _ _ _ _ _ _ Kd))). }
    cbn [owner_of] in Lq. unfold code_119. begin. owalk.
    (* Less{}(key, root->row.first). *)
    lazymatch goal with |- opens _ _ _ (TRunning (order _ (HLoc _) (HLoc ?b0) _) _ ?h0) _ =>
      assert (Fb : spot_fetch h0 b0 = Some kk) by fetches2 end.
    apply opens_compare.
    { intros Hn. destruct (Ord Hn) as (c & z & Kc & Us & Kd).
      destruct (kinded_branch _ _ _ _ _ _ _ Kd) as (_ & (zx & Ek) & _).
      exists c, z, zx. split; [exact Kc|]. split; [rewrite Fb, Ek; reflexivity|]. split; [exact Us | reflexivity]. }
    2: { (* The comparison throws. *)
      intros C2 e Hn. cbv beta iota delta [with_client]; cbn [client autos blocks operation asked].
      apply OHere. eexists _, (Thrown e). split; [reflexivity|]. ended.
      split; [intros Hn'; contradiction|]. split; [reflexivity|]. split; [apply RFirst | reflexivity]. }
    intros C2 answer HC2. rewrite Fb. cbn [client] in HC2.
    cbv beta iota delta [with_client]; cbn [client autos blocks operation asked].
    destruct answer; tidy.
    { (* The key is before the node's: the row is sought in the left subtree. *)
      owalk.
      eapply opens_called;
        [ apply enters_119
        | eapply (IHl C2 a ga s_node [(s_row, VPair kk v)] _ s_left (Some a));
          [ exact La | apply apart_left | exact Nl | exact NDl | exact HSl | exact AVl | lia
          | exact (fun C' Hc => HX C' (fun Hn => eq_trans (Hc Hn) (HC2 Hn)))
          | intros Hn; rewrite (HC2 Hn); exact (Okl Hn) | exact Il ]
        | intros ms [C3 [A3 n3] [M3 m3] op3 q3] en Post ].
      unfold removal in Post. cbn [autos blocks memory next client operation asked] in Post.
      destruct Post as (-> & Le3 & -> & -> & HC3 & -> & Post).
      destruct en as [rr|e].
      2: { (* A comparison below threw. *)
        destruct Post as (Rf & ->). tidy. apply OHere. eexists _, (Thrown e). split; [reflexivity|].
        rewrite ?app_nil_r. ended.
        split; [exact (fun Hn => eq_trans (HC3 Hn) (HC2 Hn))|]. split; [reflexivity|].
        split; [apply RLeft; [apply HX; same | exact Rf] | reflexivity]. }
      destruct Post as (i & fo & D & Post). destruct fo as [fx|].
      2: { (* No such row. *)
        destruct Post as (-> & ->). tidy. owalk. oreturns. rewrite ?app_nil_r. ended.
        split; [exact (fun Hn => eq_trans (HC3 Hn) (HC2 Hn))|]. split; [reflexivity|].
        exists i, None. split; [apply DLeft; [apply HX; same | exact D] | split; reflexivity]. }
      (* A row went: the node is rebalanced. *)
      destruct Post as (-> & l' & Lq3 & Nl3 & Rw3 & Pm3 & Sp3 & To3 & Hs3 & Av3 & Dp3).
      pose proof (descent_found _ _ _ _ _ _ D) as Fi.
      destruct (removed_left l a kk v hh r l' fx i Hs0 Av0 Hs3 Av3 Dp3 Fi Rw3 Pm3) as (F1 & F2 & F3 & F4 & F5).
      assert (NDm : NoDup (cq :: cells (Branch l' a kk v hh r))).
      { apply (nodup_drop2 cq fx). eapply Permutation_NoDup; [| exact ND].
        cbn [cells]. apply perm_skip. apply Permutation_sym. exact (Permutation_app_tail (a :: cells r) Pm3). }
      assert (Cl' : forall x, In x (cells l') -> In x (cells l))
        by (intros x I0; eapply Permutation_in; [exact Pm3 | right; exact I0]).
      tidy. owalk.
      eapply opens_called_twp;
        [ apply enters_113
        | eapply (rebalance_goal_holds Pl batch T _ cq gq cc pre post f p (Branch l' a kk v hh r)); cbn [blocks memory];
          [ rewrite To3; [exact Lq|];
            intros [E0|I0]; [exact (Dqa (eq_sym E0)) | apply Fq; cbn [cells]; apply in_or_app; left; exact I0]
          | exact Ap
          | cbn [nodes_in]; split; [exists ga; exact Lq3|]; split; [exact Nl3|];
            eapply nodes_in_frame; [| exact Nr]; intros x I0; rewrite To3; [reflexivity|];
            intros [E0|E0]; [subst; exact (Dar I0) | exact (Dlr _ E0 (or_intror I0))]
          | exact NDm
          | split; [lia | split; [apply heights_low; [exact Hs3 | lia] | apply heights_low; [exact HSr | lia]]] ]
        | intros ns h' r5 (-> & -> & Kept & Nx & Sp5 & To5 & Lq5 & N5) ].
      settles_as Kept Nx n5 M5 Le5. owalk. oreturns. rewrite ?app_nil_r. ended.
      split; [exact (fun Hn => eq_trans (HC3 Hn) (HC2 Hn))|]. split; [reflexivity|].
      exists i, (Some fx). split; [apply DLeft; [apply HX; same | exact D]|]. split; [reflexivity|].
      exists (hrebalance (Branch l' a kk v hh r)).
      split; [exact Lq5|]. split; [exact N5|]. split; [exact F1|]. split; [exact F2|].
      split; [rewrite Sp5; exact Sp3|]. split; [|split; [exact F3 | split; [exact F4 | exact F5]]].
      intros x Hx. etransitivity.
      - apply To5. intros [E0|I0]; [subst; apply Hx; left; reflexivity|]. apply Hx. right. cbn [cells] in I0 |- *.
        apply in_app_or in I0. apply in_or_app. destruct I0 as [I0|I0]; [left; exact (Cl' _ I0) | right; exact I0].
      - apply To3. intros [E0|I0]; [subst; apply Hx; right; cbn [cells]; apply in_or_app; right; left; reflexivity|].
        apply Hx. right. cbn [cells]. apply in_or_app. left. exact I0. }
    (* The key is not before the node's: Less{}(root->row.first, key). *)
    owalk.
    lazymatch goal with |- opens _ _ _ (TRunning (order _ (HLoc ?b0) (HLoc _) _) _ ?h0) _ =>
      assert (Fb2 : spot_fetch h0 b0 = Some kk) by fetches2 end.
    apply opens_compare.
    { intros Hn. destruct (Ord Hn) as (c & z & Kc & Us & Kd).
      destruct (kinded_branch _ _ _ _ _ _ _ Kd) as (_ & (zx & Ek) & _).
      exists c, zx, z. split; [rewrite Fb2, Ek; reflexivity|]. split; [rewrite (HC2 Hn); exact Kc|].
      split; [reflexivity | exact Us]. }
    2: { (* The comparison throws. *)
      intros C3 e Hn. cbv beta iota delta [with_client]; cbn [client autos blocks operation asked].
      apply OHere. eexists _, (Thrown e). split; [reflexivity|]. ended.
      split; [intros Hn'; contradiction|]. split; [reflexivity|].
      split; [apply RSecond; apply HX; same | reflexivity]. }
    intros C3 answer HC3. rewrite Fb2. cbn [client] in HC3.
    cbv beta iota delta [with_client]; cbn [client autos blocks operation asked].
    destruct answer; tidy.
    { (* The node's key is before the key: the row is sought in the right subtree. *)
      owalk.
      eapply opens_called;
        [ apply enters_119
        | eapply (IHr C3 a ga s_node [(s_row, VPair kk v); (s_left, owner_of l)] _ s_right (Some a));
          [ exact La | apply apart_right | exact Nr | exact NDr | exact HSr | exact AVr | lia
          | exact (fun C' Hc => HX C' (fun Hn => eq_trans (Hc Hn) (eq_trans (HC3 Hn) (HC2 Hn))))
          | intros Hn; rewrite (HC3 Hn), (HC2 Hn); exact (Okr Hn) | exact Ir ]
        | intros ms [C4 [A4 n4] [M4 m4] op4 q4] en Post ].
      unfold removal in Post. cbn [autos blocks memory next client operation asked] in Post.
      destruct Post as (-> & Le4 & -> & -> & HC4 & -> & Post).
      destruct en as [rr|e].
      2: { (* A comparison below threw. *)
        destruct Post as (Rf & ->). tidy. apply OHere. eexists _, (Thrown e). split; [reflexivity|].
        rewrite ?app_nil_r. ended.
        split; [exact (fun Hn => eq_trans (HC4 Hn) (eq_trans (HC3 Hn) (HC2 Hn)))|]. split; [reflexivity|].
        split; [apply RRight; [apply HX; same | apply HX; same | exact Rf] | reflexivity]. }
      destruct Post as (i & fo & D & Post). destruct fo as [fx|].
      2: { (* No such row. *)
        destruct Post as (-> & ->). tidy. owalk. oreturns. rewrite ?app_nil_r. ended.
        split; [exact (fun Hn => eq_trans (HC4 Hn) (eq_trans (HC3 Hn) (HC2 Hn)))|]. split; [reflexivity|].
        exists (S (List.length (cells l)) + i), None.
        split; [apply DRight; [apply HX; same | apply HX; same | exact D] | split; reflexivity]. }
      (* A row went: the node is rebalanced. *)
      destruct Post as (-> & r' & Lq4 & Nr4 & Rw4 & Pm4 & Sp4 & To4 & Hs4 & Av4 & Dp4).
      destruct (removed_right l a kk v hh r r' fx i Hs0 Av0 Hs4 Av4 Dp4 Rw4 Pm4) as (F1 & F2 & F3 & F4 & F5).
      assert (NDm : NoDup (cq :: cells (Branch l a kk v hh r'))).
      { apply (nodup_drop2 cq fx). eapply Permutation_NoDup; [| exact ND].
        cbn [cells]. apply perm_skip. apply Permutation_sym.
        eapply perm_trans; [apply Permutation_middle|]. apply Permutation_app_head.
        eapply perm_trans; [apply perm_swap|]. apply perm_skip. exact Pm4. }
      assert (Cr' : forall x, In x (cells r') -> In x (cells r))
        by (intros x I0; eapply Permutation_in; [exact Pm4 | right; exact I0]).
      tidy. owalk.
      eapply opens_called_twp;
        [ apply enters_113
        | eapply (rebalance_goal_holds Pl batch T _ cq gq cc pre post f p (Branch l a kk v hh r')); cbn [blocks memory];
          [ rewrite To4; [exact Lq|];
            intros [E0|I0]; [exact (Dqa (eq_sym E0)) | apply Fq; cbn [cells]; apply in_or_app; right; right; exact I0]
          | exact Ap
          | cbn [nodes_in]; split; [exists ga; exact Lq4|]; split; [|exact Nr4];
            eapply nodes_in_frame; [| exact Nl]; intros x I0; rewrite To4; [reflexivity|];
            intros [E0|E0]; [subst; exact (Dal I0) | exact (Dlr _ I0 (or_intror E0))]
          | exact NDm
          | split; [lia | split; [apply heights_low; [exact HSl | lia] | apply heights_low; [exact Hs4 | lia]]] ]
        | intros ns h' r5 (-> & -> & Kept & Nx & Sp5 & To5 & Lq5 & N5) ].
      settles_as Kept Nx n5 M5 Le5. owalk. oreturns. rewrite ?app_nil_r. ended.
      split; [exact (fun Hn => eq_trans (HC4 Hn) (eq_trans (HC3 Hn) (HC2 Hn)))|]. split; [reflexivity|].
      exists (S (List.length (cells l)) + i), (Some fx).
      split; [apply DRight; [apply HX; same | apply HX; same | exact D]|]. split; [reflexivity|].
      exists (hrebalance (Branch l a kk v hh r')).
      split; [exact Lq5|]. split; [exact N5|]. split; [exact F1|]. split; [exact F2|].
      split; [rewrite Sp5; exact Sp4|]. split; [|split; [exact F3 | split; [exact F4 | exact F5]]].
      intros x Hx. etransitivity.
      - apply To5. intros [E0|I0]; [subst; apply Hx; left; reflexivity|]. apply Hx. right. cbn [cells] in I0 |- *.
        apply in_app_or in I0. apply in_or_app.
        destruct I0 as [I0|[E0|I0]]; [left; exact I0 | right; left; exact E0 | right; right; exact (Cr' _ I0)].
      - apply To4. intros [E0|I0]; [subst; apply Hx; right; cbn [cells]; apply in_or_app; right; left; reflexivity|].
        apply Hx. right. cbn [cells]. apply in_or_app. right. right. exact I0. }
    (* Neither is before the other: the row is the node's. *)
    clear IHl IHr Okl Okr.
    destruct l as [|ll b kb vb hb lr]; destruct r as [|rl d kd vd hd rr].
    { (* No child: the owner is left empty. *)
      destruct (removed_first a kk v hh Leaf Hs0 Av0) as (F1 & F2 & F3 & F4 & F5).
      owalk.
      eapply (opens_delete_one Pl T a _ kk v p hh); [cbn [blocks memory]; looks | exact Ik | exact Iv |].
      cbn [client autos blocks memory next operation asked]. owalk.
      eapply opens_called_twp;
        [ apply enters_113
        | eapply (rebalance_goal_holds Pl batch T _ cq gq cc pre post f p Leaf); cbn [blocks memory];
          [ looks | exact Ap | exact I | constructor; [intros [] | constructor] | exact I ]
        | intros ns h' r5 (-> & -> & Kept & Nx & Sp5 & To5 & Lq5 & N5) ].
      settles_as Kept Nx n5 M5 Le5. owalk. oreturns. ended.
      split; [exact (fun Hn => eq_trans (HC3 Hn) (HC2 Hn))|]. split; [reflexivity|].
      exists (List.length (cells Leaf)), (Some a). split; [apply DHere; apply HX; same|]. split; [reflexivity|].
      exists (hrebalance Leaf).
      split; [exact Lq5|]. split; [exact N5|]. split; [exact F1|]. split; [exact F2|].
      split; [rewrite Sp5; apply drop_spine; rewrite !map_fst_put; reflexivity|].
      split; [|split; [exact F3 | split; [exact F4 | exact F5]]].
      intros x Hx. rewrite To5 by (intros [E0|[]]; apply Hx; left; exact E0).
      assert (Y1 : x <> cq) by (intros ->; apply Hx; left; reflexivity).
      assert (Y2 : x <> a) by (intros ->; apply Hx; right; left; reflexivity).
      repeat first [rewrite lookup_put_other by lia | rewrite lookup_drop_other by lia]. reflexivity. }
    { (* Only a right child: it takes the place. *)
      destruct (removed_first a kk v hh (Branch rl d kd vd hd rr) Hs0 Av0) as (F1 & F2 & F3 & F4 & F5).
      destruct Nr as [[gd Ld] [Nrl Nrr]].
      assert (NDn : held (NoDup (cq :: cells (Branch rl d kd vd hd rr)))) by exact (nodup_drop2 cq a _ ND).
      assert (Lo : low (Branch rl d kd vd hd rr)) by (apply heights_low; [exact HSr | lia]).
      nodup_split.
      assert (Dqd : cq <> d) by nd. assert (Dad : a <> d) by nd.
      owalk.
      eapply (opens_delete_one Pl T a _ kk v p hh); [cbn [blocks memory]; looks | exact Ik | exact Iv |].
      cbn [client autos blocks memory next operation asked]. owalk.
      eapply opens_called_twp;
        [ apply enters_113
        | eapply (rebalance_goal_holds Pl batch T _ cq gq cc pre post f p (Branch rl d kd vd hd rr)); cbn [blocks memory];
          [ looks | exact Ap | nodes [cq; a; d] | exact NDn | exact Lo ]
        | intros ns h' r5 (-> & -> & Kept & Nx & Sp5 & To5 & Lq5 & N5) ].
      settles_as Kept Nx n5 M5 Le5. owalk. oreturns. ended.
      split; [exact (fun Hn => eq_trans (HC3 Hn) (HC2 Hn))|]. split; [reflexivity|].
      exists (List.length (cells Leaf)), (Some a). split; [apply DHere; apply HX; same|]. split; [reflexivity|].
      exists (hrebalance (Branch rl d kd vd hd rr)).
      split; [exact Lq5|]. split; [exact N5|]. split; [exact F1|]. split; [exact F2|].
      split; [rewrite Sp5; apply drop_spine; rewrite !map_fst_put; reflexivity|].
      split; [|split; [exact F3 | split; [exact F4 | exact F5]]].
      intros x Hx.
      rewrite To5 by (intros [E0|I0]; apply Hx; [left; exact E0 | right; cbn [cells app]; right; exact I0]).
      assert (Y1 : x <> cq) by (intros ->; apply Hx; left; reflexivity).
      assert (Y2 : x <> a) by (intros ->; apply Hx; right; cbn [cells app]; left; reflexivity).
      assert (Y3 : x <> d)
        by (intros ->; apply Hx; right; cbn [cells app]; right; apply in_or_app; right; left; reflexivity).
      repeat first [rewrite lookup_put_other by lia | rewrite lookup_drop_other by lia]. reflexivity. }
    { (* Only a left child: it takes the place. *)
      destruct (removed_last (Branch ll b kb vb hb lr) a kk v hh Hs0 Av0) as (F1 & F2 & F3 & F4 & F5).
      destruct Nl as [[gb Lb] [Nll Nlr]].
      assert (NDn : held (NoDup (cq :: cells (Branch ll b kb vb hb lr)))).
      { unfold held. constructor; [intros I0; apply Fq; cbn [cells]; apply in_or_app; left; exact I0|].
        exact (nodup_tail _ _ NDl). }
      assert (Lo : low (Branch ll b kb vb hb lr)) by (apply heights_low; [exact HSl | lia]).
      nodup_split.
      assert (Dqb : cq <> b) by nd. assert (Dab : a <> b) by nd.
      owalk.
      eapply (opens_delete_one Pl T a _ kk v p hh); [cbn [blocks memory]; looks | exact Ik | exact Iv |].
      cbn [client autos blocks memory next operation asked]. owalk.
      eapply opens_called_twp;
        [ apply enters_113
        | eapply (rebalance_goal_holds Pl batch T _ cq gq cc pre post f p (Branch ll b kb vb hb lr)); cbn [blocks memory];
          [ looks | exact Ap | nodes [cq; a; b] | exact NDn | exact Lo ]
        | intros ns h' r5 (-> & -> & Kept & Nx & Sp5 & To5 & Lq5 & N5) ].
      settles_as Kept Nx n5 M5 Le5. owalk. oreturns. ended.
      split; [exact (fun Hn => eq_trans (HC3 Hn) (HC2 Hn))|]. split; [reflexivity|].
      exists (List.length (cells (Branch ll b kb vb hb lr))), (Some a). split; [apply DHere; apply HX; same|].
      split; [reflexivity|].
      exists (hrebalance (Branch ll b kb vb hb lr)).
      split; [exact Lq5|]. split; [exact N5|]. split; [exact F1|]. split; [exact F2|].
      split; [rewrite Sp5; apply drop_spine; rewrite !map_fst_put; reflexivity|].
      split; [|split; [exact F3 | split; [exact F4 | exact F5]]].
      intros x Hx.
      rewrite To5 by (intros [E0|I0]; apply Hx; [left; exact E0 | right; cbn [cells]; apply in_or_app; left; exact I0]).
      assert (Y1 : x <> cq) by (intros ->; apply Hx; left; reflexivity).
      assert (Y2 : x <> a) by (intros ->; apply Hx; right; cbn [cells]; apply in_or_app; right; left; reflexivity).
      assert (Y3 : x <> b)
        by (intros ->; apply Hx; right; cbn [cells]; apply in_or_app; left; apply in_or_app; right; left; reflexivity).
      repeat first [rewrite lookup_put_other by lia | rewrite lookup_drop_other by lia]. reflexivity. }
    (* Both children: the first node of the right subtree takes the place. *)
    remember (Branch rl d kd vd hd rr) as R eqn:ER. assert (Rn : R <> Leaf) by (rewrite ER; discriminate).
    destruct (hdetach_branch R Rn) as [c [ck [cv [hc [r' Ei]]]]].
    destruct (hdetach_parts _ _ _ _ _ _ Ei) as [Cc Rc].
    destruct (hdetach_avl _ _ _ _ _ _ HSr AVr Ei) as [HSr' [AVr' _]].
    pose proof (hdetach_depth _ _ _ _ _ _ HSr AVr Ei) as Dr'.
    pose proof (NativeKernelOrderedTableRemoveBoth.hdetach_height _ _ _ _ _ _ HSr Ei) as Hc.
    destruct (removed_both (Branch ll b kb vb hb lr) a kk v hh R c ck cv hc r' Hs0 Av0 Ei) as (F1 & F2 & F3 & F4 & F5).
    destruct Nl as [[gb Lb] [Nll Nlr]].
    assert (ND1 : NoDup (cq :: cells (Branch ll b kb vb hb lr) ++ a :: c :: cells r')) by (rewrite <- Cc; exact ND).
    assert (NDn : held (NoDup (cq :: cells (Branch (Branch ll b kb vb hb lr) c ck cv hc r'))))
      by exact (NoDup_remove_1 (cq :: cells (Branch ll b kb vb hb lr)) (c :: cells r') a ND1).
    assert (NDr' : held (NoDup (a :: cells R))) by exact NDr.
    assert (Lo : low (Branch (Branch ll b kb vb hb lr) c ck cv hc r')).
    { split; [lia|]. split; [apply heights_low; [exact HSl | lia] | apply heights_low; [exact HSr' | lia]]. }
    assert (Icr : In c (cells R)) by (rewrite Cc; left; reflexivity).
    assert (Sub : forall x, In x (cells r') -> In x (cells R)) by (intros x I0; rewrite Cc; right; exact I0).
    assert (Fq' : ~ In cq (a :: cells R))
      by (intros [E0|I0]; [exact (Dqa (eq_sym E0)) | apply Fq; cbn [cells]; apply in_or_app; right; right; exact I0]).
    assert (Fqr : ~ In cq (cells R)) by (intros I0; apply Fq'; right; exact I0).
    assert (InL : forall x, In x (cells (Branch ll b kb vb hb lr)) -> x <> cq /\ ~ In x (a :: cells R)).
    { intros x I0. split; [intros ->; apply Fq; cbn [cells]; apply in_or_app; left; exact I0 | exact (Dlr _ I0)]. }
    assert (Out : forall x, ~ In x (cq :: cells (Branch (Branch ll b kb vb hb lr) a kk v hh R)) ->
      x <> cq /\ x <> a /\ x <> b /\ x <> c /\ ~ In x (cells r') /\ ~ In x (a :: cells R) /\
      ~ In x (cq :: cells (Branch (Branch ll b kb vb hb lr) c ck cv hc r'))).
    { intros x Hx.
      assert (Ya : ~ In x (a :: cells R)) by (intros I0; apply Hx; right; cbn [cells]; apply in_or_app; right; exact I0).
      split; [intros ->; apply Hx; left; reflexivity|].
      split; [intros ->; apply Ya; left; reflexivity|].
      split; [intros ->; apply Hx; right; cbn [cells]; apply in_or_app; left; apply in_or_app; right; left; reflexivity|].
      split; [intros ->; apply Ya; right; exact Icr|].
      split; [intros I0; apply Ya; right; exact (Sub _ I0)|].
      split; [exact Ya|].
      intros [E0|I0]; [apply Hx; left; exact E0|]. cbn [cells] in I0. apply in_app_or in I0.
      destruct I0 as [I0|[E0|I0]].
      - apply Hx. right. cbn [cells]. apply in_or_app. left. exact I0.
      - apply Ya. right. rewrite <- E0. exact Icr.
      - apply Ya. right. exact (Sub _ I0). }
    clear ND NDl NDr.
    destruct r' as [|r1 e ke ve he r2].
    { (* Nothing is left of the right subtree. *)
      nodup_split.
      assert (Dqb : cq <> b) by nd. assert (Dqc : cq <> c) by nd. assert (Dab : a <> b) by nd.
      assert (Dac : a <> c) by nd. assert (Dbc : b <> c) by nd.
      rewrite ER in La. owalk.
      eapply opens_called_twp;
        [ apply enters_118
        | eapply (detach_goal_holds Pl batch T _ a ga s_node
                    [(s_row, VPair kk v); (s_left, owner_of (Branch ll b kb vb hb lr))] _ s_right (Some a) R);
          cbn [blocks memory];
          [ rewrite ER; rewrite lookup_put_other by lia; exact La
          | apply apart_right | apply nodes_in_put; [exact Nr | exact Fqr]
          | exact NDr' | exact HSr | exact AVr | lia | exact Rn ]
        | intros ns h' x (-> & Kept & Nx & Sp3 & To3 & Post) ].
      rewrite Ei in Post. destruct Post as (-> & La3 & Nr3 & gc & pc & Lc3).
      settles_as Kept Nx n3 M3 Le3.
      assert (FL : forall x, In x (cells (Branch ll b kb vb hb lr)) -> lookup x M3 = lookup x B).
      { intros x I0. destruct (InL x I0) as [Y1 Y2]. rewrite To3 by exact Y2. apply lookup_put_other. exact Y1. }
      assert (Lq3 : lookup cq M3 = Some (Cell gq (holder cc pre post f (VUniq None)))).
      { rewrite To3 by exact Fq'. eapply lookup_put_same. exact Lq. }
      assert (Lb3 : lookup b M3 = Some (Cell gb (node kb vb ll lr (Some a) hb))).
      { rewrite FL; [exact Lb|]. cbn [cells]. apply in_or_app. right. left. reflexivity. }
      assert (Nll3 : nodes_in M3 (Some b) ll).
      { eapply nodes_in_frame; [| exact Nll]. intros x I0. apply FL. cbn [cells]. apply in_or_app. left. exact I0. }
      assert (Nlr3 : nodes_in M3 (Some b) lr).
      { eapply nodes_in_frame; [| exact Nlr]. intros x I0. apply FL. cbn [cells]. apply in_or_app. right. right. exact I0. }
      clear FL Nll Nlr Lb La Lq Nr.
      owalk.
      eapply (opens_delete_one Pl T a _ kk v p hh); [cbn [blocks memory]; looks | exact Ik | exact Iv |].
      cbn [client autos blocks memory next operation asked]. owalk.
      eapply opens_called_twp;
        [ apply enters_113
        | eapply (rebalance_goal_holds Pl batch T _ cq gq cc pre post f p
                    (Branch (Branch ll b kb vb hb lr) c ck cv hc Leaf)); cbn [blocks memory];
          [ looks | exact Ap | nodes [cq; a; c; b] | exact NDn | exact Lo ]
        | intros ns h' r5 (-> & -> & Kept & Nx & Sp5 & To5 & Lq5 & N5) ].
      settles_as Kept Nx n5 M5 Le5. owalk. oreturns. ended.
      split; [exact (fun Hn => eq_trans (HC3 Hn) (HC2 Hn))|]. split; [reflexivity|].
      exists (List.length (cells (Branch ll b kb vb hb lr))), (Some a). split; [apply DHere; apply HX; same|].
      split; [reflexivity|].
      exists (hrebalance (Branch (Branch ll b kb vb hb lr) c ck cv hc Leaf)).
      split; [exact Lq5|]. split; [exact N5|]. split; [exact F1|]. split; [exact F2|].
      split; [rewrite Sp5; apply drop_spine; rewrite !map_fst_put, Sp3, map_fst_put; reflexivity|].
      split; [|split; [exact F3 | split; [exact F4 | exact F5]]].
      intros x Hx. destruct (Out x Hx) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7).
      rewrite To5 by exact Y7.
      repeat first [rewrite lookup_put_other by lia | rewrite lookup_drop_other by lia].
      rewrite To3 by exact Y6. apply lookup_put_other. exact Y1. }
    (* Something is left of the right subtree: its parent is the new node. *)
    nodup_split.
    assert (Dqb : cq <> b) by nd. assert (Dqc : cq <> c) by nd. assert (Dab : a <> b) by nd.
    assert (Dac : a <> c) by nd. assert (Dbc : b <> c) by nd.
    assert (Dqe : cq <> e) by nd. assert (Dae : a <> e) by nd. assert (Dbe : b <> e) by nd.
    assert (Dce : c <> e) by nd.
    rewrite ER in La. owalk.
    eapply opens_called_twp;
      [ apply enters_118
      | eapply (detach_goal_holds Pl batch T _ a ga s_node
                  [(s_row, VPair kk v); (s_left, owner_of (Branch ll b kb vb hb lr))] _ s_right (Some a) R);
        cbn [blocks memory];
        [ rewrite ER; rewrite lookup_put_other by lia; exact La
        | apply apart_right | apply nodes_in_put; [exact Nr | exact Fqr]
        | exact NDr' | exact HSr | exact AVr | lia | exact Rn ]
      | intros ns h' x (-> & Kept & Nx & Sp3 & To3 & Post) ].
    rewrite Ei in Post. destruct Post as (-> & La3 & Nr3 & gc & pc & Lc3).
    settles_as Kept Nx n3 M3 Le3.
    destruct Nr3 as [[ge Lx3] [Nr1 Nr2]].
    assert (FL : forall x, In x (cells (Branch ll b kb vb hb lr)) -> lookup x M3 = lookup x B).
    { intros x I0. destruct (InL x I0) as [Y1 Y2]. rewrite To3 by exact Y2. apply lookup_put_other. exact Y1. }
    assert (Lq3 : lookup cq M3 = Some (Cell gq (holder cc pre post f (VUniq None)))).
    { rewrite To3 by exact Fq'. eapply lookup_put_same. exact Lq. }
    assert (Lb3 : lookup b M3 = Some (Cell gb (node kb vb ll lr (Some a) hb))).
    { rewrite FL; [exact Lb|]. cbn [cells]. apply in_or_app. right. left. reflexivity. }
    assert (Nll3 : nodes_in M3 (Some b) ll).
    { eapply nodes_in_frame; [| exact Nll]. intros x I0. apply FL. cbn [cells]. apply in_or_app. left. exact I0. }
    assert (Nlr3 : nodes_in M3 (Some b) lr).
    { eapply nodes_in_frame; [| exact Nlr]. intros x I0. apply FL. cbn [cells]. apply in_or_app. right. right. exact I0. }
    clear FL Nll Nlr Lb La Lq Nr.
    owalk.
    eapply (opens_delete_one Pl T a _ kk v p hh); [cbn [blocks memory]; looks | exact Ik | exact Iv |].
    cbn [client autos blocks memory next operation asked]. owalk.
    eapply opens_called_twp;
      [ apply enters_113
      | eapply (rebalance_goal_holds Pl batch T _ cq gq cc pre post f p
                  (Branch (Branch ll b kb vb hb lr) c ck cv hc (Branch r1 e ke ve he r2))); cbn [blocks memory];
        [ looks | exact Ap | nodes [cq; a; c; b; e] | exact NDn | exact Lo ]
      | intros ns h' r5 (-> & -> & Kept & Nx & Sp5 & To5 & Lq5 & N5) ].
    settles_as Kept Nx n5 M5 Le5. owalk. oreturns. ended.
    split; [exact (fun Hn => eq_trans (HC3 Hn) (HC2 Hn))|]. split; [reflexivity|].
    exists (List.length (cells (Branch ll b kb vb hb lr))), (Some a). split; [apply DHere; apply HX; same|].
    split; [reflexivity|].
    exists (hrebalance (Branch (Branch ll b kb vb hb lr) c ck cv hc (Branch r1 e ke ve he r2))).
    split; [exact Lq5|]. split; [exact N5|]. split; [exact F1|]. split; [exact F2|].
    split; [rewrite Sp5; apply drop_spine; rewrite !map_fst_put, Sp3, map_fst_put; reflexivity|].
    split; [|split; [exact F3 | split; [exact F4 | exact F5]]].
    intros x Hx. destruct (Out x Hx) as (Y1 & Y2 & Y3 & Y4 & Y5 & Y6 & Y7).
    rewrite To5 by exact Y7.
    assert (Y8 : x <> e) by (intros ->; apply Y5; cbn [cells]; apply in_or_app; right; left; reflexivity).
    repeat first [rewrite lookup_put_other by lia | rewrite lookup_drop_other by lia].
    rewrite To3 by exact Y6. apply lookup_put_other. exact Y1.
Qed.

(* ------------------------------------------------------------------------ *)
(* The goal. The node taken out is gone from the storage, whose names are
   apart. *)
Theorem remove_goal_holds : remove_goal.
Proof.
  intros Pl batch T C A n B m op q cq gq cc pre post f p t key X Un Lq Ap Nt ND Hs Av Dt _ HX Ord Ine.
  eapply otwp_mono;
    [exact (remove_holds Pl batch T A n B m op q key X t C cq gq cc pre post f p Lq Ap Nt ND Hs Av Dt HX Ord Ine)|].
  intros ms h' x (H1 & H2 & H3 & H4 & H5 & H6 & H7).
  split; [exact H1|]. split; [exact H2|]. split; [exact H3|]. split; [exact H4|]. split; [exact H5|].
  split; [exact H6|].
  destruct x as [r|e]; [|exact H7].
  destruct H7 as (i & fo & D & H7). exists i, fo. split; [exact D|].
  destruct fo as [a|]; [|exact H7].
  destruct H7 as (Er & t' & G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9).
  split; [exact Er|]. exists t'.
  split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|].
  split; [exact (spine_gone _ _ _ Un G5)|]. split; [exact G6|]. split; [exact G7|]. split; [exact G8|]. lia.
Qed.
