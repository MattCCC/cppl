(* Global balance and height-change invariants for the actual recursive
   insertion, successor detachment, removal and update algorithms. Local
   rotations alone do not suffice to justify bounded recursion. *)
From Stdlib Require Import List Bool Arith Lia.
From CppL Require Import NativeOrderedTable.
Import ListNotations.
Local Open Scope nat_scope.

Lemma height_gap_self : forall A (t : ordered_tree A), height_gap t t 1.
Proof. intros. unfold height_gap. lia. Qed.
Lemma balanced_tree_unchanged : forall A (t : ordered_tree A),
  avl_balanced t -> tree_rebalance t = t.
Proof. intros A [|l x r] W; [reflexivity|]. apply balanced_node_not_rotated. exact (proj2 (proj2 W)). Qed.

(* One child changes height by at most one. If a rotation is needed, the
   new maximum child height cannot be less than the old maximum. Otherwise
   the result is the unrotated node. Both cases bound the height change. *)
Theorem rebalance_after_single_change : forall A (l r l' r' : ordered_tree A) x y,
  avl_balanced l' -> avl_balanced r' -> height_gap l r 1 ->
  height_gap l l' 1 -> height_gap r r' 1 ->
  (tree_height l = tree_height l' \/ tree_height r = tree_height r') ->
  avl_balanced (tree_rebalance (OTNode l' y r')) /\
  height_gap (OTNode l x r) (tree_rebalance (OTNode l' y r')) 1.
Proof.
  intros A l r l' r' x y L R Old DL DR Same.
  unfold height_gap in Old,DL,DR.
  assert (Gap : height_gap l' r' 2).
  { unfold height_gap. destruct Same as [S|S]; lia. }
  destruct (rebalance_local_avl A l' r' y L R Gap) as [Balanced [Low High]].
  split; [exact Balanced|]. unfold height_gap. cbn [tree_height].
  pose proof (Nat.le_max_l (tree_height l) (tree_height r)) as OL.
  pose proof (Nat.le_max_r (tree_height l) (tree_height r)) as OR.
  pose proof (Nat.le_max_l (tree_height l') (tree_height r')) as NL.
  pose proof (Nat.le_max_r (tree_height l') (tree_height r')) as NR.
  assert (Up : Nat.max (tree_height l') (tree_height r') <= S (Nat.max (tree_height l) (tree_height r))).
  { apply Nat.max_lub; lia. }
  split; [|lia].
  destruct (Nat.le_gt_cases (tree_height l') (S (tree_height r'))) as [NoL|HeavyL];
  destruct (Nat.le_gt_cases (tree_height r') (S (tree_height l'))) as [NoR|HeavyR].
  - rewrite balanced_node_not_rotated by (unfold height_gap; lia). cbn [tree_height].
    assert (Down : Nat.max (tree_height l) (tree_height r) <= S (Nat.max (tree_height l') (tree_height r'))).
    { apply Nat.max_lub; lia. } lia.
  - assert (Down : Nat.max (tree_height l) (tree_height r) <= Nat.max (tree_height l') (tree_height r')).
    { apply Nat.max_lub; destruct Same as [S|S]; lia. } lia.
  - assert (Down : Nat.max (tree_height l) (tree_height r) <= Nat.max (tree_height l') (tree_height r')).
    { apply Nat.max_lub; destruct Same as [S|S]; lia. } lia.
  - lia.
Qed.
Lemma drop_empty_left_height : forall A (r : ordered_tree A) x,
  height_gap (OTNode OTEmpty x r) r 1.
Proof. intros. unfold height_gap. cbn [tree_height]. try rewrite Nat.max_0_l. lia. Qed.
Lemma drop_empty_right_height : forall A (l : ordered_tree A) x,
  height_gap (OTNode l x OTEmpty) l 1.
Proof. intros. unfold height_gap. cbn [tree_height]. try rewrite Nat.max_0_r. lia. Qed.

Section Balance.
Context {K V : Type}.
Variable cmp : K -> K -> comparison.
Theorem tree_insert_avl : forall k v (t : ordered_tree (K*V)),
  avl_balanced t -> avl_balanced (fst (@tree_insert K V cmp k v t)) /\
  height_gap t (fst (@tree_insert K V cmp k v t)) 1.
Proof.
  intros k v t. induction t as [|l IHl [q u] r IHr]; intro W.
  - cbn [tree_insert fst avl_balanced]. unfold height_gap. cbn [tree_height Nat.max]. repeat split; try exact I; lia.
  - destruct W as [L [R G]]. cbn [tree_insert]. destruct (cmp k q).
    + cbn [fst]. split; [exact (conj L (conj R G))|apply height_gap_self].
    + pose proof (IHl L) as H. destruct (@tree_insert K V cmp k v l) as [l' added] eqn:E.
      try rewrite E in H. cbn [fst] in H. destruct H as [B D]. destruct added; cbn [fst].
      * eapply rebalance_after_single_change; [exact B|exact R|exact G|exact D|apply height_gap_self|right; reflexivity].
      * split; [exact (conj L (conj R G))|apply height_gap_self].
    + pose proof (IHr R) as H. destruct (@tree_insert K V cmp k v r) as [r' added] eqn:E.
      try rewrite E in H. cbn [fst] in H. destruct H as [B D]. destruct added; cbn [fst].
      * eapply rebalance_after_single_change; [exact L|exact B|exact G|apply height_gap_self|exact D|left; reflexivity].
      * split; [exact (conj L (conj R G))|apply height_gap_self].
Qed.
Theorem tree_detach_avl : forall (t : ordered_tree (K*V)) row rest,
  avl_balanced t -> @tree_detach_first K V t = Some (row,rest) ->
  avl_balanced rest /\ height_gap t rest 1.
Proof.
  induction t as [|l IH x r _]; intros row rest W E; [discriminate|].
  destruct W as [L [R G]]. destruct l as [|ll a lr].
  - cbn [tree_detach_first] in E. inversion E; subst. split; [exact R|apply drop_empty_left_height].
  - change ((match @tree_detach_first K V (OTNode ll a lr) with
      | Some (old,tail) => Some (old,tree_rebalance (OTNode tail x r)) | None => None end) = Some (row,rest)) in E.
    destruct (@tree_detach_first K V (OTNode ll a lr)) as [[old tail]|] eqn:F; [|discriminate].
    assert (H : avl_balanced tail /\ height_gap (OTNode ll a lr) tail 1).
    { apply (IH old tail L). first [exact F|reflexivity]. }
    destruct H as [B D]. inversion E; subst old rest.
    eapply rebalance_after_single_change; [exact B|exact R|exact G|exact D|apply height_gap_self|right; reflexivity].
Qed.
Theorem tree_remove_avl : forall k (t : ordered_tree (K*V)),
  avl_balanced t -> avl_balanced (fst (@tree_remove K V cmp k t)) /\
  height_gap t (fst (@tree_remove K V cmp k t)) 1.
Proof.
  intros k t. induction t as [|l IHl [q u] r IHr]; intro W.
  - split; [exact I|apply height_gap_self].
  - destruct W as [L [R G]]. cbn [tree_remove]. destruct (cmp k q).
    + destruct l as [|ll a lr], r as [|rl b rr]; cbn [fst].
      * split; [exact I|apply drop_empty_left_height].
      * rewrite balanced_tree_unchanged by exact R. split; [exact R|apply drop_empty_left_height].
      * rewrite balanced_tree_unchanged by exact L. split; [exact L|apply drop_empty_right_height].
      * change (avl_balanced (fst (match @tree_detach_first K V (OTNode rl b rr) with
          | Some (row,tail) => (tree_rebalance (OTNode (OTNode ll a lr) row tail),true)
          | None => (OTNode (OTNode ll a lr) (q,u) (OTNode rl b rr),false) end)) /\
          height_gap (OTNode (OTNode ll a lr) (q,u) (OTNode rl b rr))
          (fst (match @tree_detach_first K V (OTNode rl b rr) with
          | Some (row,tail) => (tree_rebalance (OTNode (OTNode ll a lr) row tail),true)
          | None => (OTNode (OTNode ll a lr) (q,u) (OTNode rl b rr),false) end)) 1).
        destruct (@tree_detach_first K V (OTNode rl b rr)) as [[row tail]|] eqn:E; cbn [fst].
        -- destruct (tree_detach_avl _ _ _ R E) as [B D].
           eapply rebalance_after_single_change; [exact L|exact B|exact G|apply height_gap_self|exact D|left; reflexivity].
        -- split; [exact (conj L (conj R G))|apply height_gap_self].
    + pose proof (IHl L) as H. destruct (@tree_remove K V cmp k l) as [l' removed] eqn:E.
      try rewrite E in H. cbn [fst] in H. destruct H as [B D]. destruct removed; cbn [fst].
      * eapply rebalance_after_single_change; [exact B|exact R|exact G|exact D|apply height_gap_self|right; reflexivity].
      * split; [exact (conj L (conj R G))|apply height_gap_self].
    + pose proof (IHr R) as H. destruct (@tree_remove K V cmp k r) as [r' removed] eqn:E.
      try rewrite E in H. cbn [fst] in H. destruct H as [B D]. destruct removed; cbn [fst].
      * eapply rebalance_after_single_change; [exact L|exact B|exact G|apply height_gap_self|exact D|left; reflexivity].
      * split; [exact (conj L (conj R G))|apply height_gap_self].
Qed.
Theorem tree_write_avl : forall k v (t : ordered_tree (K*V)),
  avl_balanced t -> avl_balanced (@tree_write K V cmp k v t) /\ height_gap t (@tree_write K V cmp k v t) 1.
Proof.
  intros k v t. induction t as [|l IHl [q u] r IHr]; intro W.
  - cbn [tree_write avl_balanced]. unfold height_gap. cbn [tree_height Nat.max]. repeat split; try exact I; lia.
  - destruct W as [L [R G]]. cbn [tree_write]. destruct (cmp k q).
    + split; [exact (conj L (conj R G))|unfold height_gap; cbn [tree_height]; lia].
    + destruct (IHl L) as [B D].
      eapply rebalance_after_single_change; [exact B|exact R|exact G|exact D|apply height_gap_self|right; reflexivity].
    + destruct (IHr R) as [B D].
      eapply rebalance_after_single_change; [exact L|exact B|exact G|apply height_gap_self|exact D|left; reflexivity].
Qed.
Theorem tree_action_avl : forall a (t : ordered_tree (K*V)),
  avl_balanced t -> avl_balanced (@tree_action_run K V cmp a t).
Proof.
  intros [k|k v|k v|k] t W; cbn [tree_action_run];
    [exact W|exact (proj1 (tree_insert_avl _ _ _ W))|exact (proj1 (tree_write_avl _ _ _ W))|exact (proj1 (tree_remove_avl _ _ W))].
Qed.
Theorem tree_trace_avl : forall actions (t : ordered_tree (K*V)),
  avl_balanced t -> avl_balanced (fold_left (fun t a => @tree_action_run K V cmp a t) actions t).
Proof. induction actions as [|a rest IH]; intros t W; cbn [fold_left]; [exact W|apply IH, tree_action_avl, W]. Qed.
End Balance.

(* An AVL of height at least 2*n must contain at least 2^n-1 nodes.
   This is independent of payload values and avoids relying on test heights
   for the logarithmic recursion/height-field bound. *)
Theorem avl_exponential_lower_bound : forall A n (t : ordered_tree A),
  avl_balanced t -> 2*n <= tree_height t -> 2^n <= S (length (tree_rows t)).
Proof.
  intros A n. induction n as [|n IH]; intros t B H; [simpl; lia|].
  destruct t as [|l x r]; [cbn [tree_height] in H; lia|].
  destruct B as [L [R G]]. unfold height_gap in G. cbn [tree_height] in H.
  assert (Both : 2*n <= tree_height l /\ 2*n <= tree_height r).
  { destruct (Nat.le_gt_cases (tree_height l) (tree_height r)) as [C|C].
    - rewrite Nat.max_r in H by exact C. lia.
    - rewrite Nat.max_l in H by lia. lia. }
  destruct Both as [HL HR]. pose proof (IH l L HL) as SL. pose proof (IH r R HR) as SR.
  cbn [tree_rows]. rewrite app_length. cbn [length]. change (2 * 2^n <= S (length (tree_rows l) + S (length (tree_rows r)))). lia.
Qed.
Theorem avl_height_bounded : forall A n (t : ordered_tree A),
  avl_balanced t -> S (length (tree_rows t)) < 2^n -> tree_height t < 2*n.
Proof.
  intros A n t B C. destruct (Nat.le_gt_cases (2*n) (tree_height t)) as [H|H]; [|exact H].
  pose proof (avl_exponential_lower_bound A n t B H). lia.
Qed.
