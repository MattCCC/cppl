(* The node tree as an AVL tree: insertion with recorded heights and rebalancing, as the source does it. *)
From Stdlib Require Import ZArith List String Bool Arith Lia Sorting Permutation.
From CppL Require Import NativeOrderedTable NativeOrderedBalance.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelFrameBuffer NativeKernelOrderedTable NativeKernelOrderedTableRotate NativeKernelOrderedTableRotateRight NativeKernelOrderedTableBalance.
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

(* The node tree as an AVL tree of rows, without cells or recorded heights. *)
Fixpoint shape (t : tree) : ordered_tree (value * value) :=
  match t with Leaf => OTEmpty | Branch l _ k v _ r => OTNode (shape l) (k, v) (shape r) end.
(* Every recorded height is the height of its subtree. *)
Fixpoint heights_ok (t : tree) : Prop :=
  match t with Leaf => True | Branch l _ _ _ h r => heights_ok l /\ heights_ok r /\ h = refreshed l r end.
Definition cmp_of (ltb : value -> value -> bool) (x y : value) : comparison :=
  if ltb x y then Lt else if ltb y x then Gt else Eq.

Lemma cmp_lt : forall ltb x y, ltb x y = true -> cmp_of ltb x y = Lt.
Proof. intros. unfold cmp_of. rewrite H. reflexivity. Qed.
Lemma cmp_gt : forall ltb x y, ltb x y = false -> ltb y x = true -> cmp_of ltb x y = Gt.
Proof. intros. unfold cmp_of. rewrite H, H0. reflexivity. Qed.
Lemma cmp_same : forall ltb x y, ltb x y = false -> ltb y x = false -> cmp_of ltb x y = Eq.
Proof. intros. unfold cmp_of. rewrite H, H0. reflexivity. Qed.
Lemma rows_shape : forall t, tree_rows (shape t) = rows t.
Proof. induction t as [|l IHl a k v h r IHr]; [reflexivity|]. cbn. rewrite IHl, IHr. reflexivity. Qed.
Lemma depth_height : forall t, heights_ok t -> depth t = Z.of_nat (tree_height (shape t)).
Proof.
  induction t as [|l IHl a k v h r IHr]; intros H; [reflexivity|].
  destruct H as [Hl [Hr ->]]. rewrite depth_branch. unfold refreshed. rewrite (IHl Hl), (IHr Hr).
  cbn [shape tree_height]. lia.
Qed.
Lemma shape_rotate_left : forall t, shape (hrotate_left t) = tree_rotate_left (shape t).
Proof. intros [|A x kx vx hx [|B y ky vy hy C]]; reflexivity. Qed.
Lemma shape_rotate_right : forall t, shape (hrotate_right t) = tree_rotate_right (shape t).
Proof. intros [|[|A x kx vx hx B] y ky vy hy C]; reflexivity. Qed.
Lemma heights_rotate_left : forall t, heights_ok t -> heights_ok (hrotate_left t).
Proof.
  intros [|A x kx vx hx [|B y ky vy hy C]] H; try exact H.
  destruct H as [HA [[HB [HC _]] _]]. cbn [hrotate_left heights_ok]. repeat split; assumption.
Qed.
Lemma heights_rotate_right : forall t, heights_ok t -> heights_ok (hrotate_right t).
Proof.
  intros [|[|A x kx vx hx B] y ky vy hy C] H; try exact H.
  destruct H as [[HA [HB _]] [HC _]]. cbn [hrotate_right heights_ok]. repeat split; assumption.
Qed.
Lemma heights_turn_right : forall l a k v h r, heights_ok l -> heights_ok r -> l <> Leaf ->
  heights_ok (hrotate_right (Branch l a k v h r)).
Proof.
  intros [|A x kx vx hx B] a k v h r Hl Hr N; [contradiction|]. destruct Hl as [HA [HB _]].
  cbn [hrotate_right heights_ok]. repeat split; assumption.
Qed.
Lemma heights_turn_left : forall l a k v h r, heights_ok l -> heights_ok r -> r <> Leaf ->
  heights_ok (hrotate_left (Branch l a k v h r)).
Proof.
  intros l a k v h [|B y ky vy hy C] Hl Hr N; [contradiction|]. destruct Hr as [HB [HC _]].
  cbn [hrotate_left heights_ok]. repeat split; assumption.
Qed.
Lemma rotate_left_branch : forall t, t <> Leaf -> hrotate_left t <> Leaf.
Proof. intros [|A x kx vx hx [|B y ky vy hy C]] N; [contradiction | cbn; discriminate | cbn; discriminate]. Qed.
Lemma rotate_right_branch : forall t, t <> Leaf -> hrotate_right t <> Leaf.
Proof. intros [|[|A x kx vx hx B] y ky vy hy C] N; [contradiction | cbn; discriminate | cbn; discriminate]. Qed.
Lemma gap_left : forall a b : nat, (1 <? Z.of_nat a - Z.of_nat b)%Z = (S b <? a).
Proof. intros. destruct (Z.ltb_spec 1 (Z.of_nat a - Z.of_nat b)), (Nat.ltb_spec (S b) a); lia. Qed.
Lemma gap_right : forall a b : nat, (Z.of_nat a - Z.of_nat b <? -1)%Z = (S a <? b).
Proof. intros. destruct (Z.ltb_spec (Z.of_nat a - Z.of_nat b) (-1)), (Nat.ltb_spec (S a) b); lia. Qed.
Lemma lean_left : forall a b : nat, (Z.of_nat a - Z.of_nat b <? 0)%Z = (a <? b).
Proof. intros. destruct (Z.ltb_spec (Z.of_nat a - Z.of_nat b) 0), (Nat.ltb_spec a b); lia. Qed.
Lemma lean_right : forall a b : nat, (0 <? Z.of_nat a - Z.of_nat b)%Z = (b <? a).
Proof. intros. destruct (Z.ltb_spec 0 (Z.of_nat a - Z.of_nat b)), (Nat.ltb_spec b a); lia. Qed.

(* rebalance on the node tree is tree_rebalance on its rows, and leaves every height recorded right. *)
Lemma shape_rebalance : forall l a k v h r, heights_ok l -> heights_ok r ->
  shape (hrebalance (Branch l a k v h r)) = tree_rebalance (OTNode (shape l) (k, v) (shape r)).
Proof.
  intros l a k v h r Hl Hr. unfold hrebalance. cbn [tree_rebalance].
  rewrite (depth_height l Hl), (depth_height r Hr), gap_left, gap_right.
  destruct (S (tree_height (shape r)) <? tree_height (shape l)).
  - rewrite shape_rotate_right. cbn [shape]. do 2 f_equal.
    destruct l as [|ll x kx vx hx lr]; [reflexivity|]. destruct Hl as [Hll [Hlr _]].
    cbn [shape right_taller]. rewrite (depth_height ll Hll), (depth_height lr Hlr), lean_left.
    destruct (tree_height (shape ll) <? tree_height (shape lr)); [apply shape_rotate_left | reflexivity].
  - destruct (S (tree_height (shape l)) <? tree_height (shape r)); [|reflexivity].
    rewrite shape_rotate_left. cbn [shape]. do 3 f_equal.
    destruct r as [|rl y ky vy hy rr]; [reflexivity|]. destruct Hr as [Hrl [Hrr _]].
    cbn [shape left_taller]. rewrite (depth_height rl Hrl), (depth_height rr Hrr), lean_right.
    destruct (tree_height (shape rr) <? tree_height (shape rl)); [apply shape_rotate_right | reflexivity].
Qed.
Lemma heights_rebalance : forall l a k v h r, heights_ok l -> heights_ok r -> heights_ok (hrebalance (Branch l a k v h r)).
Proof.
  intros l a k v h r Hl Hr. pose proof (depth_height l Hl) as El. pose proof (depth_height r Hr) as Er.
  unfold hrebalance. destruct (1 <? depth l - depth r)%Z eqn:C1.
  - apply heights_turn_right; [| exact Hr |].
    + destruct l as [|ll x kx vx hx lr]; [exact I|].
      destruct (depth ll - depth lr <? 0)%Z; [apply heights_rotate_left|]; exact Hl.
    + destruct l as [|ll x kx vx hx lr]; [rewrite depth_leaf in C1; apply Z.ltb_lt in C1; lia|].
      destruct (depth ll - depth lr <? 0)%Z; [apply rotate_left_branch|]; discriminate.
  - destruct (depth l - depth r <? -1)%Z eqn:C2.
    + apply heights_turn_left; [exact Hl | |].
      * destruct r as [|rl y ky vy hy rr]; [exact I|].
        destruct (0 <? depth rl - depth rr)%Z; [apply heights_rotate_right|]; exact Hr.
      * destruct r as [|rl y ky vy hy rr]; [rewrite depth_leaf in C2; apply Z.ltb_lt in C2; lia|].
        destruct (0 <? depth rl - depth rr)%Z; [apply rotate_right_branch|]; discriminate.
    + cbn [heights_ok]. repeat split; assumption.
Qed.
Lemma rows_rotate_left' : forall t, rows (hrotate_left t) = rows t.
Proof. intros [|A x kx vx hx [|B y ky vy hy C]]; cbn [hrotate_left rows]; try reflexivity. rewrite <- app_assoc. reflexivity. Qed.
Lemma rows_rotate_right' : forall t, rows (hrotate_right t) = rows t.
Proof. intros [|[|A x kx vx hx B] y ky vy hy C]; cbn [hrotate_right rows]; try reflexivity. rewrite <- app_assoc. reflexivity. Qed.
Lemma rows_rebalance : forall t, rows (hrebalance t) = rows t.
Proof.
  intros [|l a k v h r]; [reflexivity|]. unfold hrebalance.
  destruct (1 <? depth l - depth r)%Z.
  - rewrite rows_rotate_right'. cbn [rows]. destruct l as [|ll x kx vx hx lr]; [reflexivity|].
    destruct (depth ll - depth lr <? 0)%Z; [rewrite rows_rotate_left'|]; reflexivity.
  - destruct (depth l - depth r <? -1)%Z; [|reflexivity].
    rewrite rows_rotate_left'. cbn [rows]. destruct r as [|rl y ky vy hy rr]; [reflexivity|].
    destruct (0 <? depth rl - depth rr)%Z; [rewrite rows_rotate_right'|]; reflexivity.
Qed.
Lemma cells_rebalance : forall t, cells (hrebalance t) = cells t.
Proof.
  intros [|l a k v h r]; [reflexivity|]. unfold hrebalance.
  destruct (1 <? depth l - depth r)%Z.
  - rewrite cells_rotate_right. cbn [cells]. destruct l as [|ll x kx vx hx lr]; [reflexivity|].
    destruct (depth ll - depth lr <? 0)%Z; [rewrite cells_rotate_left|]; reflexivity.
  - destruct (depth l - depth r <? -1)%Z; [|reflexivity].
    rewrite cells_rotate_left. cbn [cells]. destruct r as [|rl y ky vy hy rr]; [reflexivity|].
    destruct (0 <? depth rl - depth rr)%Z; [rewrite cells_rotate_right|]; reflexivity.
Qed.

(* insert on the node tree: new node b at the leaf the key reaches, rebalanced on the way up, or the node found. *)
Fixpoint hinsert (ltb : value -> value -> bool) (x xv : value) (b : nat) (t : tree) : tree * nat * bool :=
  match t with
  | Leaf => (Branch Leaf b x xv 1 Leaf, b, true)
  | Branch l a k v h r =>
      if ltb x k then
        match hinsert ltb x xv b l with
        | (l', c, true) => (hrebalance (Branch l' a k v h r), c, true)
        | (_, c, false) => (t, c, false)
        end
      else if ltb k x then
        match hinsert ltb x xv b r with
        | (r', c, true) => (hrebalance (Branch l a k v h r'), c, true)
        | (_, c, false) => (t, c, false)
        end
      else (t, a, false)
  end.

Lemma hinsert_heights : forall ltb x xv b t, heights_ok t -> heights_ok (fst (fst (hinsert ltb x xv b t))).
Proof.
  intros ltb x xv b t. induction t as [|l IHl a k v h r IHr]; intros H.
  - cbn. repeat split.
  - destruct H as [Hl [Hr Hh]]. cbn [hinsert]. destruct (ltb x k).
    + specialize (IHl Hl). destruct (hinsert ltb x xv b l) as [[l' c] [|]]; cbn [fst] in *;
        [apply heights_rebalance; assumption | exact (conj Hl (conj Hr Hh))].
    + destruct (ltb k x); [|exact (conj Hl (conj Hr Hh))]. specialize (IHr Hr).
      destruct (hinsert ltb x xv b r) as [[r' c] [|]]; cbn [fst] in *;
        [apply heights_rebalance; assumption | exact (conj Hl (conj Hr Hh))].
Qed.
(* The node tree's insert is tree_insert of NativeOrderedTable on its rows. *)
Lemma hinsert_shape : forall ltb x xv b t, heights_ok t ->
  shape (fst (fst (hinsert ltb x xv b t))) = fst (tree_insert (cmp_of ltb) x xv (shape t)) /\
  snd (hinsert ltb x xv b t) = snd (tree_insert (cmp_of ltb) x xv (shape t)).
Proof.
  intros ltb x xv b t. induction t as [|l IHl a k v h r IHr]; intros H; [split; reflexivity|].
  destruct H as [Hl [Hr Hh]]. cbn [hinsert shape tree_insert].
  destruct (ltb x k) eqn:E1; [rewrite (cmp_lt ltb x k E1) |].
  - pose proof (hinsert_heights ltb x xv b l Hl) as Hl'. destruct (IHl Hl) as [S1 S2].
    destruct (hinsert ltb x xv b l) as [[l' c] added]. destruct (tree_insert (cmp_of ltb) x xv (shape l)) as [sl sadded].
    cbn [fst snd] in *. subst sl sadded. destruct added; cbn [fst snd]; [rewrite shape_rebalance by assumption|]; split; reflexivity.
  - destruct (ltb k x) eqn:E2; [rewrite (cmp_gt ltb x k E1 E2) | rewrite (cmp_same ltb x k E1 E2); split; reflexivity].
    pose proof (hinsert_heights ltb x xv b r Hr) as Hr'. destruct (IHr Hr) as [S1 S2].
    destruct (hinsert ltb x xv b r) as [[r' c] added]. destruct (tree_insert (cmp_of ltb) x xv (shape r)) as [sr sadded].
    cbn [fst snd] in *. subst sr sadded. destruct added; cbn [fst snd]; [rewrite shape_rebalance by assumption|]; split; reflexivity.
Qed.
Lemma hinsert_avl : forall ltb x xv b t, heights_ok t -> avl_balanced (shape t) ->
  heights_ok (fst (fst (hinsert ltb x xv b t))) /\ avl_balanced (shape (fst (fst (hinsert ltb x xv b t)))) /\
  (depth (fst (fst (hinsert ltb x xv b t))) <= depth t + 1)%Z.
Proof.
  intros ltb x xv b t H A. pose proof (hinsert_heights ltb x xv b t H) as H'. destruct (hinsert_shape ltb x xv b t H) as [S _].
  destruct (tree_insert_avl (cmp_of ltb) x xv (shape t) A) as [A' G]. rewrite <- S in A', G.
  split; [exact H'|]. split; [exact A'|]. rewrite (depth_height _ H), (depth_height _ H'). unfold height_gap in G. lia.
Qed.

Lemma balanced_parts : forall t, balanced t -> heights_ok t /\ avl_balanced (shape t).
Proof.
  induction t as [|l IHl a k v h r IHr]; [split; exact I|]. intros [Bl [Br [Hh [G _]]]].
  destruct (IHl Bl) as [Hl Al]. destruct (IHr Br) as [Hr Ar].
  split; [split; [exact Hl | split; [exact Hr | exact Hh]] |].
  cbn [shape avl_balanced]. split; [exact Al | split; [exact Ar|]]. unfold height_gap.
  rewrite (depth_height l Hl), (depth_height r Hr) in G. lia.
Qed.
Lemma balanced_of_parts : forall t, heights_ok t -> avl_balanced (shape t) -> (depth t < 2 ^ 31)%Z -> balanced t.
Proof.
  induction t as [|l IHl a k v h r IHr]; [intros; exact I|]. intros [Hl [Hr Hh]] [Al [Ar G]] D.
  rewrite depth_branch in D. pose proof (depth_height l Hl). pose proof (depth_height r Hr). unfold refreshed in Hh.
  assert (Dl : (depth l < 2 ^ 31)%Z) by lia. assert (Dr : (depth r < 2 ^ 31)%Z) by lia.
  refine (conj (IHl Hl Al Dl) (conj (IHr Hr Ar Dr) (conj Hh (conj _ D)))). unfold height_gap in G. lia.
Qed.
Lemma heights_low : forall t, heights_ok t -> (depth t < 2 ^ 29)%Z -> low t.
Proof.
  induction t as [|l IHl a k v h r IHr]; [intros; exact I|]. intros [Hl [Hr Hh]] D. rewrite depth_branch in D.
  pose proof (depth_height l Hl). pose proof (depth_height r Hr). unfold refreshed in Hh.
  split; [lia|]. split; [apply IHl; [exact Hl | lia] | apply IHr; [exact Hr | lia]].
Qed.
Lemma heights_children : forall l a k v h r, heights_ok (Branch l a k v h r) ->
  (0 <= depth l < h)%Z /\ (0 <= depth r < h)%Z.
Proof.
  intros l a k v h r [Hl [Hr Hh]]. pose proof (depth_height l Hl). pose proof (depth_height r Hr).
  unfold refreshed in Hh. lia.
Qed.
(* A balanced tree of at most 2^62 rows is less than 126 high. *)
Lemma balanced_short : forall t, heights_ok t -> avl_balanced (shape t) -> (Z.of_nat (List.length (rows t)) <= 2 ^ 62)%Z ->
  (depth t < 126)%Z.
Proof.
  intros t H A L. rewrite (depth_height t H).
  assert (C : S (List.length (tree_rows (shape t))) < 2 ^ 63).
  { rewrite rows_shape. apply Nat2Z.inj_lt. rewrite Nat2Z.inj_pow. change (Z.of_nat 2 ^ Z.of_nat 63)%Z with (2 ^ 63)%Z. lia. }
  pose proof (avl_height_bounded _ 63 (shape t) A C). lia.
Qed.

Lemma locate_bound : forall ltb x L i, i <= fst (locate ltb x L i) <= i + List.length L.
Proof.
  intros ltb x L. induction L as [|[k v] L IH]; intros i; cbn; [lia|].
  destruct (ltb k x); [specialize (IH (S i)); lia | cbn; lia].
Qed.
Lemma insert_at_app : forall A m (a : A) L1 L2, m <= List.length L1 -> insert_at m a (L1 ++ L2) = insert_at m a L1 ++ L2.
Proof.
  intros. unfold insert_at. rewrite firstn_app, skipn_app. replace (m - List.length L1) with 0 by lia.
  cbn. rewrite app_nil_r, <- app_assoc. reflexivity.
Qed.
Lemma insert_at_shift : forall A m (a : A) L1 L2, insert_at (List.length L1 + m) a (L1 ++ L2) = L1 ++ insert_at m a L2.
Proof.
  intros. unfold insert_at. rewrite firstn_app, skipn_app. rewrite firstn_all2 by lia. rewrite skipn_all2 by lia.
  replace (List.length L1 + m - List.length L1) with m by lia. rewrite <- app_assoc. reflexivity.
Qed.

(* The node insert adds at the key's position, or finds the node of the row there. *)
Lemma hinsert_rows : forall dom less ltb x xv b t i, strict_weak dom less ltb -> dom x ->
  Forall (fun row => dom (fst row)) (rows t) -> StronglySorted (before ltb) (rows t) ->
  match hinsert ltb x xv b t with
  | (t', c, true) => c = b /\ exists m, locate ltb x (rows t) i = (i + m, false) /\
       rows t' = insert_at m (x, xv) (rows t) /\ cells t' = insert_at m b (cells t)
  | (t', c, false) => t' = t /\ exists m, locate ltb x (rows t) i = (i + m, true) /\ nth_error (cells t) m = Some c
  end.
Proof.
  intros dom less ltb x xv b t. induction t as [|l IHl c0 k v h r IHr]; intros i SW Dx D So.
  - cbn. split; [reflexivity|]. exists 0. rewrite Nat.add_0_r. split; [reflexivity | split; reflexivity].
  - cbn [rows] in D, So. apply Forall_app in D. destruct D as [Dl Dkr]. inversion Dkr as [|? ? Dk Dr]; subst. cbn in Dk.
    destruct (strongly_app _ _ _ So) as [Sl [Skr Fl]]. apply StronglySorted_inv in Skr. destruct Skr as [Sr Fr].
    assert (Lk : Forall (fun row => ltb (fst row) k = true) (rows l)).
    { rewrite Forall_forall in Fl, Dl |- *. intros row Hr. specialize (Fl row Hr). inversion Fl. assumption. }
    assert (Bl : forall row, In row (rows l) -> dom (fst row)) by (rewrite Forall_forall in Dl; exact Dl).
    pose proof (cells_length l) as Cl. cbn [hinsert rows cells].
    destruct (ltb x k) eqn:E1.
    + specialize (IHl i SW Dx Dl Sl). pose proof (locate_bound ltb x (rows l) i) as Bd.
      destruct (hinsert ltb x xv b l) as [[l' c] [|]].
      * destruct IHl as [-> [m [Lm [Rm Cm]]]]. split; [reflexivity|]. exists m. rewrite Lm in Bd. cbn [fst] in Bd.
        split; [|split].
        -- rewrite locate_app, Lm. cbn [fst]. destruct (Nat.eqb_spec (i + m) (i + List.length (rows l))); [|reflexivity].
           cbn. rewrite (order_asymmetric _ _ _ _ _ SW Dx Dk E1), E1. cbn. f_equal. lia.
        -- rewrite rows_rebalance. cbn [rows]. rewrite Rm. symmetry. apply insert_at_app. lia.
        -- rewrite cells_rebalance. cbn [cells]. rewrite Cm. symmetry. apply insert_at_app. lia.
      * destruct IHl as [-> [m [Lm Nm]]]. split; [reflexivity|].
        assert (Mm : m < List.length (rows l)) by (rewrite <- Cl; apply nth_error_Some; congruence).
        exists m. rewrite locate_app, Lm. cbn [fst].
        replace (Nat.eqb (i + m) (i + List.length (rows l))) with false by (symmetry; apply Nat.eqb_neq; lia).
        split; [reflexivity|]. rewrite nth_error_app1 by lia. exact Nm.
    + destruct (ltb k x) eqn:E2.
      * rewrite locate_app, locate_all_before.
        2: { rewrite Forall_forall in Lk |- *. intros row Hr. exact (order_transitive _ _ _ SW _ _ _ (Bl row Hr) Dk Dx (Lk row Hr) E2). }
        cbn [fst]. rewrite Nat.eqb_refl. cbn [locate]. rewrite E2.
        specialize (IHr (S (i + List.length (rows l))) SW Dx Dr Sr).
        destruct (hinsert ltb x xv b r) as [[r' c] [|]].
        -- destruct IHr as [-> [m [Lm [Rm Cm]]]]. split; [reflexivity|]. exists (List.length (rows l) + S m).
           split; [|split].
           ++ rewrite Lm. f_equal. lia.
           ++ rewrite rows_rebalance. cbn [rows]. rewrite Rm. rewrite insert_at_shift. reflexivity.
           ++ rewrite cells_rebalance. cbn [cells]. rewrite Cm, <- Cl. rewrite insert_at_shift. reflexivity.
        -- destruct IHr as [-> [m [Lm Nm]]]. split; [reflexivity|]. exists (List.length (rows l) + S m).
           split; [rewrite Lm; f_equal; lia|]. rewrite nth_error_app2 by lia. rewrite Cl.
           replace (List.length (rows l) + S m - List.length (rows l)) with (S m) by lia. exact Nm.
      * split; [reflexivity|]. exists (List.length (rows l)). rewrite locate_app, locate_all_before.
        2: { rewrite Forall_forall in Lk |- *. intros row Hr. exact (order_before_equivalent _ _ _ _ _ _ SW (Bl row Hr) Dk Dx (Lk row Hr) E1 E2). }
        cbn [fst]. rewrite Nat.eqb_refl. cbn. rewrite E2, E1. split; [reflexivity|].
        rewrite nth_error_app2 by lia. rewrite Cl, Nat.sub_diag. reflexivity.
Qed.

Lemma locate_absent : forall ltb x L i m, locate ltb x L i = (i + m, false) ->
  Forall (fun row => ltb (fst row) x = true) (firstn m L) /\ (forall y L2, skipn m L = y :: L2 -> ltb x (fst y) = true).
Proof.
  intros ltb x L. induction L as [|[k v] L IH]; intros i m E.
  - cbn in E. injection E as E. assert (m = 0) by lia. subst. split; [constructor | intros y L2 F; discriminate].
  - cbn in E. destruct (ltb k x) eqn:K.
    + destruct m as [|m]; [pose proof (locate_bound ltb x L (S i)) as Bd; rewrite E in Bd; cbn in Bd; lia|].
      replace (i + S m) with (S i + m) in E by lia. destruct (IH (S i) m E) as [F1 F2].
      split; [constructor; assumption | exact F2].
    + injection E as E1 E2. assert (m = 0) by lia. subst. split; [constructor|].
      intros y L2 F. cbn in F. injection F as <- <-. cbn. apply negb_false_iff. exact E2.
Qed.
Lemma strongly_join : forall (R : value * value -> value * value -> Prop) L1 L2, StronglySorted R L1 ->
  StronglySorted R L2 -> Forall (fun a => Forall (R a) L2) L1 -> StronglySorted R (L1 ++ L2).
Proof.
  intros R L1. induction L1 as [|a L1 IH]; intros L2 S1 S2 F; [exact S2|].
  apply StronglySorted_inv in S1. destruct S1 as [S1 Fa]. inversion F as [|? ? Fa2 F']; subst.
  cbn. constructor; [exact (IH L2 S1 S2 F') | apply Forall_app; split; assumption].
Qed.
Lemma sorted_insert_mid : forall dom less ltb x xv L1 L2, strict_weak dom less ltb -> dom x ->
  Forall (fun row => dom (fst row)) L2 -> StronglySorted (before ltb) (L1 ++ L2) ->
  Forall (fun row => ltb (fst row) x = true) L1 -> (forall y L3, L2 = y :: L3 -> ltb x (fst y) = true) ->
  StronglySorted (before ltb) (L1 ++ (x, xv) :: L2).
Proof.
  intros dom less ltb x xv L1 L2 SW Dx D S F1 F2. destruct (strongly_app _ _ _ S) as [S1 [S2 F12]].
  apply strongly_join; [exact S1 | constructor; [exact S2|] |].
  - destruct L2 as [|y L3]; [constructor|]. pose proof (F2 y L3 eq_refl) as Fy.
    apply StronglySorted_inv in S2. destruct S2 as [_ Fy2]. inversion D as [|? ? Dy D3]; subst.
    constructor; [exact Fy|]. rewrite Forall_forall in Fy2, D3 |- *. intros z Hz.
    exact (order_transitive _ _ _ SW _ _ _ Dx Dy (D3 z Hz) Fy (Fy2 z Hz)).
  - rewrite Forall_forall in F1, F12 |- *. intros a Ha. constructor; [exact (F1 a Ha) | exact (F12 a Ha)].
Qed.
Lemma sorted_insert_at : forall dom less ltb x xv L m, strict_weak dom less ltb -> dom x ->
  Forall (fun row => dom (fst row)) L -> StronglySorted (before ltb) L -> locate ltb x L 0 = (m, false) ->
  StronglySorted (before ltb) (insert_at m (x, xv) L).
Proof.
  intros dom less ltb x xv L m SW Dx D S E. destruct (locate_absent ltb x L 0 m E) as [F1 F2].
  rewrite <- (firstn_skipn m L) in S, D. apply Forall_app in D. destruct D as [_ D2].
  unfold insert_at. eapply sorted_insert_mid; eauto.
Qed.
Lemma insert_at_perm : forall A m (a : A) L, Permutation (insert_at m a L) (a :: L).
Proof.
  intros. unfold insert_at. symmetry. etransitivity; [| apply Permutation_middle]. rewrite firstn_skipn. reflexivity.
Qed.
Lemma hinsert_cells : forall ltb x xv b t,
  match hinsert ltb x xv b t with
  | (t', _, true) => Permutation (cells t') (b :: cells t)
  | (t', _, false) => t' = t
  end.
Proof.
  intros ltb x xv b t. induction t as [|l IHl a k v h r IHr]; [apply Permutation_refl|]. cbn [hinsert].
  destruct (ltb x k).
  - destruct (hinsert ltb x xv b l) as [[l' c] [|]]; [|reflexivity].
    rewrite cells_rebalance. cbn [cells]. exact (Permutation_app_tail _ IHl).
  - destruct (ltb k x); [|reflexivity]. destruct (hinsert ltb x xv b r) as [[r' c] [|]]; [|reflexivity].
    rewrite cells_rebalance. cbn [cells].
    etransitivity; [apply Permutation_app_head, perm_skip, IHr |].
    etransitivity; [apply Permutation_app_head, perm_swap |].
    apply Permutation_sym, Permutation_middle.
Qed.
