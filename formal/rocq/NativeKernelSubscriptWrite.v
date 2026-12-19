(* A write through the mapped reference from operator[] changes neither
   the tree links nor the map generation. The row number is derived from
   the physical in-order traversal, including after a rotation. *)
From Stdlib Require Import List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow.
Import ListNotations.
Local Open Scope nat_scope.

Lemma mapped_nodes : forall t p M i b k v w,
  nodes_in M p t -> NoDup (cells t) ->
  nth_error (cells t) i = Some b -> nth_error (rows t) i = Some (k,v) ->
  exists M' t' xs ys,
    assign false M (node_mapped b) w = Some M' /\ nodes_in M' p t' /\
    cells t' = cells t /\ owner_of t' = owner_of t /\ depth t' = depth t /\
    (balanced t -> balanced t') /\ List.length xs = i /\
    rows t = xs ++ (k,v) :: ys /\ rows t' = xs ++ (k,w) :: ys.
Proof.
  induction t as [|l IHl a x y h r IHr]; intros p M i b k v w N D C R;
    [destruct i; discriminate|].
  destruct N as [[g L] [Nl Nr]]. cbn [cells rows] in D, C, R.
  pose proof (nodup_app_right _ _ D) as Dr.
  inversion Dr as [|? ? Ar Ur]; subst.
  pose proof (cells_length l) as Len.
  destruct (Nat.lt_ge_cases i (List.length (cells l))) as [Lt|Ge].
  - rewrite nth_error_app1 in C by lia. rewrite nth_error_app1 in R by lia.
    destruct (IHl _ _ _ _ _ _ w Nl (nodup_app_left _ _ D) C R)
      as (M' & l' & xs & ys & A & N & Hc & Ho & Hd & Hb & Size & Old & New).
    pose proof (nodup_app_apart _ _ _ D (nth_error_In _ _ C)) as Away.
    exists M', (Branch l' a x y h r), xs, (ys ++ (x,y) :: rows r).
    split; [exact A|]. split.
    + split.
      * exists g. rewrite (assign_other _ _ _ _ _ A) by (intros E; apply Away; left; exact E).
        unfold node. rewrite Ho. exact L.
      * split; [exact N|]. eapply nodes_in_frame; [|exact Nr]. intros z I.
        apply (assign_other _ _ _ _ _ A). change (z <> b). intros ->. apply Away. right. exact I.
    + cbn [cells rows balanced]. rewrite Hc, Hd, Old, New, <- !app_assoc.
      repeat split; intuition.
  - rewrite nth_error_app2 in C by lia. rewrite nth_error_app2, <- Len in R by lia.
    destruct (i - List.length (cells l)) as [|j] eqn:J.
    + cbn [nth_error] in C, R. injection C as ->. injection R as -> ->.
      exists (update b (Cell g (node k w l r p h)) M), (Branch l b k w h r), (rows l), (rows r).
      split.
      * unfold assign, node_mapped. cbn [root member at_cell]. rewrite L. reflexivity.
      * split.
        -- split; [exists g; exact (lookup_update_same _ _ _ _ L)|]. split.
           ++ eapply nodes_in_frame; [|exact Nl]. intros z I. apply lookup_update_other.
              intros E. apply (nodup_app_apart _ _ _ D I). left. congruence.
           ++ eapply nodes_in_frame; [|exact Nr]. intros z I. apply lookup_update_other.
              intros E. apply Ar. congruence.
        -- split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
           split; [auto|]. split; [lia|auto].
    + cbn [nth_error] in C, R.
      destruct (IHr _ _ _ _ _ _ w Nr Ur C R)
        as (M' & r' & xs & ys & A & N & Hc & Ho & Hd & Hb & Size & Old & New).
      pose proof (nth_error_In _ _ C) as I.
      exists M', (Branch l a x y h r'), (rows l ++ (x,y) :: xs), ys.
      split; [exact A|]. split.
      * split.
        -- exists g. rewrite (assign_other _ _ _ _ _ A) by (intros E; apply Ar; rewrite E; exact I).
           unfold node. rewrite Ho. exact L.
        -- split; [|exact N]. eapply nodes_in_frame; [|exact Nl]. intros z InL.
           apply (assign_other _ _ _ _ _ A). change (z <> b). intros E. apply (nodup_app_apart _ _ _ D InL).
           right. rewrite E. exact I.
      * cbn [cells rows balanced]. rewrite Hc, Hd, Old, New, length_app, <- !app_assoc.
        cbn [length app]. repeat split; intuition lia.
Qed.

Lemma mapped_sorted : forall (ltb : value -> value -> bool) xs ys k v w,
  Sorted (fun x y : value * value => ltb (fst x) (fst y) = true) (xs ++ (k,v) :: ys) ->
  Sorted (fun x y : value * value => ltb (fst x) (fst y) = true) (xs ++ (k,w) :: ys).
Proof.
  intros ltb xs. induction xs as [|a xs IH]; intros ys k v w H; cbn [app] in *;
    inversion H as [|? ? S Hd]; subst; constructor.
  - exact S.
  - destruct ys; inversion Hd; subst; constructor; assumption.
  - exact (IH _ _ _ w S).
  - destruct xs; inversion Hd; subst; constructor; assumption.
Qed.

Lemma checker_mapped_write : forall V c g o tk tv xs ys k v w,
  lookup c V = Some (Cell g (VMap o tk tv (xs ++ (k,v) :: ys))) ->
  assign false V (mapped_place c g (List.length xs)) w =
    Some (update c (Cell g (VMap o tk tv (xs ++ (k,w) :: ys))) V).
Proof.
  intros V c g o tk tv xs ys k v w L.
  unfold assign, mapped_place. cbn [root member extend at_cell]. rewrite L.
  cbn [current version generation member extend at_cell is_dynamic]. rewrite Nat.eqb_refl.
  cbn [path member extend at_cell app contents path_set step_get].
  rewrite nth_error_app2, Nat.sub_diag by lia. cbn [nth_error option_map fst snd path_set].
  change (match option_map (VMap o tk tv) (list_set (List.length xs) (k,w) (xs ++ (k,v) :: ys)) with
          | Some y => Some (update c (Cell g y) V) | None => None end =
          Some (update c (Cell g (VMap o tk tv (xs ++ (k,w) :: ys))) V)).
  rewrite list_set_app. reflexivity.
Qed.

Lemma mapped_tables : forall dom ltb M a t i b V c g o tk tv k v w,
  table_holds dom ltb M a t -> nth_error (cells t) i = Some b ->
  nth_error (rows t) i = Some (k,v) ->
  lookup c V = Some (Cell g (VMap o tk tv (rows t))) ->
  exists M' V' t' xs ys,
    assign false M (node_mapped b) w = Some M' /\
    assign false V (mapped_place c g i) w = Some V' /\
    table_holds dom ltb M' a t' /\ cells t' = cells t /\
    lookup c V' = Some (Cell g (VMap o tk tv (rows t'))) /\
    List.length xs = i /\ rows t = xs ++ (k,v) :: ys /\ rows t' = xs ++ (k,w) :: ys /\
    fetch M' (node_mapped b) = Some w /\ fetch V' (mapped_place c g i) = Some w.
Proof.
  intros dom ltb M a t i b V c g o tk tv k v w [[h O] N D K S B] C R L.
  inversion D as [|? ? Away U]; subst.
  destruct (mapped_nodes _ _ _ _ _ _ _ w N U C R)
    as (M' & t' & xs & ys & A & N' & Hc & Ho & Hd & Hb & Size & Old & New).
  subst i. rewrite Old in L, K, S.
  assert (T : table_holds dom ltb M' a t').
  { constructor.
    - exists h. rewrite Ho, (assign_other _ _ _ _ _ A); [exact O|].
      change (a <> b). intros ->. apply Away. exact (nth_error_In _ _ C).
    - exact N'.
    - rewrite Hc. exact D.
    - rewrite New. apply Forall_app in K as [Kx Ky]. apply Forall_app. split; [exact Kx|].
      inversion Ky; subst. constructor; assumption.
    - rewrite New. exact (mapped_sorted _ _ _ _ _ w S).
    - exact (Hb B). }
  pose proof (checker_mapped_write _ _ _ _ _ _ _ _ _ _ w L) as W.
  pose proof (lookup_update_same c (Cell g (VMap o tk tv (xs ++ (k,w) :: ys))) V _ L) as L'.
  rewrite <- New in W, L'. rewrite <- Hc in C.
  destruct (mapped_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ T C L') as (k' & v' & R' & F & G).
  rewrite New, nth_error_app2, Nat.sub_diag in R' by lia. injection R' as <- <-.
  do 5 eexists. exact (conj A (conj W (conj T (conj Hc (conj L'
    (conj eq_refl (conj Old (conj New (conj F G))))))))).
Qed.

(* The old donor allocation is outside the receiver. On insertion the
   returned cell is fresh, so this still holds before we have a block
   placement for the new node. *)
Definition written_row E dom ltb tk tv f a c b d o h u (p q : place) w s v :=
  exists t i z k g xs ys,
    p = node_mapped z /\ q = mapped_place c g i /\
    table_holds dom ltb (memory s) a t /\ nth_error (cells t) i = Some z /\
    rows t = xs ++ (k,w) :: ys /\ List.length xs = i /\
    lookup c (memory v) = Some (Cell g (VMap o tk tv (rows t))) /\
    fetch (memory s) p = Some w /\ fetch (memory v) q = Some w /\
    table_rep E tk tv f dom ltb b d o h u s v.

Theorem subscript_write : forall E F0 dom ltb tk tv f a c b d o g h t u M n V m x xv s r v y,
  paired_tables E tk tv f dom ltb a c b d o g h t u (State M n) (State V m) ->
  result_for E F0 dom ltb tk tv a c o g t M n V m x xv s r v y ->
  table_rep E tk tv f dom ltb b d o h u s v ->
  exists p q, r = RLoc p /\ y = RLoc q /\ forall w,
    wp (store false p w)
      (fun s' _ => next s' = next s /\ touches [root p] (memory s) (memory s') /\
        wp (store false q w)
          (fun v' _ => next v' = next v /\ touches [c] (memory v) (memory v') /\
            written_row E dom ltb tk tv f a c b d o h u p q w s' v')
          (fun _ _ => False) v)
      (fun _ _ => False) s.
Proof.
  intros E F0 dom ltb tk tv f a c b d o g h t u M n V m x xv [H j] r [J l] y
    [AB [CD [Placed [[T B _ _] [U _ _ _]]]]]
    (i & found & t' & z & k & old & Rep & C & R & -> & -> & _ & _ & L & Effect)
    [Kept Bound Live Map].
  pose proof (owner_apart E tk tv _ _ _ _ _ _ _ T U (ex_intro _ f Placed) AB) as Apart.
  assert (Safe : ~ In z (b :: cells u)).
  { intros I. destruct found.
    - destruct Effect as [-> _]. apply (Apart z I). right. exact (nth_error_In _ _ C).
    - destruct Effect as [_ [_ [Fresh _]]]. cbn [memory next] in B, U.
      destruct I as [<-|InU].
      + destruct (table_object _ _ _ _ _ U) as [g' F]. pose proof (lookup_below _ _ _ _ B F). lia.
      + pose proof (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ U) B InU). lia. }
  do 2 eexists. split; [reflexivity|]. split; [reflexivity|]. intros w.
  destruct (mapped_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w Rep C R L)
    as (H' & J' & t'' & xs & ys & A & W & New & Same & Lookup & Size & Old & Rows & F & G).
  eapply wp_store; [exact A|]. split; [reflexivity|]. split.
  - intros z' Away. apply (assign_other _ _ _ _ _ A). intros Eq. apply Away. left. symmetry. exact Eq.
  - eapply wp_store; [exact W|]. split; [reflexivity|]. split.
    + intros z' Away. apply (assign_other _ _ _ _ _ W). change (z' <> c).
      intros ->. apply Away. left. reflexivity.
    + exists t'', i, z, k, (subscript_generation found g), xs, ys.
      split; [reflexivity|]. split; [reflexivity|]. split; [exact New|].
      split; [rewrite Same; exact C|]. split; [exact Rows|]. split; [exact Size|].
      split; [exact Lookup|]. split; [exact F|]. split; [exact G|].
      constructor.
      * eapply table_frame; [exact Kept|]. intros z' I. apply (assign_other _ _ _ _ _ A).
        change (z' <> z). intros ->. contradiction.
      * exact (below_assign _ _ _ _ _ Bound A).
      * exact Live.
      * cbn [memory]. rewrite (assign_other _ _ _ _ _ W); [exact Map|].
        change (d <> c). congruence.
Qed.
