(* Use the captured subtract_wide function at both mapped lvalues. The
   builtin writes the converted result even when it reports overflow. *)
From Stdlib Require Import List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay NativeKernelSubscriptPlacement NativeWideSource
  NativeCxxMaps NativeKernelOrderedTableOutside.
Import ListNotations.
Local Open Scope nat_scope.

Lemma store_effect : forall M n p w Q X,
  wp (store false p w) Q X (State M n) ->
  exists M', assign false M p w = Some M' /\ Q (State M' n) tt.
Proof.
  intros M n p w Q X [o [[d Run] Post]]. specialize (Run d (Nat.le_refl d)).
  unfold store in Run. cbn [memory next] in Run.
  destruct (assign false M p w); injection Run as <-; [eexists; split; [reflexivity|exact Post]|contradiction].
Qed.

Lemma paired_advance : forall E tk tv f dom ltb a c b d o g h t u M n V m,
  paired_tables E tk tv f dom ltb a c b d o g h t u (State M n) (State V m) ->
  paired_tables E tk tv f dom ltb a c b d o g h t u (State M (S n)) (State V (S m)).
Proof.
  intros E tk tv f dom ltb a c b d o g h t u M n V m
    [AB [CD [Both [[T B Live L] [U _ Other Map]]]]].
  split; [exact AB|]. split; [exact CD|]. split; [exact Both|].
  split; constructor; cbn [memory next] in *; try assumption.
  all: eapply below_le; [exact B|lia].
Qed.

Theorem paired_subtract : forall E tk f dom ltb a c b d o g h t u M n V m i z k x y,
  paired_tables E tk (RInt (KI 128)) f dom ltb a c b d o g h t u (State M n) (State V m) ->
  below m V -> nth_error (cells t) i = Some z -> nth_error (rows t) i = Some (k,wide x) ->
  in_kind (KI 128) y = true ->
  let delta := convert (KI 128) (x - y) in
  wp (run_subtract E (node_mapped z) y)
    (fun s r => next s = S (S n) /\ r = RVal (VBool (in_kind (KI 128) (x - y))) /\
      wp (run_subtract E (mapped_place c g i) y)
        (fun v result => next v = S (S m) /\ result = r /\ below (next v) (memory v) /\
          exists t' xs ys,
            cells t' = cells t /\ List.length xs = i /\
            rows t = xs ++ (k,wide x) :: ys /\ rows t' = xs ++ (k,wide delta) :: ys /\
            paired_tables E tk (RInt (KI 128)) f dom ltb a c b d o g h t' u s v)
        (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E tk f dom ltb a c b d o g h t u M n V m i z k x y Pair BV C R Y delta.
  pose proof Pair as [_ [_ [_ [[T B _ L] _]]]].
  destruct (mapped_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ T C L) as (k' & x' & At & Read & Val).
  rewrite R in At. injection At as -> <-.
  pose proof (paired_write E tk (RInt (KI 128)) f dom ltb a c b d o g h t u M n V m i z
    (wide delta) Pair C) as Stores.
  destruct (store_effect _ _ _ _ _ _ Stores) as (M' & A & _ & Checker).
  destruct (store_effect _ _ _ _ _ _ Checker)
    as (V' & W & _ & t' & xs & key & old & ys & Same & Size & Old & New & After).
  subst i. rewrite Old, nth_error_app2, Nat.sub_diag in R by lia. injection R as -> ->.
  eapply wp_mono; [exact (subtract_reference E M n (node_mapped z) x y M' Y B Read A)| |auto].
  intros s r [-> ->]. split; [reflexivity|]. split; [reflexivity|].
  eapply wp_mono; [exact (subtract_reference E V m (mapped_place c g (List.length xs)) x y V' Y BV Val W)| |auto].
  intros v result [-> ->]. split; [reflexivity|]. split; [reflexivity|]. split.
  - eapply below_le; [exact (below_assign _ _ _ _ _ BV W)|cbn; lia].
  - exists t', xs, ys. split; [exact Same|]. split; [reflexivity|].
    split; [exact Old|]. split; [exact New|]. now do 2 apply paired_advance.
Qed.

Lemma locate_existing : forall dom less ltb k v xs ys,
  strict_weak dom less ltb -> dom k ->
  Forall (fun row => dom (fst row)) (xs ++ (k,v) :: ys) ->
  Sorted (fun x y => ltb (fst x) (fst y) = true) (xs ++ (k,v) :: ys) ->
  locate ltb k (xs ++ (k,v) :: ys) 0 = (List.length xs, true).
Proof.
  intros dom less ltb k v xs ys SW D Keys SortedRows.
  pose proof (sorted_strongly _ _ _ _ SW Keys SortedRows) as S.
  destruct (strongly_app _ _ _ S) as [_ [_ Earlier]].
  assert (Before : Forall (fun row => ltb (fst row) k = true) xs).
  { apply Forall_forall. intros x I. apply Forall_forall with (x := x) in Earlier; [|exact I].
    exact (Forall_inv Earlier). }
  rewrite locate_app, locate_all_before by exact Before.
  cbn [fst]. rewrite Nat.eqb_refl. cbn [locate Nat.add].
  rewrite (order_irreflexive _ _ _ SW _ D). reflexivity.
Qed.

(* Exactly the erase taken when the checked coefficient is zero. The
   donor supplies the key by reference. In particular a miss is impossible. *)
Theorem erase_zero : forall E tk f dom less ltb a c b d o g h t u M n V m q k xs ys,
  steady less -> strict_weak dom less ltb -> (forall x, dom x -> native_key tk x) ->
  paired_tables E tk (RInt (KI 128)) f dom ltb a c b d o g h t u (State M n) (State V m) ->
  In (q,k) (borrowed_keys u) -> rows t = xs ++ (k,wide 0) :: ys ->
  wp (table_run E tk (RInt (KI 128)) less tb_erase [RLoc (at_cell a); RLoc q])
    (fun s r => n <= next s /\ r = RVal (VBool true) /\
      wp (map_erase kernel_layout less (at_cell c) k)
        (fun v count => next v = m /\ count = RVal (VSize 1) /\
          (forall j, fetch (memory v) (mapped_place c g j) = None) /\
          exists last, cells last = remove_at (List.length xs) (cells t) /\ rows last = xs ++ ys /\
            paired_tables E tk (RInt (KI 128)) f dom ltb a c b d o (S g) h last u s v)
        (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E tk f dom less ltb a c b d o g h t u M n V m q k xs ys St SW Typed
    [AB [CD [Both [[T B Live L] Right]]]] InU Rows.
  pose proof (source_table _ _ _ _ _ _ _ _ _ _ _ _ _ Right) as U.
  pose proof (owner_apart E tk _ _ _ _ _ _ _ _ T U (ex_intro _ f Both) AB) as Apart.
  pose proof (borrowed_external _ _ _ _ _ _ _ _ U Apart Typed) as Keys.
  apply Forall_forall with (x := (q,k)) in Keys; [|exact InU].
  destruct Keys as (Read & _ & D & Key).
  pose proof (table_keys _ _ _ _ _ T) as K. pose proof (table_sorted _ _ _ _ _ T) as Srt.
  pose proof (position_locate dom less ltb k (rows t) 0 (State V m) SW D K) as Pos.
  rewrite Rows in K, Srt, Pos.
  rewrite (locate_existing _ _ _ _ _ _ _ SW D K Srt), <- Rows in Pos.
  eapply wp_mono; [exact (placed_erase E tk _ less St M n a t dom ltb q k SW T Read D B
    (ex_intro _ f Live))| |auto].
  intros s r [N [Bound Run]].
  destruct (Run (State V m)) as (i & found & P & -> & Effect).
  assert (I : (i,found) = (List.length xs,true)).
  { destruct P as [j P], Pos as [l Pos]. specialize (P (j+l) ltac:(lia)).
    specialize (Pos (j+l) ltac:(lia)). congruence. }
  injection I as -> ->. destruct Effect as (last & z & New & R & At & Cells & _ & Writes).
  split; [exact N|]. split; [reflexivity|]. eapply erase_rows; [exact L|exact Key|exact Pos|].
  pose proof (lookup_update_same c (Cell (Datatypes.S g)
    (VMap o tk (RInt (KI 128)) (remove_at (List.length xs) (rows t)))) V _ L) as L'.
  split; [reflexivity|]. split; [reflexivity|]. split.
  - intros j. eapply mapped_stale. exact L'.
  - exists last. split; [exact Cells|]. split.
    + rewrite R, Rows. clear. induction xs; [reflexivity|]. cbn [List.length app].
      change (a :: remove_at (List.length xs) (xs ++ (k,wide 0) :: ys) = a :: (xs ++ ys)). now rewrite IHxs.
    + split; [exact AB|]. split; [exact CD|]. split.
      * eapply joint_survivors; [exact Both| |].
        -- pose proof (table_owned _ _ _ _ _ New) as Owned. now inversion Owned.
        -- rewrite Cells. intros x Hx. exact (in_remove_at _ _ _ _ Hx).
      * split.
        -- constructor; [exact New|exact Bound|rewrite Cells; eapply resident_remove; eassumption|].
           rewrite R. exact L'.
        -- eapply untouched_table; [exact Right|exact Apart|exact CD|exact Bound|exact Writes|].
           intros x Away. apply lookup_update_other. intros ->. apply Away. left. reflexivity.
Qed.
