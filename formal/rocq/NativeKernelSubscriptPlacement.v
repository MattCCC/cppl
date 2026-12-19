(* Extending the address map after a granted node allocation. The block
   comes from the physical allocation history. A successful serve call
   alone says nothing about overlap with other live allocations. *)
From Stdlib Require Import List Sorting.Sorted ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableSurvivors NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep NativeKernelSubscriptBorrow
  NativeKernelSubscriptWrite NativeKernelSubscriptReplay.
Import ListNotations.
Local Open Scope nat_scope.

Definition put_block (f : nat -> block) b fresh :=
  fun i => if Nat.eqb i b then fresh else f i.

Lemma old_blocks : forall f b fresh ids, ~ In b ids ->
  map (put_block f b fresh) ids = map f ids.
Proof.
  intros f b fresh ids Out. apply map_ext_in. intros x I. unfold put_block.
  destruct (Nat.eqb_spec x b); [subst; contradiction|reflexivity].
Qed.

Definition fits_node E tk tv (f : nat -> block) ids fresh :=
  disjoint (fresh :: map f ids) /\ (node_members E tk tv <= extent fresh)%Z.

Lemma resident_insert : forall E tk tv f xs ys i b fresh,
  resident E tk tv f (xs ++ ys) -> ~ In b (xs ++ ys) ->
  fits_node E tk tv f (xs ++ ys) fresh ->
  resident E tk tv (put_block f b fresh) (insert_at i b xs ++ ys).
Proof.
  intros E tk tv f xs ys i b fresh [_ Sizes] Out [D Size].
  assert (P : Permutation (b :: xs ++ ys) (insert_at i b xs ++ ys)).
  { unfold insert_at. rewrite <- app_assoc. cbn [app].
    replace (b :: xs ++ ys) with (b :: firstn i xs ++ (skipn i xs ++ ys))
      by (rewrite app_assoc, firstn_skipn; reflexivity).
    apply Permutation_middle. }
  pose proof (Permutation_map (put_block f b fresh) P) as Move.
  cbn [map] in Move. rewrite old_blocks in Move by exact Out.
  replace (put_block f b fresh b) with fresh in Move by (unfold put_block; rewrite Nat.eqb_refl; reflexivity).
  split.
  - destruct D as [bs [Q L]]. exists bs. split; [|exact L].
    eapply Permutation_trans; [symmetry; exact Move|exact Q].
  - apply (Permutation_Forall Move). constructor; assumption.
Qed.

(* A hit needs no new block. On a miss derive the exact new address
   map from the fresh cell, without moving any survivor or donor. *)
Theorem subscript_placement : forall E F tk tv f dom ltb a c b d o g h t u M n V m x xv s r v y,
  paired_tables E tk tv f dom ltb a c b d o g h t u (State M n) (State V m) ->
  result_for E F dom ltb tk tv a c o g t M n V m x xv s r v y ->
  table_rep E tk tv f dom ltb b d o h u s v ->
  exists i z t' found,
    r = RLoc (node_mapped z) /\ y = RLoc (mapped_place c (subscript_generation found g) i) /\
    nth_error (cells t') i = Some z /\
    if found then t' = t /\ paired_tables E tk tv f dom ltb a c b d o g h t' u s v
    else node_grant E n z /\ cells t' = insert_at i z (cells t) /\
      forall fresh, fits_node E tk tv f (cells t ++ cells u) fresh ->
        map (put_block f z fresh) (cells t ++ cells u) = map f (cells t ++ cells u) /\
        paired_tables E tk tv (put_block f z fresh) dom ltb a c b d o (S g) h t' u s v.
Proof.
  intros E F tk tv f dom ltb a c b d o g h t u M n V m x xv s r v y
    [AB [CD [Both [[T B Live _] [U _ _ _]]]]]
    (i & found & t' & z & k & old & Rep & C & R & -> & -> & _ & _ & L & Effect)
    [Kept Bound Other Map].
  exists i, z, t', found. split; [reflexivity|]. split; [reflexivity|]. split; [exact C|].
  destruct found.
  - destruct Effect as [-> _]. split; [reflexivity|].
    split; [exact AB|]. split; [exact CD|]. split; [exact Both|].
    split; constructor; assumption.
  - destruct Effect as [_ [_ [Fresh [_ [_ [_ [_ [Grant [Cells _]]]]]]]]].
    split; [exact Grant|]. split; [exact Cells|]. intros fresh Fit.
    assert (Out : ~ In z (cells t ++ cells u)).
    { cbn [memory next] in B, T, U. intros I. apply in_app_or in I as [I|I].
      - pose proof (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ T) B I). lia.
      - pose proof (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ U) B I). lia. }
    split; [apply old_blocks; exact Out|].
    pose proof (resident_insert _ _ _ _ _ _ i _ _ Both Out Fit) as Placed.
    rewrite <- Cells in Placed.
    split; [exact AB|]. split; [exact CD|]. split; [exact Placed|].
    pose proof (placed_unique E tk tv (cells t' ++ cells u) (ex_intro _ (put_block f z fresh) Placed)) as Unique.
    split; constructor; try assumption.
    + eapply resident_subset; [exact Placed|exact (nodup_app_left _ _ Unique)|].
      intros w I. apply in_or_app. left. exact I.
    + eapply resident_subset; [exact Placed|exact (nodup_app_right _ _ Unique)|].
      intros w I. apply in_or_app. right. exact I.
Qed.

(* After placement, the nonstructural store leaves both tables ready
   for another lookup, with the very same block assignment. *)
Theorem paired_write : forall E tk tv f dom ltb a c b d o g h t u M n V m i z w,
  paired_tables E tk tv f dom ltb a c b d o g h t u (State M n) (State V m) ->
  nth_error (cells t) i = Some z ->
  wp (store false (node_mapped z) w)
    (fun s _ => next s = n /\
      wp (store false (mapped_place c g i) w)
        (fun v _ => next v = m /\ exists t' xs k y ys,
          cells t' = cells t /\ List.length xs = i /\
          rows t = xs ++ (k,y) :: ys /\ rows t' = xs ++ (k,w) :: ys /\
          paired_tables E tk tv f dom ltb a c b d o g h t' u s v)
        (fun _ _ => False) (State V m))
    (fun _ _ => False) (State M n).
Proof.
  intros E tk tv f dom ltb a c b d o g h t u M n V m i z w
    [AB [CD [Both [[T B Live L] [U _ Other Map]]]]] C.
  destruct (mapped_agreement _ _ _ _ _ _ _ _ _ _ _ _ _ T C L) as (k & y & R & _).
  destruct (mapped_tables _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ w T C R L)
    as (M' & V' & t' & xs & ys & A & W & New & Same & Lookup & Size & Old & Rows & _).
  eapply wp_store; [exact A|]. split; [reflexivity|]. eapply wp_store; [exact W|].
  split; [reflexivity|]. exists t', xs, k, y, ys. split; [exact Same|].
  split; [exact Size|]. split; [exact Old|]. split; [exact Rows|].
  pose proof (owner_apart E tk tv _ _ _ _ _ _ _ T U (ex_intro _ f Both) AB) as Apart.
  pose proof (below_assign _ _ _ _ _ B A) as B'.
  split; [exact AB|]. split; [exact CD|]. split; [rewrite Same; exact Both|]. split.
  - constructor; [exact New|exact B'|rewrite Same; exact Live|exact Lookup].
  - constructor; [|exact B'|exact Other|].
    + eapply table_frame; [exact U|]. intros x I. apply (assign_other _ _ _ _ _ A).
      change (x <> z). intros ->. apply (Apart z I). right. exact (nth_error_In _ _ C).
    + cbn [memory]. rewrite (assign_other _ _ _ _ _ W); [exact Map|].
      change (d <> c). congruence.
Qed.

(* Start with a captured source invocation. Derive a checker replay on
   every normal return. A throwing source invocation keeps its heap. *)
Theorem borrowed_replay : forall E tk tv f dom less ltb a c b d o g h t u M n V m q x xv,
  steady less -> strict_weak dom less ltb ->
  (forall y, dom y -> native_key tk y) ->
  paired_tables E tk tv f dom ltb a c b d o g h t u (State M n) (State V m) ->
  In (q,x) (borrowed_keys u) -> blank kernel_layout 8 tv = Some xv ->
  wp (table_run E tk tv less tb_subscript [RLoc (at_cell a); RLoc q])
    (fun s r => n <= next s /\ exists F i found z,
      subscript_at E dom ltb less M a t x xv n s r (State V m) i found /\
      r = RLoc (node_mapped z) /\ replay_for E n m found z F /\
      wp (map_subscript F kernel_layout less (at_cell c) x)
        (fun v y => result_for E F dom ltb tk tv a c o g t M n V m x xv s r v y /\
          table_rep E tk tv f dom ltb b d o h u s v)
        (fun _ _ => False) (State V m))
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E tk tv f dom less ltb a c b d o g h t u M n V m q x xv St SW Typed
    [AB [CD [Placed [[T B D L] [U _ Du Lu]]]]] InU Blank.
  pose proof (owner_apart E tk tv _ _ _ _ _ _ _ T U (ex_intro _ f Placed) AB) as Apart.
  pose proof (borrowed_external _ _ _ _ _ _ _ _ U Apart Typed) as Keys.
  apply Forall_forall with (x := (q,x)) in Keys; [|exact InU].
  destruct Keys as (Read & Away & Dx & Key).
  eapply wp_mono; [exact (placed_subscript E tk tv less St M n a t dom ltb q x xv SW T B
    (ex_intro _ f D) Dx Key Read Blank Away)| |].
  - intros s r Post. split; [exact (proj1 Post)|].
    pose proof (donor_after_subscript E _ _ _ _ _ _ _ _ _ _ _ _ _ Post B U Apart) as Kept.
    destruct (replay_subscript E tk tv dom less ltb a c o g t M n V m x xv s r Key Blank L Post)
      as (F & i & found & z & At & Ret & Replay & Run).
    exists F, i, found, z. split; [exact At|]. split; [exact Ret|]. split; [exact Replay|].
    eapply wp_mono; [exact Run| |auto].
    intros v y Result. split; [exact Result|]. constructor; [exact Kept | exact (proj1 (proj2 Post)) | exact Du |].
    rewrite (donor_lookup E F _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Result CD). exact Lu.
  - intros s e [_ [[Keep [Storage|Copy]]|[_ Bad]]]; [auto| |contradiction].
    destruct Copy as [Storage|[Empty _]]; [auto|].
    pose proof (proj2 (key_storage _ _ Key)). congruence.
Qed.
