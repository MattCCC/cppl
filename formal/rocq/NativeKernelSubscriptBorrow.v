(* In Builder::subtract the reference used as a key is inside the
   donor. A new node in the receiver cannot displace the donor or
   invalidate its traversal, even if rebalancing changes the root. *)
From Stdlib Require Import List ZArith Lia Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxLogic NativeCxxFrames NativeCxxHeap
  NativeCxxHeapLogic NativeCxxRepresentation NativeKernelProgram NativeKernelFrameBuffer
  NativeKernelOrderedTable NativeKernelOrderedTableEqual NativeKernelOrderedTableRotate
  NativeKernelOrderedTableRemovePure NativeKernelOrderedTableRemoveErase
  NativeKernelOrderedTableStorage NativeKernelOrderedTableInsert NativeKernelOrderedTableEmplace
  NativeKernelOrderedTableSteps NativeKernelOrderedTableHistory NativeKernelOrderedTableKeys
  NativeKernelOrderedTableBorrow NativeKernelSubscriptRows NativeKernelSubscriptStep.
Import ListNotations.
Local Open Scope nat_scope.


Lemma donor_after_subscript : forall E dom less ltb M n a t x xv s r b u,
  subscripted E dom ltb less M a t x xv n s r ->
  below n M -> table_holds dom ltb M b u ->
  (forall z, In z (b :: cells u) -> ~ In z (a :: cells t)) ->
  table_holds dom ltb (memory s) b u.
Proof.
  intros E dom less ltb M n a t x xv s r b u [_ [_ Run]] B U Apart.
  destruct (Run (State M n)) as (i & found & Pos & t' & fresh & T & At & Ret & Effect).
  destruct found.
  - rewrite (proj2 Effect). exact U.
  - destruct Effect as [_ [New [_ [_ [_ Writes]]]]].
    eapply table_frame; [exact U|]. intros z InU.
    assert (Old : z < n).
    { destruct InU as [<-|Cell].
      - destruct (table_object _ _ _ _ _ U) as [g L]. exact (lookup_below _ _ _ _ B L).
      - exact (nodes_cells_below _ _ _ _ _ (table_nodes _ _ _ _ _ U) B Cell). }
    apply Writes. intros [Eq|I]; [lia | exact (Apart z InU I)].
Qed.

Lemma donor_lookup : forall E F dom ltb tk tv a c o g t M n V m x xv s r v w d,
  result_for E F dom ltb tk tv a c o g t M n V m x xv s r v w ->
  c <> d -> lookup d (memory v) = lookup d V.
Proof.
  intros E F dom ltb tk tv a c o g t M n V m x xv s r v w d
    (i & found & t' & z & k & y & _ & _ & _ & _ & _ & _ & _ & _ & Effect) Ne.
  destruct found.
  - destruct Effect as [_ [_ ->]]. reflexivity.
  - destruct Effect as [_ [_ [_ [_ [_ [-> _]]]]]]. cbn [memory].
    apply lookup_update_other. congruence.
Qed.

Theorem subscript_borrowed : forall E tk tv f dom less ltb a c b d o g h t u M n V m q x xv,
  steady less -> strict_weak dom less ltb ->
  (forall y, dom y -> native_key tk y) ->
  paired_tables E tk tv f dom ltb a c b d o g h t u (State M n) (State V m) ->
  In (q,x) (borrowed_keys u) -> blank kernel_layout 8 tv = Some xv ->
  wp (table_run E tk tv less tb_subscript [RLoc (at_cell a); RLoc q])
    (fun s r => n <= next s /\
      wp (map_subscript E kernel_layout less (at_cell c) x)
        (fun v w => subscript_result E dom ltb tk tv a c o g t M n V m x xv s r v w /\
          table_rep E tk tv f dom ltb b d o h u s v)
        (fun v e => row_refusal E tk tv V m v e /\
          table_rep E tk tv f dom ltb b d o h u s v) (State V m))
    (fun s e => memory s = M /\ only_allocation e) (State M n).
Proof.
  intros E tk tv f dom less ltb a c b d o g h t u M n V m q x xv St SW Typed
    [AB [CD [Placed [[T B D L] [U _ Du Lu]]]]] InU Blank.
  pose proof (owner_apart E tk tv _ _ _ _ _ _ _ T U (ex_intro _ f Placed) AB) as Apart.
  pose proof (borrowed_external _ _ _ _ _ _ _ _ U Apart Typed) as Keys.
  apply Forall_forall with (x := (q,x)) in Keys; [|exact InU].
  destruct Keys as (F & Away & Dx & Key).
  eapply wp_mono; [exact (placed_subscript E tk tv less St M n a t dom ltb q x xv SW T B
    (ex_intro _ f D) Dx Key F Blank Away)| |].
  - intros s r Post. split; [exact (proj1 Post)|].
    pose proof (donor_after_subscript E _ _ _ _ _ _ _ _ _ _ _ _ _ Post B U Apart) as Kept.
    eapply wp_mono; [exact (compare_subscript _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Key Blank L Post)| |].
    + intros v w Result. split; [exact Result|]. constructor; [exact Kept | exact (proj1 (proj2 Post)) | exact Du |].
      rewrite (donor_lookup E E _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Result CD). exact Lu.
    + intros v e Fail. split; [exact Fail|]. constructor; [exact Kept | exact (proj1 (proj2 Post)) | exact Du |].
      rewrite (proj1 Fail). exact Lu.
  - intros s e [_ [[Keep [Storage|Copy]]|[_ Bad]]]; [auto| |contradiction].
    destruct Copy as [Storage|[Empty _]]; [auto|].
    pose proof (proj2 (key_storage _ _ Key)). congruence.
Qed.
