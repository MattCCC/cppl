(* The argument can be an lvalue in another object. No evaluation of a
   buffer subscript precedes this push. If capacity suffices the first
   checker tick consumes no source request and the copy may start at once. *)
From Stdlib Require Import String List ZArith Lia.
From CppL Require Import Syntax NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelObjects NativeKernelEncoding NativeKernelTrees NativeKernelInterface NativeKernelChecker
  NativeKernelFrameBuffer NativeKernelFrameBufferGrowth NativeKernelFrameBufferAppend
  NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelFrameBufferIsolation NativeKernelFrameBufferEdits NativeKernelFrameBufferSequence
  NativeKernelFrameBufferShared NativeKernelFrameBufferCopy NativeKernelFrameBufferContext.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition external_order E t n cap start stop i j tail :=
  start <= i /\ i <= j /\ chronological j stop tail /\
  (cap < S n -> (Z.of_nat (S n) <= max_frame (object_size E t))%Z -> i < j).

Lemma external_plan : forall E t m n cap p x start stop o,
  n <= cap -> fits_storage E t cap ->
  append_window E t (object_size E t) cap (S n) (RLoc p) x start stop o ->
  exists i j tail, external_order E t n cap start stop i j tail /\
    (o = None -> fits_storage E t (S n)) /\
    forall f q, covers f m ((i, Some (cap - n)) :: tail) ->
      append_trace (scheduled E f) m t n q x o (S (length tail)).
Proof.
  intros E t m n cap p x start stop o Len Bound [j [a [L [U [Win Copy]]]]].
  destruct (reserve_position E t m n cap (S n) a start j Len Bound Win)
    as [i [B [Range [Time A]]]]. specialize (A 0).
  destruct a as [e|].
  - subst o. exists i, j, []. split.
    + split; [exact B|]. split; [lia|]. split; [exact U|exact Time].
    + split; [discriminate|]. intros f q [F _]. unfold append_trace. rewrite <- reserve_append.
      rewrite (scheduled_request _ _ _ _ _ _ _ _ F).
      destruct (serve _ _ _ _) as [d|]; [exact (conj eq_refl A)|].
      destruct A as [A|[[? [? [_ A]]]|[? [? [_ A]]]]]; discriminate.
  - destruct A as [A|[[? [? [Bad _]]]|[? [? [Bad _]]]]]; [|discriminate|discriminate].
    destruct Copy as [Fit Result].
    destruct (element_events E j stop p x Fit) as [Order Run].
    exists i, j, (copy_events j p x). split.
    + split; [exact B|]. split; [lia|]. split; assumption.
    + split; [intros _; exact (Forall_inv (serve_held _ _ _ _ (eq_sym A)))|].
      intros f q [F Tail]. unfold append_trace. rewrite <- reserve_append.
      rewrite (scheduled_request _ _ _ _ _ _ _ _ F), <- A.
      split; [unfold copy_events; rewrite repeat_length; reflexivity|].
      rewrite (Run _ _ _ Tail). exact Result.
Qed.

Definition external_source E t a p :=
  frame_run E t (object_size E t) fb_push_copy [RLoc (at_cell a); RLoc p].
Definition external_checker E c q :=
  call_method E kernel_layout MPushBack (RLoc (at_cell c)) [RLoc q].

#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments acquire : simpl never.
#[local] Arguments into : simpl never.

Lemma external_copy : forall E V m c g t xs q x o count,
  lookup c V = Some (Cell g (VVec t xs)) -> fetch V q = Some x ->
  copying x <> CopyMoved -> settled kernel_layout t x ->
  append_trace E m t (length xs) q x o count ->
  wp (external_checker E c q)
    (fun u w => o = None /\ u = State (updated V c g t (xs ++ [x])) (m + count) /\ w = RVal VUnit)
    (fun u d => u = State V (m + count) /\ same_allocation o (Some d)) (State V m).
Proof.
  intros E V m c g t xs q x o count L G Ready Sx Trace.
  assert (T : taken (RLoc q) x V V) by (exact (conj G (conj Ready eq_refl))).
  unfold append_trace in Trace. unfold external_checker, call_method. cbn. unfold append. go.
  apply wp_acquire_exact.
  - intros A. rewrite A in Trace. destruct Trace as [-> <-]. go.
    eapply wp_into_indexed; [exact T|exact Sx|intros l Eq R|intros l e Eq _ R].
    + go. eapply wp_store; [eapply assign_cell_bump; exact L|]. go.
      split; [exact R|]. split; [rewrite Nat.add_succ_r, Eq; reflexivity|reflexivity].
    + split; [rewrite Nat.add_succ_r, Eq; reflexivity|left; exact R].
  - intros e A. rewrite A in Trace. destruct Trace as [-> R]. split; [rewrite Nat.add_1_r; reflexivity|exact R].
Qed.

Definition copy_schedule E t n cap start stop events :=
  exists i j tail, events = (i, Some (cap - n)) :: tail /\
    external_order E t n cap start stop i j tail.

Definition extended bs a c t xs cap x :=
  replace_buffer bs a (Buffer c t (xs ++ [x]) (Nat.max cap (S (length xs)))).

(* Fix the new checker heap before choosing the rest of the allocator
   schedule. This allows a later recursive call to contribute its own
   entries to that same schedule. *)
Theorem push_recorded : forall E M n V m bs a c t xs cap p q x,
  below n M -> together E (State M n) (State V m) bs ->
  bs a = Some (Buffer c t xs cap) ->
  fetch M p = Some x -> fetch V q = Some x -> copying x <> CopyMoved ->
  settled kernel_layout t x ->
  wp (external_source E t a p)
    (fun s r => r = RVal VUnit /\ below (next s) (memory s) /\ confined M n a (memory s) /\
      exists es W, copy_schedule E t (length xs) cap n (next s) es /\
        preserved bs V W /\
        together E s (State W (m + length es)) (extended bs a c t xs cap x) /\
        forall f, covers f m es -> wp (external_checker (scheduled E f) c q)
          (fun u w => u = State W (m + length es) /\ w = r)
          (fun _ _ => False) (State V m))
    (fun s d => memory s = M /\
      exists es, copy_schedule E t (length xs) cap n (next s) es /\
        forall f, covers f m es -> wp (external_checker (scheduled E f) c q)
          (fun _ _ => False)
          (fun u e => u = State V (m + length es) /\ same_allocation (Some d) (Some e)) (State V m))
    (State M n).
Proof.
  intros E M n V m bs a c t xs cap p q x B All A P Q Ok Sx.
  pose proof (proj1 All a _ A) as Rep. unfold represents in Rep.
  cbn [vector_cell element_type elements space] in Rep.
  destruct Rep as [Bound [[data H] [g L]]]. cbn [memory] in H, L.
  pose proof (holds_size _ _ _ _ _ _ _ H) as Len.
  eapply wp_mono; [exact (frame_push_copy_indexed E t _ M n a data xs cap p x
    (element_width E t) H B P Ok Sx)| |].
  - intros [N l] r [Win [-> [Time Change]]]. cbn [next memory] in Win, Time, Change.
    destruct (external_plan E t m _ _ _ _ _ _ _ Len Bound Win)
      as [i [j [tail [Order [Fit Run]]]]].
    assert (C : confined M n a N).
    { destruct Change as [[_ ->]|[_ [_ [b [Nb ->]]]]].
      - eapply store_cells; exact H.
      - unfold NativeKernelFrameBuffer.grown. eapply replace_cells; [exact H|lia]. }
    split; [reflexivity|]. split.
    + cbn [memory next]. destruct Change as [[_ ->]|[_ [_ [b [Nb ->]]]]].
      * apply stored_below. eapply below_later; [exact B|lia].
      * rewrite grown_moved_to. eapply relocated_below; [eapply below_later; [exact B|lia]|lia].
    + split; [exact C|]. exists ((i, Some (cap - length xs)) :: tail), (updated V c g t (xs ++ [x])).
      split; [exists i, j, tail; exact (conj eq_refl Order)|].
      assert (Keep : forall z, z <> c -> lookup z (updated V c g t (xs ++ [x])) = lookup z V).
      { intros z Ne. unfold updated. now apply lookup_update_other. }
      split; [intros z Z; apply Keep; exact (Z _ _ A)|].
      split.
      * eapply (shared_update E M n V m bs a _ N l _ _ (xs ++ [x]) (Nat.max cap (S (length xs)))
            B All A); [|exact C|exact Keep].
        split.
        -- specialize (Fit eq_refl). cbn [element_type].
           destruct (Nat.max_spec cap (S (length xs))) as [[_ ->]|[_ ->]]; assumption.
        -- split; [|exists (S g); unfold updated; eapply lookup_update_same; exact L].
           cbn [memory element_type]. destruct Change as [[Lt ->]|[Eq [Mk [b [Nb ->]]]]].
           ++ rewrite Nat.max_l by lia. exists data.
              eapply stored_holds; [exact H|rewrite length_app; cbn; lia|].
              apply Forall_app. split; [exact (holds_elements _ _ _ _ _ _ _ H)|constructor; auto].
           ++ rewrite Nat.max_r by lia. exists (Some b). eapply grown_holds;
                [exact H|exact B|lia|exact Sx|exact Mk].
      * intros f Cover. eapply wp_mono;
          [exact (external_copy _ _ m _ _ _ _ _ _ _ _ L Q Ok Sx (Run f q Cover))| |].
        -- intros u w [_ R]. exact R.
        -- intros u e [_ [Bad|[[? [? [Bad _]]]|[? [? [Bad _]]]]]]; discriminate.
  - intros s d [Win [_ [Eq _]]].
    destruct (external_plan E t m _ _ _ _ _ _ _ Len Bound Win) as [i [j [tail [Order [_ Run]]]]].
    split; [exact Eq|]. exists ((i, Some (cap - length xs)) :: tail).
    split; [exists i, j, tail; exact (conj eq_refl Order)|].
    intros f Cover. eapply wp_mono;
      [exact (external_copy _ _ m _ _ _ _ _ _ _ _ L Q Ok Sx (Run f q Cover))|
       intros ? ? [Bad _]; discriminate|auto].
Qed.

Theorem push_lvalue : forall E M n V m bs a c t xs cap p q x,
  below n M -> together E (State M n) (State V m) bs ->
  bs a = Some (Buffer c t xs cap) ->
  fetch M p = Some x -> fetch V q = Some x -> copying x <> CopyMoved ->
  settled kernel_layout t x ->
  wp (external_source E t a p)
    (fun s r => r = RVal VUnit /\ below (next s) (memory s) /\ confined M n a (memory s) /\
      exists es, copy_schedule E t (length xs) cap n (next s) es /\
        forall f, covers f m es -> wp (external_checker (scheduled E f) c q)
          (fun u w => w = r /\ next u = m + length es /\ preserved bs V (memory u) /\
            together E s u (extended bs a c t xs cap x))
          (fun _ _ => False) (State V m))
    (fun s d => memory s = M /\
      exists es, copy_schedule E t (length xs) cap n (next s) es /\
        forall f, covers f m es -> wp (external_checker (scheduled E f) c q)
          (fun _ _ => False)
          (fun u e => u = State V (m + length es) /\ same_allocation (Some d) (Some e)) (State V m))
    (State M n).
Proof.
  intros E M n V m bs a c t xs cap p q x B All A P Q Ok Sx.
  eapply wp_mono; [exact (push_recorded E M n V m bs a c t xs cap p q x B All A P Q Ok Sx)| |auto].
  intros s r [R [Bound [Cells [es [W [Order [Keep [Next Run]]]]]]]].
  split; [exact R|]. split; [exact Bound|]. split; [exact Cells|]. exists es.
  split; [exact Order|]. intros f Cover. eapply wp_mono; [exact (Run f Cover)| |auto].
  intros u w [-> ->]. split; [reflexivity|]. split; [reflexivity|]. exact (conj Keep Next).
Qed.
