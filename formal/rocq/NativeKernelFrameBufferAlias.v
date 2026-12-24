(* push_back(buffer[i]). The reference is obtained by executing operator[]
   and consumed by the same push, including when that push replaces the
   array. A checker reference carries the generation of its vector. *)
From Stdlib Require Import List ZArith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelProgram NativeKernelFrameBuffer NativeKernelFrameBufferAppend
  NativeKernelFrameBufferGrowth NativeKernelFrameBufferSteps NativeKernelFrameBufferHistory
  NativeKernelOrderedTableRotate.
Import ListNotations.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

Definition indexed_copy E t a k :=
  chain (frame_run E t (object_size E t) fb_index [RLoc (at_cell a); RVal (VSize k)])
    (fun r => frame_run E t (object_size E t) fb_push_copy [RLoc (at_cell a); r]).

Definition vector_copy E c k :=
  chain (subscript (RLoc (at_cell c)) (VSize k))
    (fun r => call_method E kernel_layout MPushBack (RLoc (at_cell c)) [r]).

Definition element c g k := extend g (at_cell c) (PIdx k).

Lemma vector_index : forall V m c g t xs k x,
  lookup c V = Some (Cell g (VVec t xs)) -> nth_error xs k = Some x ->
  fetch V (element c g k) = Some x /\
  wp (subscript (RLoc (at_cell c)) (VSize k))
    (fun s r => s = State V m /\ r = RLoc (element c g k)) (fun _ _ => False) (State V m).
Proof.
  intros V m c g t xs k x L N. split.
  - change (fetch V (extend (generation (Cell g (VVec t xs))) (at_cell c) (PIdx k)) = Some x).
    eapply fetch_extend; [exact L|exact (fetch_cell _ _ _ _ L)|exact N].
  - assert (Lt : k < length xs) by (apply nth_error_Some; congruence).
    unfold subscript. rewrite index_size. apply wp_chain_ret. apply wp_chain.
    eapply wp_load; [exact (fetch_cell _ _ _ _ L)|reflexivity|]. cbv beta iota.
    rewrite (proj2 (Nat.ltb_lt _ _) Lt). apply wp_chain. eapply wp_part_at;
      [exact L|reflexivity|]. apply wp_ret. split; reflexivity.
Qed.

Lemma stale_element : forall V c g t xs ys k,
  lookup c V = Some (Cell g (VVec t xs)) ->
  fetch (update c (Cell (S g) (VVec t ys)) V) (element c g k) = None.
Proof.
  intros V c g t xs ys k L. unfold fetch, element, extend.
  cbn [root at_cell]. rewrite (lookup_update_same _ _ _ _ L).
  change ((if Nat.eqb g (S g) then path_get [PIdx k] (VVec t ys) else None) = None).
  now rewrite (proj2 (Nat.eqb_neq g (S g)) ltac:(lia)).
Qed.

(* Only growth retires the original source storage. The checker may
   conservatively retire a reference earlier, even on a push that fits. *)
Lemma grown_retires : forall t w M n a b xs cap fresh x k,
  unique M -> below n M -> n <= fresh -> holds t w M a (Some b) xs cap ->
  fetch (grown t M a (Some b) fresh (xs ++ [x])) (slot b k) = None.
Proof.
  intros t w M n a b xs cap fresh x k U B F H.
  destruct (holds_storage _ _ _ _ _ _ _ H) as [Ne [g L]].
  pose proof (B _ _ L) as Lt. pose proof (remove_cell_gone _ _ _ U (remove_cell_drop _ _ _ L)) as Gone.
  unfold grown, fetch. cbn [root slot]. rewrite lookup_app_new.
  - rewrite lookup_cons_ne by lia. reflexivity.
  - rewrite lookup_put_other by exact Ne. exact Gone.
Qed.

Definition old_slot M b k (xs : list value) cap x :=
  fetch M (slot b k) = if Nat.ltb (length xs) cap then Some x else None.

Lemma pushed_slots : forall E t M n a b xs cap k x N p,
  holds t (object_size E t) M a (Some b) xs cap -> unique M -> below n M ->
  n <= p -> nth_error xs k = Some x ->
  (length xs < cap /\ N = stored t M a (Some b) (xs ++ [x]) cap \/
   length xs = cap /\ (Z.of_nat (S (length xs)) <= max_frame (object_size E t))%Z /\
   exists d, n <= d < p /\ N = grown t M a (Some b) d (xs ++ [x])) ->
  below p N /\ old_slot N b k xs cap x /\
  exists data, holds t (object_size E t) N a data (xs ++ [x]) (Nat.max cap (S (length xs))).
Proof.
  intros E t M n a b xs cap k x N p H U B L At Change.
  assert (Lt : k < length xs) by (apply nth_error_Some; congruence).
  pose proof (holds_elements _ _ _ _ _ _ _ H) as All.
  assert (Sx : settled kernel_layout t x) by
    (eapply Forall_forall; [exact All|eapply nth_error_In; exact At]).
  destruct Change as [[Room ->]|[Eq [Fit [d [Fresh ->]]]]].
  - assert (K : holds t (object_size E t) (stored t M a (Some b) (xs ++ [x]) cap)
        a (Some b) (xs ++ [x]) cap).
    { eapply stored_holds; [exact H|rewrite length_app; cbn; lia|].
      apply Forall_app. split; [exact All|constructor; auto]. }
    split; [unfold stored; apply below_put, below_put; eapply below_later; eauto|].
    split; [|rewrite Nat.max_l by lia; now exists (Some b)].
    unfold old_slot. rewrite (proj2 (Nat.ltb_lt _ _) Room).
    rewrite (holds_element _ _ _ _ _ _ _ k K) by (rewrite length_app; lia).
    now rewrite nth_error_app1 by exact Lt.
  - split.
    + rewrite grown_moved_to. eapply relocated_below; [eapply below_later; eauto|lia].
    + split.
      * unfold old_slot. rewrite (proj2 (Nat.ltb_ge (length xs) cap) ltac:(lia)).
        eapply grown_retires; [exact U|exact B|lia|exact H].
      * rewrite Nat.max_r by lia. exists (Some d). eapply grown_holds; [exact H|exact B|lia|exact Sx|exact Fit].
Qed.

Definition copy_refines E t M n a b V m c g xs cap k x :=
  let q := element c g k in
  let operation i j := vector_copy (frame_view E m i j (length xs) cap) c k in
  let positions s i j :=
    push_positions E t m (length xs) cap (RLoc q) x (S n) (next s) i j in
  wp (indexed_copy E t a k)
    (fun s r => below (next s) (memory s) /\ old_slot (memory s) b k xs cap x /\
       exists i j, positions s i j /\ wp (operation i j)
         (fun u w => r = w /\ w = RVal VUnit /\ fetch (memory u) q = None /\
           buffer_rep E t a c s u (xs ++ [x]) (Nat.max cap (S (length xs))))
         (fun _ _ => False) (State V m))
    (fun s e => memory s = M /\ fetch (memory s) (slot b k) = Some x /\
       exists i j, positions s i j /\ wp (operation i j)
         (fun _ _ => False)
         (fun u d => memory u = V /\ fetch (memory u) q = Some x /\ same_allocation (Some e) (Some d))
         (State V m))
    (State M n).

Theorem indexed_copy_step : forall E t M n a b V m c g xs cap k x,
  unique M -> below n M -> holds t (object_size E t) M a (Some b) xs cap ->
  (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  lookup c V = Some (Cell g (VVec t xs)) ->
  nth_error xs k = Some x -> copying x <> CopyMoved ->
  copy_refines E t M n a b V m c g xs cap k x.
Proof.
  intros E t M n a b V m c g xs cap k x U B H Bound L At Ready.
  pose proof (holds_size _ _ _ _ _ _ _ H) as Len.
  assert (Lt : k < length xs) by (apply nth_error_Some; congruence).
  assert (Word : word k).
  { eapply word_le; [exact (proj1 (holds_word _ _ _ _ _ _ _ (element_width E t) H))|lia]. }
  assert (Sx : settled kernel_layout t x).
  { eapply Forall_forall; [exact (holds_elements _ _ _ _ _ _ _ H)|eapply nth_error_In; exact At]. }
  pose proof (holds_element _ _ _ _ _ _ _ k H Lt) as F. rewrite At in F.
  destruct (vector_index _ m _ _ _ _ _ _ L At) as [G Index].
  assert (T : taken (RLoc (element c g k)) x V V) by (exact (conj G (conj Ready eq_refl))).
  unfold copy_refines, indexed_copy. apply wp_chain.
  eapply wp_mono; [exact (frame_index_counted E t _ M n a (Some b) xs cap k (element_width E t) H B Word)
    | |intros ? ? [_ [_ Bad]]; lia].
  intros s r [-> [d [D [_ ->]]]]. injection D as <-.
  pose proof (below_later n (S n) M B (Nat.le_succ_diag_r n)) as B1.
  eapply wp_mono; [exact (frame_push_copy_indexed E t _ M (S n) a (Some b) xs cap (slot b k) x
    (element_width E t) H B1 F Ready Sx)| |].
  - intros [N p] v [Win [-> [Time Change]]]. cbn [next memory] in Win, Time, Change.
    destruct (pushed_slots E t M (S n) a b xs cap k x N p H U B1 Time At Change)
      as [Below [Old Slots]].
    destruct (append_matches_indexed E t m _ _ false (slot b k) (element c g k) _ _ _ _ Len Bound Win)
      as [i [j [Order [Result|[[? [? [Bad _]]]|[? [? [Bad _]]]]]]]]; [|discriminate|discriminate].
    split; [exact Below|]. split; [exact Old|]. exists i, j. split; [exact Order|].
    unfold vector_copy. apply wp_chain. eapply wp_mono; [exact Index| |intros ? ? []].
    intros z r [-> ->]. eapply push_method; [exact L|exact T|exact Sx|exact I|].
    cbn [argument_at] in Result. rewrite <- Result. intros l Fit.
    split; [reflexivity|]. split; [reflexivity|]. split; [eapply stale_element; exact L|].
    split.
    + cbn [held object_size frame_view] in Fit. destruct (Nat.max_spec cap (S (length xs))) as [[_ ->]|[_ ->]]; assumption.
    + split; [exact Slots|]. exists (S g). eapply lookup_update_same. exact L.
  - intros [N p] e [Win [_ [Same _]]]. cbn [memory next] in Win, Same. subst N.
    destruct (append_matches_indexed E t m _ _ false (slot b k) (element c g k) _ _ _ _ Len Bound Win)
      as [i [j [Order Result]]].
    split; [reflexivity|]. split; [exact F|]. exists i, j. split; [exact Order|].
    unfold vector_copy. apply wp_chain. eapply wp_mono; [exact Index| |intros ? ? []].
    intros z r [-> ->]. eapply push_method; [exact L|exact T|exact Sx|exact I|].
    cbn [argument_at] in Result. destruct (push_result _ _ _ _ _ _) as [f|] eqn:Call.
    + intros l. split; [reflexivity|]. split; [exact G|exact Result].
    + destruct Result as [Bad|[[? [? [_ Bad]]]|[? [? [_ Bad]]]]]; discriminate.
Qed.

(* Construct the initial heaps, with and without a free slot, for either
   allocator policy. No caller-supplied relation between the two runs. *)
Corollary singleton_copy : forall refuse spare,
  let cap := if spare : bool then 2 else 1 in
  let t := RInt (KU 64) in
  let xs := [VSize 7] in
  let M := [(0, Cell 0 (frame (Some 1) 1 cap)); (1, Cell 0 (slots t xs cap))] in
  let V := [(0, Cell 0 (VVec t xs))] in
  copy_refines (example_platform refuse) t M 2 0 1 V 1 0 0 xs cap 0 (VSize 7).
Proof.
  intros refuse spare cap t xs M V. apply indexed_copy_step.
  - unfold unique, M. cbn. repeat constructor; cbn; intuition discriminate.
  - apply below_cons; [apply below_cons; [intros ? ? H; discriminate|lia]|lia].
  - constructor.
    + now exists 0.
    + unfold xs, cap. destruct spare; cbn; lia.
    + unfold cap. destruct spare; vm_compute; discriminate.
    + constructor; [|constructor]. unfold settled. vm_compute. intuition discriminate.
    + split; [discriminate|now exists 0].
  - unfold cap. destruct spare; vm_compute; discriminate.
  - reflexivity.
  - reflexivity.
  - discriminate.
Qed.

(* Once a push has succeeded, a pop removes exactly the appended element.
   It leaves any capacity acquired by the push in place. The checker uses
   the same allocation view for both calls. *)
Definition source_round E t a k :=
  chain (indexed_copy E t a k)
    (fun _ => frame_run E t (object_size E t) fb_pop_back [RLoc (at_cell a)]).
Definition checker_round E c k :=
  chain (vector_copy E c k)
    (fun _ => call_method E kernel_layout MPopBack (RLoc (at_cell c)) []).

Theorem indexed_copy_pop : forall E t M n a b V m c g xs cap k x,
  unique M -> below n M -> holds t (object_size E t) M a (Some b) xs cap ->
  (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  lookup c V = Some (Cell g (VVec t xs)) ->
  nth_error xs k = Some x -> copying x <> CopyMoved ->
  let operation i j := checker_round (frame_view E m i j (length xs) cap) c k in
  wp (source_round E t a k)
    (fun s r => r = RVal VUnit /\ exists i j, S n <= i <= j /\
       wp (operation i j)
         (fun u w => r = w /\ buffer_rep E t a c s u xs (Nat.max cap (S (length xs))))
         (fun _ _ => False) (State V m))
    (fun s e => memory s = M /\ exists i j, S n <= i <= j /\
       wp (operation i j) (fun _ _ => False)
         (fun u d => memory u = V /\ same_allocation (Some e) (Some d)) (State V m))
    (State M n).
Proof.
  intros E t M n a b V m c g xs cap k x U B H Bound L At Ready operation.
  unfold source_round. apply wp_chain.
  eapply wp_mono; [exact (indexed_copy_step E t M n a b V m c g xs cap k x U B H Bound L At Ready)| |].
  - intros [N p] v [_ [_ [i [j [[Lo [Order _]] Check]]]]].
    (* The checker run in the postcondition supplies the representation
       of the source buffer after the push. *)
    destruct Check as [[u w|u e| |] [End Result]]; try contradiction.
    destruct Result as [_ [_ [_ [Fit [[data Source] [h Check]]]]]].
    eapply wp_mono; [exact (frame_pop_back_keeps E t _ N p a data _ _ (element_width E t) Source)|
      |intros ? ? [_ [_ Bad]]; apply app_eq_nil in Bad; destruct Bad; discriminate].
    intros s r [-> [Nonempty After]]. split; [reflexivity|]. exists i, j. split; [auto|].
    unfold operation, checker_round. apply wp_chain.
    exists (Returned u w). split; [exact End|]. destruct u as [W l].
    eapply wp_mono; [eapply vector_pop_back_spec; [exact Check|exact Nonempty]| |intros ? ? []].
    intros z y [-> ->]. split; [reflexivity|]. rewrite removelast_last in After |- *.
    split; [exact Fit|]. split; [now exists data|]. exists (S h). eapply lookup_update_same. exact Check.
  - intros s e [Same [_ [i [j [[Lo [Order _]] Check]]]]]. split; [exact Same|].
    exists i, j. split; [auto|]. unfold operation, checker_round. apply wp_chain.
    eapply wp_mono; [exact Check|intros ? ? []|]. intros u d [Keep [_ Result]]. auto.
Qed.
