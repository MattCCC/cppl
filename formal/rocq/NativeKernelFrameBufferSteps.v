(* One operation on the source heap and on the checker's vector. *)
From Stdlib Require Import ZArith List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxInteger
  NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeKernelProgram NativeCxxLogic NativeCxxHeap NativeCxxHeapLogic
  NativeKernelFrameBuffer NativeKernelFrameBufferAppend NativeKernelFrameBufferGrowth.
Import ListNotations.
Local Open Scope exec_scope.

#[local] Arguments chain : simpl never.
#[local] Arguments ret : simpl never.
#[local] Arguments then_ : simpl never.
#[local] Arguments load : simpl never.
#[local] Arguments store : simpl never.
#[local] Arguments acquire : simpl never.
#[local] Arguments into : simpl never.

(* FrameBuffer uses exact growth, and the heap and checker count different
   local cells. Match one library call using the capacity in the object and
   the allocator at the corresponding heap request. All ABI fields, size
   limits and operand choices come from the original platform. *)
Definition frame_view (E : platform) (m i j n cap : nat) : platform :=
  {| object_size := object_size E; object_alignment := object_alignment E;
     row_size := row_size E; row_alignment := row_alignment E;
     shared_size := shared_size E; shared_alignment := shared_alignment E;
     max_size := max_size E; text_limit := text_limit E; inline_text := inline_text E;
     spare := fun op => if Nat.eqb op m then Z.of_nat (cap - n) else spare E j;
     NativeCxxPlatform.grown := fun op z => if Nat.eqb op m then z else NativeCxxPlatform.grown E j z;
     buffer := fun op => if Nat.eqb op m then true else buffer E j;
     refuses := fun op => if Nat.eqb op m then refuses E i else refuses E j; turn := turn E;
     object_positive := object_positive E; object_aligned := object_aligned E;
     object_multiple := object_multiple E; object_bounded := object_bounded E;
     row_positive := row_positive E; row_aligned := row_aligned E; row_holds := row_holds E;
     shared_positive := shared_positive E; shared_aligned := shared_aligned E;
     max_size_bytes := max_size_bytes E; max_size_distance := max_size_distance E;
     max_size_largest := max_size_largest E; text_limit_bytes := text_limit_bytes E;
     inline_text_fits := inline_text_fits E;
     spare_natural := fun op => ltac:(cbv beta; destruct (Nat.eqb op m); [apply Nat2Z.is_nonneg | apply spare_natural]) |}.

(* C++ can catch bad_array_new_length distinctly from bad_alloc. An explicit
   throw carries no diagnostic pair, unlike a failed request in the checker.
   The checker's vector refuses a count beyond the library's max_size by its
   length. The buffer's own limit is max_frame, which can be more: for a count
   between the two the buffer asks its allocator for more bytes than any object
   can have, and a std::bad_alloc that says so leaves the source where the
   checker's vector throws bad_array_new_length. *)
Definition same_allocation (x y : option exception_kind) : Prop :=
  x = y \/ (exists p q, x = Some (ArrayLengthFailure p) /\ y = Some (ArrayLengthFailure q)) \/
  exists a q, x = Some (StorageFailure (a, difference_max)) /\ y = Some (ArrayLengthFailure (Some q)).

Lemma frame_room : forall E t i j n cap m,
  n <= cap -> (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  room (frame_view E m i j n cap) m t n = Z.of_nat cap.
Proof.
  intros E t i j n cap m N C. unfold room. cbn [spare object_size frame_view]. rewrite Nat.eqb_refl.
  replace (Z.of_nat n + Z.of_nat (cap - n))%Z with (Z.of_nat cap) by lia.
  apply Z.min_l, Z.div_le_lower_bound; [apply object_positive|]. rewrite Z.mul_comm. exact C.
Qed.

Lemma frame_limit : forall E t, (max_size E t <= max_frame (object_size E t))%Z.
Proof.
  intros E t. unfold max_frame. apply Z.min_glb.
  - exact (max_size_distance E t).
  - apply Z.div_le_lower_bound; [apply object_positive|].
    rewrite Z.mul_comm. exact (proj2 (max_size_bytes E t)).
Qed.

Lemma slots_served : forall E t i k,
  (Z.of_nat k <= max_frame (object_size E t))%Z ->
  serve E i 0 [Slots t (object_size E t) (Z.of_nat k)] =
    if (difference_max <? Z.of_nat k * object_size E t)%Z
    then Some (StorageFailure ((Z.of_nat k * object_size E t)%Z, difference_max))
    else if refuses E i 0 (array E t (Z.of_nat k)) then Some AllocationFailure else None.
Proof.
  intros E t i k K. pose proof (object_positive E t) as P.
  assert (B : (Z.of_nat k * object_size E t <= size_max)%Z).
  { unfold max_frame in K. eapply Z.le_trans; [apply Z.mul_le_mono_nonneg_r; [lia | apply (Z.le_trans _ _ _ K (Z.le_min_r _ _))]|].
    rewrite Z.mul_comm. apply Z.mul_div_le. lia. }
  cbn [serve demand_of]. rewrite !(proj2 (Z.ltb_ge _ _)) by nia. reflexivity.
Qed.

Lemma reserve_position : forall E t m n cap k o start stop,
  n <= cap -> (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  reserve_window E t (object_size E t) cap k start stop o ->
  exists i, start <= i /\ (i = start \/ i < stop) /\
    (cap < k -> (Z.of_nat k <= max_frame (object_size E t))%Z -> i < stop) /\
    forall j, same_allocation o (serve (frame_view E m i j n cap) m 0 [Reserve t n (Z.of_nat k)]).
Proof.
  intros E t m n cap k o start stop N C R. unfold reserve_window, slots_window in R.
  destruct (Z.leb_spec (Z.of_nat k) (Z.of_nat cap)) as [Le|Gt].
  - subst o. exists start. split; [lia|]. split; [lia|]. split; [lia|]. intros j. left. cbn [serve demand_of max_size frame_view].
    rewrite frame_room by assumption. pose proof (existing_length E t _ C).
    rewrite (proj2 (Z.ltb_ge _ _)) by lia. rewrite (proj2 (Z.leb_le _ _) Le). reflexivity.
  - destruct (Z.ltb_spec (max_frame (object_size E t)) (Z.of_nat k)) as [Too|Fits].
    + subst o. exists start. split; [lia|]. split; [lia|]. split; [lia|]. intros j. right; left. cbn [serve demand_of max_size frame_view].
      pose proof (frame_limit E t). rewrite (proj2 (Z.ltb_lt _ _)) by lia. cbn [invalid_length buffer frame_view].
      rewrite Nat.eqb_refl. do 2 eexists. split; reflexivity.
    + destruct R as [i [I <-]]. exists i. split; [lia|]. split; [lia|]. split; [lia|]. intros j. rewrite slots_served by exact Fits.
      cbn [serve demand_of max_size frame_view]. rewrite frame_room by assumption.
      destruct (Z.ltb_spec (max_size E t) (Z.of_nat k)) as [Big|Ok].
      * (* Beyond the library's limit and within the buffer's: the allocator is
           asked for more than any object can have, the vector asks nothing. *)
        assert (Out : (difference_max < Z.of_nat k * object_size E t)%Z).
        { apply Z.nle_gt. intros B. pose proof (existing_length E t _ B). lia. }
        rewrite (proj2 (Z.ltb_lt _ _) Out). right; right. cbn [invalid_length buffer frame_view].
        rewrite Nat.eqb_refl. do 2 eexists. split; reflexivity.
      * rewrite (proj2 (Z.leb_gt _ _)) by lia.
        unfold capacity_for. cbn [NativeCxxPlatform.grown refuses frame_view].
        rewrite Nat.eqb_refl. rewrite Z.min_l by lia. rewrite Z.max_id. left. reflexivity.
Qed.

Lemma reserve_matches_indexed : forall E t m n cap k o start stop,
  n <= cap -> (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  start < stop -> reserve_window E t (object_size E t) cap k start stop o ->
  exists i, start <= i < stop /\ forall j, same_allocation o (serve (frame_view E m i j n cap) m 0 [Reserve t n (Z.of_nat k)]).
Proof.
  intros E t m n cap k o start stop N C Span R.
  destruct (reserve_position E t m n cap k o start stop N C R) as [i [L [D [_ S]]]].
  exists i. split; [lia|exact S].
Qed.

Lemma reserve_matches : forall E t m n cap k o,
  n <= cap -> (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  reserve_result E t (object_size E t) cap k o ->
  exists i, forall j, same_allocation o (serve (frame_view E m i j n cap) m 0 [Reserve t n (Z.of_nat k)]).
Proof.
  intros E t m n cap k o N C R.
  assert (W : exists stop, reserve_window E t (object_size E t) cap k 0 (S stop) o).
  { unfold reserve_window, slots_window. unfold reserve_result, slots_result in R.
    destruct (Z.of_nat k <=? Z.of_nat cap)%Z; [now exists 0|].
    destruct (max_frame (object_size E t) <? Z.of_nat k)%Z; [now exists 0|].
    destruct R as [i D]. exists i, i. split; [lia|exact D]. }
  destruct W as [stop W].
  destruct (reserve_matches_indexed E t m n cap k o 0 (S stop) N C ltac:(lia) W) as [i [_ D]].
  now exists i.
Qed.

Lemma view_copy : forall E m i j n cap ds part,
  serve (frame_view E m i j n cap) (S m) part ds = serve E j part ds.
Proof.
  intros E m i j n cap ds. induction ds as [|d ds IH]; intros part; [reflexivity|].
  assert (N : Nat.eqb (S m) m = false) by (apply Nat.eqb_neq; lia).
  assert (R : demand_of (frame_view E m i j n cap) (S m) d = demand_of E j d).
  { destruct d; unfold demand_of, capacity_for, room, text_room, array;
      cbn [object_size object_alignment max_size spare NativeCxxPlatform.grown frame_view
        row_size row_alignment shared_size shared_alignment text_limit inline_text]; rewrite ?N; reflexivity. }
  cbn [serve]. rewrite R. destruct (demand_of E j d) as [a l | |r]; [|apply IH|].
  - unfold invalid_length. cbn [buffer frame_view]. rewrite N. reflexivity.
  - cbn [refuses frame_view]. rewrite N, IH. reflexivity.
Qed.

Lemma reserve_append : forall E t m n,
  serve E m 0 [Reserve t n (Z.of_nat (S n))] = serve E m 0 [Append t (S n)].
Proof. reflexivity. Qed.

(* A representation is usable for the next operation as well. In
   particular a previously allocated array fits the platform byte bound,
   even when max_size() itself would permit more elements. *)
Definition buffer_rep E t a c (s u : state) xs cap : Prop :=
  (Z.of_nat cap * object_size E t <= difference_max)%Z /\
  (exists data, holds t (object_size E t) (memory s) a data xs cap) /\
  exists g, lookup c (memory u) = Some (Cell g (VVec t xs)).

Lemma element_width : forall E t, sizeof_ok (object_size E t).
Proof.
  intros E t. pose proof (object_positive E t). pose proof (object_bounded E t).
  unfold sizeof_ok, difference_max, size_bits in *. lia.
Qed.

Lemma reserve_method : forall E t V m c g xs r k (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  lookup c V = Some (Cell g (VVec t xs)) -> gives V r (VSize k) -> word k ->
  (match serve E m 0 [Reserve t (List.length xs) (Z.of_nat k)] with
   | None => Q (State (update c (Cell (S g) (VVec t xs)) V) (S m)) (RVal VUnit)
   | Some e => X (State V (S m)) e
   end) ->
  wp (call_method E kernel_layout MReserve (RLoc (at_cell c)) [r]) Q X (State V m).
Proof.
  intros E t V m c g xs r k Q X L G K H. unfold call_method. cbn. apply wp_chain.
  eapply wp_read; [exact G | intros ? ? Hx; exact Hx | reflexivity |]. cbn. go.
  rewrite (convert_in_kind (KU 64) (Z.of_nat k)) by (apply in_kind_size; exact K).
  destruct (serve E m 0 [Reserve t (List.length xs) (Z.of_nat k)]) as [e|] eqn:R.
  - eapply (wp_now_raises _ _ (State V (S m)) e); [|exact H].
    intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
  - eapply (wp_now _ _ (State V (S m)) tt).
    + intros d. unfold acquire. cbn [memory next]. rewrite R. reflexivity.
    + go. eapply wp_store; [eapply assign_cell_bump; exact L|]. go. exact H.
Qed.

Theorem reserve_step : forall E t M n a V m c xs cap p r k,
  buffer_rep E t a c (State M n) (State V m) xs cap -> below n M ->
  gives M p (VSize k) -> gives V r (VSize k) -> word k ->
  let operation i := call_method (frame_view E m i (S m) (List.length xs) cap) kernel_layout MReserve (RLoc (at_cell c)) [r] in
  wp (frame_run E t (object_size E t) fb_reserve [RLoc (at_cell a); p])
    (fun s v => exists i, wp (operation i)
      (fun u w => v = w /\ w = RVal VUnit /\ buffer_rep E t a c s u xs (Nat.max cap k))
      (fun _ _ => False) (State V m))
    (fun s e => memory s = M /\ exists i, wp (operation i)
      (fun _ _ => False)
      (fun u f => memory u = V /\ same_allocation (Some e) (Some f)) (State V m))
    (State M n).
Proof.
  intros E t M n a V m c xs cap p r k [C [[data H] [g L]]] B P G K operation. cbn [memory] in H, L.
  pose proof (holds_size _ _ _ _ _ _ _ H) as N.
  eapply wp_mono; [exact (frame_reserve_recorded E t _ M n a data xs cap p k (element_width E t) H B P K)| |].
  - intros s v [R [-> [_ T]]]. destruct (reserve_matches E t m _ _ _ _ N C R) as [i D].
    destruct (D (S m)) as [D'|[[d [f [A _]]]|[d [f [A _]]]]]; [|discriminate|discriminate].
    exists i. unfold operation. eapply reserve_method; [exact L | exact G | exact K|]. rewrite <- D'.
    split; [reflexivity|]. split; [reflexivity|]. unfold buffer_rep. cbn [memory].
    split.
    + pose proof (Forall_inv (serve_held _ _ _ _ (eq_sym D'))) as Bound. cbn [held object_size frame_view] in Bound.
      destruct (Nat.max_spec cap k) as [[_ ->]|[_ ->]]; assumption.
    + split; [|exists (S g); eapply lookup_update_same; exact L].
      destruct T as [[Le ->] | [Lt [Mk [b' [Nb ->]]]]].
      * rewrite Nat.max_l by lia. now exists data.
      * rewrite Nat.max_r by lia. exists (Some b'). eapply moved_to_holds;
          [exact H | exact B | lia | lia | exact Mk | exact (holds_elements _ _ _ _ _ _ _ H)].
  - intros s e [R [_ [Hm _]]]. split; [exact Hm|].
    destruct (reserve_matches E t m _ _ _ _ N C R) as [i D]. specialize (D (S m)). exists i. unfold operation.
    eapply reserve_method; [exact L | exact G | exact K|].
    destruct (serve _ _ _ _) as [f|]; [split; [reflexivity|exact D]|].
    destruct D as [D|[[d [f [_ D]]]|[d [f [_ D]]]]]; discriminate.
Qed.

(* Model the two overloads with the same argument category in each store. *)
Definition argument_at (move : bool) (q : place) := if move then RMove q else RLoc q.
Definition push_function (move : bool) := if move then fb_push_move else fb_push_copy.

Definition push_result E t m n r x :=
  match serve E m 0 [Append t (S n)] with
  | Some e => Some e
  | None => into_result E (S m) r x
  end.

Lemma append_matches : forall E t m n cap move p q x o,
  n <= cap -> (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  append_result E t (object_size E t) cap (S n) (argument_at move p) x o ->
  exists i j, same_allocation o (push_result (frame_view E m i j n cap) t m n (argument_at move q) x).
Proof.
  intros E t m n cap move p q x o N C [a [R H]].
  destruct (reserve_matches E t m _ _ _ _ N C R) as [i D]. exists i.
  destruct a as [e|].
  - subst o. exists 0. specialize (D 0). rewrite reserve_append in D.
    unfold push_result. destruct (serve _ _ _ _); [exact D|].
    destruct D as [D|[[d [f [_ D]]]|[d [f [_ D]]]]]; discriminate.
  - destruct H as [j <-]. exists j. specialize (D j). rewrite reserve_append in D.
    destruct D as [D | [[d [f [A _]]]|[d [f [A _]]]]]; [|discriminate|discriminate].
    unfold push_result. rewrite <- D. left. destruct move; cbn [argument_at into_result]; [reflexivity|].
    rewrite view_copy. reflexivity.
Qed.

(* The counters are positions in the source call. Only a growth request
   needs a position strictly before element construction. Only a copy
   that asks for storage consumes the second position. *)
Definition push_positions E t m n cap r x start stop i j :=
  start <= i /\ i <= j /\ j <= stop /\
  (cap < S n -> (Z.of_nat (S n) <= max_frame (object_size E t))%Z -> i < j) /\
  (serve (frame_view E m i j n cap) m 0 [Append t (S n)] = None -> j + copy_tick r x <= stop).

Lemma append_matches_indexed : forall E t m n cap move p q x o start stop,
  n <= cap -> (Z.of_nat cap * object_size E t <= difference_max)%Z ->
  append_window E t (object_size E t) cap (S n) (argument_at move p) x start stop o ->
  exists i j, push_positions E t m n cap (argument_at move q) x start stop i j /\
    same_allocation o (push_result (frame_view E m i j n cap) t m n (argument_at move q) x).
Proof.
  intros E t m n cap move p q x o start stop N C [j [a [L [U [R A]]]]].
  destruct (reserve_position E t m n cap (S n) a start j N C R) as [i [B [D [Time Match]]]].
  specialize (Match j). rewrite reserve_append in Match. exists i, j.
  unfold push_positions. split.
  - split; [exact B|]. split; [lia|]. split; [exact U|]. split; [exact Time|].
    intros Alloc. rewrite Alloc in Match. destruct Match as [->|[[d [f [_ Bad]]]|[d [f [_ Bad]]]]]; [|discriminate|discriminate].
    destruct A as [Fit _]. destruct move; exact Fit.
  - unfold push_result. destruct a as [e|].
    + subst o. destruct (serve _ _ _ _); [exact Match|].
      destruct Match as [Bad|[[d [f [_ Bad]]]|[d [f [_ Bad]]]]]; discriminate.
    + destruct A as [_ <-]. destruct Match as [Eq|[[d [f [Bad _]]]|[d [f [Bad _]]]]]; [|discriminate|discriminate].
      rewrite <- Eq. left. destruct move; cbn [argument_at into_result]; [reflexivity|].
      rewrite view_copy. reflexivity.
Qed.

Lemma push_method : forall E t V m c g xs r x V1 (Q : state -> rv -> Prop) (X : state -> exception_kind -> Prop),
  lookup c V = Some (Cell g (VVec t xs)) -> taken r x V V1 -> settled kernel_layout t x ->
  keeps r c None ->
  (match push_result E t m (List.length xs) r x with
   | None => forall k, held E (Append t (S (List.length xs))) ->
       Q (State (update c (Cell (S g) (VVec t (xs ++ [x]))) V1) k) (RVal VUnit)
   | Some e => forall k, X (State V k) e
   end) ->
  wp (call_method E kernel_layout MPushBack (RLoc (at_cell c)) [r]) Q X (State V m).
Proof.
  intros E t V m c g xs r x V1 Q X L T Sx K H. unfold push_result in H.
  unfold call_method. cbn. unfold append. go.
  apply wp_acquire_exact.
  - intros A. rewrite A in H. go.
    eapply wp_into_recorded; [exact T | exact Sx | intros k _ R | intros k e _ _ R]; rewrite R in H.
    + go. eapply wp_store; [eapply assign_cell_bump; rewrite (proj1 (taken_keeps _ _ _ _ _ _ T K)); exact L |].
      go. apply H. exact (Forall_inv (serve_held _ _ _ _ A)).
    + apply H.
  - intros e A. rewrite A in H. apply H.
Qed.

Lemma pushed_indexed : forall E t M n a data xs cap move p x M1,
  holds t (object_size E t) M a data xs cap -> below n M ->
  taken (argument_at move p) x M M1 -> settled kernel_layout t x -> keeps (argument_at move p) a data ->
  wp (frame_run E t (object_size E t) (push_function move) [RLoc (at_cell a); argument_at move p])
     (fun s v => append_window E t (object_size E t) cap (S (List.length xs)) (argument_at move p) x n (next s) None /\
        v = RVal VUnit /\ exists d, holds t (object_size E t) (memory s) a d (xs ++ [x]) (Nat.max cap (S (List.length xs))))
     (fun s e => append_window E t (object_size E t) cap (S (List.length xs)) (argument_at move p) x n (next s) (Some e) /\
        memory s = M) (State M n).
Proof.
  intros E t M n a data xs cap move p x M1 H B T Sx K.
  destruct (taken_keeps _ _ _ _ _ _ T K) as [LA LB].
  pose proof (holds_moved _ _ _ _ _ _ _ _ H LA LB) as H1. pose proof (taken_below _ _ _ _ _ T B) as B1.
  destruct move.
  1: eapply wp_mono; [exact (frame_push_move_indexed E t _ M n a data xs cap p x M1 (element_width E t) H B T Sx K)| |].
  3: destruct T as [F [C ->]];
     eapply wp_mono; [exact (frame_push_copy_indexed E t _ M n a data xs cap p x (element_width E t) H B F C Sx)| |].
  all: try solve [intros s e [R [_ [Hm _]]]; split; assumption].
  all: intros s v [R [-> [_ Tm]]]; split; [exact R|]; split; [reflexivity|].
  all: destruct Tm as [[Lt ->] | [Eq [Mk [b' [Nb ->]]]]].
  1,3: rewrite Nat.max_l by lia; exists data; eapply stored_holds;
    [exact H1 | rewrite length_app; cbn; lia |
     apply Forall_app; split; [exact (holds_elements _ _ _ _ _ _ _ H) | constructor; auto]].
  all: rewrite Nat.max_r by lia; exists (Some b'); eapply grown_holds; [exact H1 | exact B1 | lia | exact Sx | exact Mk].
Qed.

Lemma pushed : forall E t M n a data xs cap move p x M1,
  holds t (object_size E t) M a data xs cap -> below n M ->
  taken (argument_at move p) x M M1 -> settled kernel_layout t x -> keeps (argument_at move p) a data ->
  wp (frame_run E t (object_size E t) (push_function move) [RLoc (at_cell a); argument_at move p])
     (fun s v => append_result E t (object_size E t) cap (S (List.length xs)) (argument_at move p) x None /\
        v = RVal VUnit /\ exists d, holds t (object_size E t) (memory s) a d (xs ++ [x]) (Nat.max cap (S (List.length xs))))
     (fun s e => append_result E t (object_size E t) cap (S (List.length xs)) (argument_at move p) x (Some e) /\
        memory s = M) (State M n).
Proof.
  intros E t M n a data xs cap move p x M1 H B T Sx K.
  eapply wp_mono; [exact (pushed_indexed E t M n a data xs cap move p x M1 H B T Sx K)| |].
  all: intros s v [R P]; split; [eapply append_window_result; exact R|exact P].
Qed.

Theorem push_step_indexed : forall E t M n a V m c xs cap move p q x M1 V1,
  buffer_rep E t a c (State M n) (State V m) xs cap -> below n M ->
  taken (argument_at move p) x M M1 -> taken (argument_at move q) x V V1 ->
  settled kernel_layout t x ->
  (forall data, holds t (object_size E t) M a data xs cap -> keeps (argument_at move p) a data) ->
  keeps (argument_at move q) c None ->
  let operation i j := call_method (frame_view E m i j (List.length xs) cap) kernel_layout
    MPushBack (RLoc (at_cell c)) [argument_at move q] in
  wp (frame_run E t (object_size E t) (push_function move) [RLoc (at_cell a); argument_at move p])
    (fun s v => exists i j,
      push_positions E t m (List.length xs) cap (argument_at move q) x n (next s) i j /\
      wp (operation i j)
      (fun u w => v = w /\ w = RVal VUnit /\
         (exists g, lookup c V = Some (Cell g (VVec t xs)) /\
           memory u = update c (Cell (S g) (VVec t (xs ++ [x]))) V1) /\
         buffer_rep E t a c s u (xs ++ [x]) (Nat.max cap (S (List.length xs))))
      (fun _ _ => False) (State V m))
    (fun s e => memory s = M /\ exists i j,
      push_positions E t m (List.length xs) cap (argument_at move q) x n (next s) i j /\
      wp (operation i j)
      (fun _ _ => False)
      (fun u f => memory u = V /\ same_allocation (Some e) (Some f)) (State V m))
    (State M n).
Proof.
  intros E t M n a V m c xs cap move p q x M1 V1 [C [[data H] [g L]]] B T U Sx A K operation.
  cbn [memory] in H, L. pose proof (holds_size _ _ _ _ _ _ _ H) as N.
  eapply wp_mono; [exact (pushed_indexed E t M n a data xs cap move p x M1 H B T Sx (A data H))| |].
  - intros s v [R [-> [d D]]].
    destruct (append_matches_indexed E t m _ _ _ _ q _ _ _ _ N C R) as [i [j [Order [Z|[[b [f [Bad _]]]|[b [f [Bad _]]]]]]]]; [|discriminate|discriminate].
    exists i, j. split; [exact Order|]. unfold operation. eapply push_method; [exact L | exact U | exact Sx | exact K|]. rewrite <- Z.
    intros k Bound. split; [reflexivity|]. split; [reflexivity|]. split; [exists g; split; [exact L|reflexivity]|].
    unfold buffer_rep. cbn [memory]. split.
    + cbn [held object_size frame_view] in Bound. destruct (Nat.max_spec cap (S (List.length xs))) as [[_ ->]|[_ ->]]; assumption.
    + split; [now exists d|]. exists (S g). eapply lookup_update_same.
      rewrite (proj1 (taken_keeps _ _ _ _ _ _ U K)). exact L.
  - intros s e [R Hm]. split; [exact Hm|].
    destruct (append_matches_indexed E t m _ _ _ _ q _ _ _ _ N C R) as [i [j [Order D]]]. exists i, j. split; [exact Order|]. unfold operation.
    eapply push_method; [exact L | exact U | exact Sx | exact K|].
    destruct (push_result _ _ _ _ _ _) as [f|]; [intros; split; [reflexivity|exact D]|].
    destruct D as [D|[[d [f [_ D]]]|[d [f [_ D]]]]]; discriminate.
Qed.

Theorem push_step : forall E t M n a V m c xs cap move p q x M1 V1,
  buffer_rep E t a c (State M n) (State V m) xs cap -> below n M ->
  taken (argument_at move p) x M M1 -> taken (argument_at move q) x V V1 ->
  settled kernel_layout t x ->
  (forall data, holds t (object_size E t) M a data xs cap -> keeps (argument_at move p) a data) ->
  keeps (argument_at move q) c None ->
  let operation i j := call_method (frame_view E m i j (List.length xs) cap) kernel_layout
    MPushBack (RLoc (at_cell c)) [argument_at move q] in
  wp (frame_run E t (object_size E t) (push_function move) [RLoc (at_cell a); argument_at move p])
    (fun s v => exists i j, wp (operation i j)
      (fun u w => v = w /\ w = RVal VUnit /\
         (exists g, lookup c V = Some (Cell g (VVec t xs)) /\
           memory u = update c (Cell (S g) (VVec t (xs ++ [x]))) V1) /\
         buffer_rep E t a c s u (xs ++ [x]) (Nat.max cap (S (List.length xs))))
      (fun _ _ => False) (State V m))
    (fun s e => memory s = M /\ exists i j, wp (operation i j)
      (fun _ _ => False)
      (fun u f => memory u = V /\ same_allocation (Some e) (Some f)) (State V m))
    (State M n).
Proof.
  intros E t M n a V m c xs cap move p q x M1 V1 R B T U Sx A K operation.
  eapply wp_mono; [exact (push_step_indexed E t M n a V m c xs cap move p q x M1 V1 R B T U Sx A K)| |].
  - intros s v [i [j [_ W]]]. now exists i, j.
  - intros s e [Hm [i [j [_ W]]]]. split; [exact Hm|now exists i, j].
Qed.

Lemma empty_buffer : forall E t M n a g V m c h,
  lookup a M = Some (Cell g (frame None 0 0)) -> lookup c V = Some (Cell h (VVec t [])) ->
  buffer_rep E t a c (State M n) (State V m) [] 0.
Proof.
  intros E t M n a g V m c h F L. unfold buffer_rep. cbn [memory]. split; [unfold difference_max, size_bits; lia|].
  split; [|now exists h]. exists None. constructor;
    [now exists g | reflexivity | apply max_frame_nonneg, element_width | constructor | reflexivity].
Qed.

Theorem size_step : forall E t M n a V m c xs cap,
  buffer_rep E t a c (State M n) (State V m) xs cap ->
  wp (frame_run E t (object_size E t) fb_size [RLoc (at_cell a)])
     (fun s v => s = State M n /\ wp (call_method E kernel_layout MSize (RLoc (at_cell c)) [])
       (fun u w => u = State V m /\ v = w /\ w = RVal (VSize (List.length xs))) (fun _ _ => False) (State V m))
     (fun _ _ => False) (State M n).
Proof.
  intros E t M n a V m c xs cap [_ [[d H] [g L]]]. cbn [memory] in H, L.
  eapply wp_mono; [exact (frame_size_spec E t _ M n a d xs cap (element_width E t) H)| |intros ? ? []].
  intros s v [-> ->]. split; [reflexivity|]. eapply wp_mono; [exact (vector_size_spec E kernel_layout V m c g t xs L)| |auto].
  intros u w [-> ->]. auto.
Qed.

Theorem pop_step : forall E t M n a V m c xs cap,
  buffer_rep E t a c (State M n) (State V m) xs cap -> xs <> [] ->
  wp (frame_run E t (object_size E t) fb_pop_back [RLoc (at_cell a)])
     (fun s v => wp (call_method E kernel_layout MPopBack (RLoc (at_cell c)) [])
       (fun u w => v = w /\ buffer_rep E t a c s u (removelast xs) cap) (fun _ _ => False) (State V m))
     (fun _ _ => False) (State M n).
Proof.
  intros E t M n a V m c xs cap [C [[d H] [g L]]] N. cbn [memory] in H, L.
  eapply wp_mono; [exact (frame_pop_back_keeps E t _ M n a d xs cap (element_width E t) H)| |intros ? ? [_ [_ Bad]]; contradiction].
  intros s v [-> [_ T]]. eapply wp_mono; [exact (vector_pop_back_spec E kernel_layout V m c g t xs L N)| |auto].
  intros u w [-> ->]. split; [reflexivity|]. unfold buffer_rep. cbn [memory]. split; [exact C|].
  split; [now exists d|]. exists (S g). eapply lookup_update_same. exact L.
Qed.

Theorem clear_step : forall E t M n a V m c xs cap,
  buffer_rep E t a c (State M n) (State V m) xs cap ->
  wp (frame_run E t (object_size E t) fb_clear [RLoc (at_cell a)])
     (fun s v => wp (call_method E kernel_layout MClear (RLoc (at_cell c)) [])
       (fun u w => v = w /\ buffer_rep E t a c s u [] cap) (fun _ _ => False) (State V m))
     (fun _ _ => False) (State M n).
Proof.
  intros E t M n a V m c xs cap [C [[d H] [g L]]]. cbn [memory] in H, L.
  eapply wp_mono; [exact (frame_clear_keeps E t _ M n a d xs cap (element_width E t) H)| |auto].
  intros s v [-> T]. eapply wp_mono; [exact (vector_clear_spec E kernel_layout V m c g t xs L)| |auto].
  intros u w [-> ->]. split; [reflexivity|]. unfold buffer_rep. cbn [memory]. split; [exact C|].
  split; [now exists d|]. exists (S g). eapply lookup_update_same. exact L.
Qed.
