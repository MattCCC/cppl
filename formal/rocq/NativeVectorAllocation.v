(* Vector storage and C++ object lifetime over NativeAllocatorBridge. A buffer
   carries only the live vector entries; spare capacity is raw reserved space.
   No read of an unconstructed entry is an operation on the abstract vector.
   A successful growth first constructs a new buffer and retires the old one.
   This is a platform-contract model, not verified libc++/libstdc++ source. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess
  NativeAllocatorBridge NativeContainers NativeVectorCursor.
Import ListNotations.
Local Open Scope nat_scope.

Record allocated_vector (A : Type) := {
  av_values : vector_state A;
  av_owner : option nat;
  av_heap : laid_memory (vector_state A)
}.
Arguments av_values {A} _.
Arguments av_owner {A} _.
Arguments av_heap {A} _.
(* Every occupied slot of this private arena belongs to this vector. Merely
   describing its current owner is insufficient: an orphaned old buffer
   would otherwise satisfy the representation invariant. *)
Definition exclusive_vector_buffer {A} (v : allocated_vector A) : Prop :=
  forall i p, slots (laid_heap (av_heap v)) i = Some p -> av_owner v = Some i.
Definition vector_allocation_wf {A} abi tag (v : allocated_vector A) : Prop :=
  vector_wf (av_values v) /\ laid_wf (av_heap v) /\
  laid_limit (av_heap v) = abi_address_limit abi /\
  (match av_owner v with
  | None => vector_capacity (av_values v) = 0
  | Some owner => 0 < vector_capacity (av_values v) /\ allocation_fits abi (vector_capacity (av_values v)) /\
      exists token base, owns (laid_heap (av_heap v)) owner token /\
        cells (laid_heap (av_heap v)) token = Some (av_values v) /\
        laid_layout (av_heap v) token = Some (allocation_layout abi (vector_capacity (av_values v)) base tag)
  end) /\ exclusive_vector_buffer v.
Definition allocated_empty {A} abi identity : allocated_vector A :=
  {| av_values := vector_empty identity; av_owner := None; av_heap := laid_empty (abi_address_limit abi) |}.
Theorem allocated_empty_wf : forall A abi tag identity,
  @vector_allocation_wf A abi tag (allocated_empty abi identity).
Proof.
  intros. split; [apply vector_empty_wf|]. split; [apply laid_empty_wf|].
  split; [reflexivity|]. split; [reflexivity|].
  unfold exclusive_vector_buffer. intros i p E. discriminate E.
Qed.

(* The allocation primitive creates exactly one new owner and cannot
   synthesize other occupied slots. The relocation primitive removes the
   old owner only after constructing the fresh one. *)
Lemma allocate_buffer_slot_origin : forall A abi n base tag fresh (x : A) f s t,
  allocate_buffer abi n base tag fresh x f s = Returned t tt ->
  forall i p, slots (laid_heap t) i = Some p ->
    i = fresh \/ slots (laid_heap s) i = Some p.
Proof.
  intros A abi n base tag fresh x f s t E i p Live.
  unfold allocate_buffer in E. destruct (slots (laid_heap s) fresh); [discriminate|].
  destruct f; [discriminate|]. destruct (allocation_placement abi n base tag s); [|discriminate].
  inversion E; subst t. destruct (Nat.eq_dec i fresh) as [->|N]; [now left|right].
  cbn [laid_allocate laid_heap allocate slots] in Live. now rewrite update_other in Live.
Qed.
Lemma relocate_buffer_slot_origin : forall A abi n base tag old fresh (x : A) f s t,
  relocate_buffer abi n base tag old fresh x f s = Returned t tt ->
  forall i p, slots (laid_heap t) i = Some p ->
    i = fresh \/ (i <> old /\ slots (laid_heap s) i = Some p).
Proof.
  intros A abi n base tag old fresh x f s t E i p Live.
  unfold relocate_buffer in E. destruct (slots (laid_heap s) old) as [[token|]|]; try discriminate.
  destruct (old =? fresh); [discriminate|].
  destruct (allocate_buffer abi n base tag fresh x f s) as [u []|u ex| |] eqn:B; try discriminate.
  unfold laid_destroy in E. destruct (slots (laid_heap u) old); [|discriminate].
  inversion E; subst t. cbn [laid_heap laid_drop] in Live.
  assert (N : i <> old).
  { intro K. subst i. rewrite drop_slot_same in Live. discriminate. }
  rewrite drop_slot_other in Live by exact N.
  destruct (allocate_buffer_slot_origin A abi n base tag fresh x f s u B i p Live) as [K|K]; auto.
Qed.
Lemma update_buffer_slots : forall A (s : laid_memory A) token x i,
  slots (laid_heap (update_buffer s token x)) i = slots (laid_heap s) i.
Proof. reflexivity. Qed.
Lemma exclusive_buffer_allocation : forall A abi tag (v : allocated_vector A) next base fresh t,
  exclusive_vector_buffer v -> av_owner v = None ->
  allocate_buffer abi (vector_capacity next) base tag fresh next None (av_heap v) = Returned t tt ->
  exclusive_vector_buffer {| av_values := next; av_owner := Some fresh; av_heap := t |}.
Proof.
  intros A abi tag v next base fresh t Only Empty E i p Live.
  cbn [av_heap av_owner] in *.
  destruct (allocate_buffer_slot_origin _ _ _ _ _ _ _ _ _ _ E i p Live) as [->|Old]; [reflexivity|]. specialize (Only i p Old). congruence.
Qed.
Lemma exclusive_buffer_relocation : forall A abi tag (v : allocated_vector A) next base fresh old t,
  exclusive_vector_buffer v -> av_owner v = Some old ->
  relocate_buffer abi (vector_capacity next) base tag old fresh next None (av_heap v) = Returned t tt ->
  exclusive_vector_buffer {| av_values := next; av_owner := Some fresh; av_heap := t |}.
Proof.
  intros A abi tag v next base fresh old t Only Owner E i p Live.
  cbn [av_heap av_owner] in *.
  destruct (relocate_buffer_slot_origin _ _ _ _ _ _ _ _ _ _ _ E i p Live) as [->|[N Old]]; [reflexivity|]. specialize (Only i p Old). congruence.
Qed.

(* Preserve actual storage when the vector operation preserves capacity and
   epoch. Use a fresh owner on growth, with the old owner still live while
   allocation and construction take place. *)
Definition commit_vector {A} abi tag (v : allocated_vector A) (next : vector_state A) base fresh
    : outcome (allocated_vector A) unit :=
  let old := av_values v in
  let h := av_heap v in
  if (vector_epoch old =? vector_epoch next) && (vector_capacity old =? vector_capacity next) then
    match av_owner v with
    | None => Returned {| av_values := next; av_owner := None; av_heap := h |} tt
    | Some owner => match slots (laid_heap h) owner with
      | Some (Some token) => Returned {| av_values := next; av_owner := Some owner;
                                        av_heap := update_buffer h token next |} tt
      | _ => Undefined end end
  else
    match (match av_owner v with
      | None => allocate_buffer abi (vector_capacity next) base tag fresh next None h
      | Some owner => relocate_buffer abi (vector_capacity next) base tag owner fresh next None h
      end) with
    | Returned t _ => Returned {| av_values := next; av_owner := Some fresh; av_heap := t |} tt
    | Raised _ ex => Raised v ex | Undefined => Undefined | Terminated => Terminated end.

Lemma allocated_commit_failure : forall A abi tag (v : allocated_vector A) next base fresh t ex,
  commit_vector abi tag v next base fresh = Raised t ex -> t = v.
Proof.
  intros. unfold commit_vector in H. destruct (_ && _).
  - destruct (av_owner v) as [o|]; [destruct (slots (laid_heap (av_heap v)) o) as [[p|]|]|]; discriminate.
  - destruct (av_owner v) as [o|].
    + destruct (relocate_buffer abi (vector_capacity next) base tag o fresh next None (av_heap v)); congruence.
    + destruct (allocate_buffer abi (vector_capacity next) base tag fresh next None (av_heap v)); congruence.
Qed.
Lemma allocated_commit_values : forall A abi tag (v : allocated_vector A) next base fresh t,
  commit_vector abi tag v next base fresh = Returned t tt -> av_values t = next.
Proof.
  intros. unfold commit_vector in H. destruct (_ && _).
  - destruct (av_owner v) as [o|]; [destruct (slots (laid_heap (av_heap v)) o) as [[p|]|]|]; try discriminate; inversion H; reflexivity.
  - destruct (av_owner v) as [o|].
    + destruct (relocate_buffer abi (vector_capacity next) base tag o fresh next None (av_heap v)); try discriminate; inversion H; reflexivity.
    + destruct (allocate_buffer abi (vector_capacity next) base tag fresh next None (av_heap v)); try discriminate; inversion H; reflexivity.
Qed.
Theorem allocated_commit_wf : forall A abi tag (v : allocated_vector A) next base fresh t,
  vector_allocation_wf abi tag v -> vector_wf next ->
  (vector_epoch (av_values v) <> vector_epoch next \/ vector_capacity (av_values v) <> vector_capacity next ->
   0 < vector_capacity next) ->
  commit_vector abi tag v next base fresh = Returned t tt -> vector_allocation_wf abi tag t.
Proof.
  intros A abi tag v next base fresh t [V [W [Lim [Rep Only]]]] Next Positive E.
  unfold commit_vector in E.
  destruct ((vector_epoch (av_values v) =? vector_epoch next) &&
            (vector_capacity (av_values v) =? vector_capacity next)) eqn:Same.
  - apply andb_true_iff in Same as [_ Cap]. apply Nat.eqb_eq in Cap.
    destruct (av_owner v) as [owner|] eqn:Owner; try rewrite Owner in Rep.
    + destruct Rep as [P [F [token [base0 [O [Read Layout]]]]]].
      unfold owns in O. rewrite O in E. inversion E; subst t.
      split; [exact Next|]. split; [eapply update_buffer_wf; eauto|].
      split; [exact Lim|]. split.
      * cbn [av_owner av_values av_heap]. rewrite <- Cap.
        split; [exact P|]. split; [exact F|]. exists token,base0.
        split; [exact O|]. split; [apply update_same|exact Layout].
      * unfold exclusive_vector_buffer in *. cbn [av_heap av_owner]. intros i p Live.
        rewrite update_buffer_slots in Live. specialize (Only i p Live). congruence.
    + inversion E; subst t. split; [exact Next|]. split; [exact W|]. split; [exact Lim|].
      split; [cbn [av_owner av_values]; congruence|].
      unfold exclusive_vector_buffer in *. intros i p Live.
      cbn [av_heap av_owner] in *. specialize (Only i p Live). congruence.
  - assert (P : 0 < vector_capacity next).
    { apply Positive. apply andb_false_iff in Same as [B|B]; apply Nat.eqb_neq in B; auto. }
    destruct (av_owner v) as [owner|] eqn:Owner; try rewrite Owner in Rep.
    + destruct Rep as [_ [_ [token [base0 [O [Read Layout]]]]]].
      destruct (relocate_buffer abi (vector_capacity next) base tag owner fresh next None (av_heap v))
        as [u []|u ex| |] eqn:R; try discriminate. inversion E; subst t.
      pose proof (relocate_buffer_success _ _ _ _ _ _ _ _ _ _ _ _ W O R) as [U [_ [Read' [_ New]]]].
      pose proof (relocate_buffer_new_layout _ _ _ _ _ _ _ _ _ _ _ _ W O R) as [L F].
      assert (Limit : laid_limit u = abi_address_limit abi).
      { unfold relocate_buffer in R. unfold owns in O. rewrite O in R.
        destruct (owner =? fresh); [discriminate|].
        unfold allocate_buffer in R. destruct (slots (laid_heap (av_heap v)) fresh); [discriminate|].
        destruct (allocation_placement abi (vector_capacity next) base tag (av_heap v)); [|discriminate].
        unfold laid_destroy in R. destruct (slots (laid_heap (laid_allocate (av_heap v) fresh next
          (allocation_layout abi (vector_capacity next) base tag))) owner); [inversion R; exact Lim|discriminate]. }
      split; [exact Next|]. split; [exact U|]. split; [exact Limit|]. split.
      * cbn [av_owner av_values av_heap]. split; [exact P|]. split; [exact F|].
        exists (next_address (laid_heap (av_heap v))),base.
        split; [exact New|]. split; [unfold read_owned in Read'; unfold owns in New; now rewrite New in Read'|exact L].
      * eapply exclusive_buffer_relocation; eauto.
    + destruct (allocate_buffer abi (vector_capacity next) base tag fresh next None (av_heap v))
        as [u []|u ex| |] eqn:R; try discriminate. inversion E; subst t.
      pose proof (allocate_buffer_success _ _ _ _ _ _ _ _ _ _ W R) as [U [Read' [New [L F]]]].
      assert (Limit : laid_limit u = abi_address_limit abi).
      { unfold allocate_buffer in R. destruct (slots (laid_heap (av_heap v)) fresh); [discriminate|].
        destruct (allocation_placement abi (vector_capacity next) base tag (av_heap v)); inversion R; exact Lim. }
      split; [exact Next|]. split; [exact U|]. split; [exact Limit|]. split.
      * cbn [av_owner av_values av_heap]. split; [exact P|]. split; [exact F|].
        exists (next_address (laid_heap (av_heap v))),base.
        split; [exact New|]. split; [unfold read_owned in Read'; unfold owns in New; now rewrite New in Read'|exact L].
      * eapply exclusive_buffer_allocation; eauto.
Qed.

(* The size limit is a checked resource decision before any allocation or
   mutation. The abstract vector push/reserve still selects the operation's
   normal value, and the same value is committed to live storage. *)
Definition allocated_push {A} abi tag (x : A) chosen base fresh failure
    : computation (allocated_vector A) unit := fun v =>
  if allocation_fitsb abi (S (vector_size (av_values v))) then
    match vector_push x chosen failure (av_values v) with
    | Returned next _ => commit_vector abi tag v next base fresh
    | Raised _ ex => Raised v ex | Undefined => Undefined | Terminated => Terminated end
  else Raised v AllocationFailure.
Definition allocated_reserve {A} abi tag requested chosen base fresh failure
    : computation (allocated_vector A) unit := fun v =>
  if allocation_fitsb abi requested then
    match vector_reserve requested chosen failure (av_values v) with
    | Returned next _ => commit_vector abi tag v next base fresh
    | Raised _ ex => Raised v ex | Undefined => Undefined | Terminated => Terminated end
  else Raised v AllocationFailure.
Theorem allocated_push_refines : forall A abi tag (v t : allocated_vector A) x chosen base fresh f,
  vector_allocation_wf abi tag v -> allocated_push abi tag x chosen base fresh f v = Returned t tt ->
  vector_allocation_wf abi tag t /\ vector_values (av_values t) = vector_values (av_values v) ++ [x] /\
  vector_push x chosen f (av_values v) = Returned (av_values t) tt.
Proof.
  intros A abi tag v t x chosen base fresh f W E. unfold allocated_push in E.
  destruct (allocation_fitsb abi (S (vector_size (av_values v)))); [|discriminate].
  destruct (vector_push x chosen f (av_values v)) as [next []|u ex| |] eqn:P; try discriminate.
  pose proof (allocated_commit_values _ _ _ _ _ _ _ _ E) as V.
  pose proof (vector_push_wf _ _ _ _ _ _ (proj1 W) P) as N.
  split.
  - eapply allocated_commit_wf; [exact W|exact N| |exact E].
    intros _. destruct N as [Size _]. pose proof (vector_push_values _ _ _ _ _ _ P) as Values.
    unfold vector_values in Values. apply (f_equal (@length A)) in Values.
    rewrite map_length, app_length, map_length in Values. simpl in Values. unfold vector_size in Size. lia.
  - rewrite V. split; [eapply vector_push_values; exact P|reflexivity].
Qed.
Theorem allocated_reserve_refines : forall A abi tag (v t : allocated_vector A) requested chosen base fresh f,
  vector_allocation_wf abi tag v -> allocated_reserve abi tag requested chosen base fresh f v = Returned t tt ->
  vector_allocation_wf abi tag t /\ vector_values (av_values t) = vector_values (av_values v) /\
  vector_reserve requested chosen f (av_values v) = Returned (av_values t) tt.
Proof.
  intros A abi tag v t requested chosen base fresh f W E. unfold allocated_reserve in E.
  destruct (allocation_fitsb abi requested); [|discriminate].
  destruct (vector_reserve requested chosen f (av_values v)) as [next []|u ex| |] eqn:P; try discriminate.
  pose proof (allocated_commit_values _ _ _ _ _ _ _ _ E) as V.
  pose proof (reserve_preserves_wf _ _ _ _ _ _ (proj1 W) P) as N.
  split.
  - eapply allocated_commit_wf; [exact W|exact N| |exact E]. intros Change.
    unfold vector_reserve in P. destruct (requested <=? vector_capacity (av_values v)) eqn:B.
    + inversion P; subst next. destruct Change; congruence.
    + apply Nat.leb_gt in B. destruct f; [discriminate|].
      destruct (requested <=? chosen) eqn:C; [|discriminate]. apply Nat.leb_le in C.
      inversion P; subst next. simpl. lia.
  - rewrite V. split; [eapply reserve_preserves_value; exact P|reflexivity].
Qed.
Theorem allocated_push_atomic : forall A abi tag (v t : allocated_vector A) x chosen base fresh f ex,
  allocated_push abi tag x chosen base fresh f v = Raised t ex -> t = v.
Proof.
  intros. unfold allocated_push in H. destruct (allocation_fitsb abi (S (vector_size (av_values v)))); [|congruence].
  destruct (vector_push x chosen f (av_values v)); try congruence. eapply allocated_commit_failure; eauto.
Qed.
Theorem allocated_reserve_atomic : forall A abi tag (v t : allocated_vector A) requested chosen base fresh f ex,
  allocated_reserve abi tag requested chosen base fresh f v = Raised t ex -> t = v.
Proof.
  intros. unfold allocated_reserve in H. destruct (allocation_fitsb abi requested); [|congruence].
  destruct (vector_reserve requested chosen f (av_values v)); try congruence. eapply allocated_commit_failure; eauto.
Qed.

(* An element access is bounded by size, not capacity. The address proof
   includes the whole element's extent and alignment, not just its start. *)
Theorem allocated_element_extent : forall A abi tag (v : allocated_vector A) i,
  abi_valid abi -> vector_allocation_wf abi tag v -> i < vector_size (av_values v) ->
  exists owner token base,
    av_owner v = Some owner /\ owns (laid_heap (av_heap v)) owner token /\
    laid_layout (av_heap v) token = Some (allocation_layout abi (vector_capacity (av_values v)) base tag) /\
    base + i * abi_stride abi + abi_stride abi <= laid_limit (av_heap v) /\
    (base + i * abi_stride abi) mod abi_alignment abi = 0.
Proof.
  intros A abi tag v i [Stride [Align [Multiple ABI]]] [[Size _] [W [Lim [Rep _]]]] I.
  destruct (av_owner v) as [owner|] eqn:O; try rewrite O in Rep; [|lia].
  destruct Rep as [_ [_ [token [base [Owner [Read Layout]]]]]].
  exists owner,token,base. split; [reflexivity|]. split; [exact Owner|]. split; [exact Layout|].
  destruct W as [_ [_ [Valid _]]]. specialize (Valid _ _ Layout).
  unfold layout_ok, allocation_layout in Valid. simpl in Valid. destruct Valid as [_ [_ [B Extent]]].
  split; [nia|]. rewrite Nat.add_mod by lia. rewrite Nat.mul_mod by lia. rewrite B,Multiple.
  rewrite Nat.mul_0_r, Nat.mod_0_l by lia. apply Nat.mod_0_l. lia.
Qed.

Definition allocated_subscript {A} i : computation (allocated_vector A) A := fun v =>
  match vector_subscript i (av_values v) with
  | Returned _ x => Returned v x | Raised _ ex => Raised v ex | Undefined => Undefined | Terminated => Terminated end.
Theorem allocated_subscript_defined : forall A (v : allocated_vector A) i,
  i < vector_size (av_values v) -> exists x, allocated_subscript i v = Returned v x.
Proof.
  intros. unfold allocated_subscript,vector_subscript. destruct (nth_error (vector_entries (av_values v)) i) as [[stamp x]|] eqn:N.
  - exists x; reflexivity.
  - apply nth_error_None in N. unfold vector_size in H. lia.
Qed.

(* An absent owner means there is no occupied slot, no payload and no live
   layout. The invariant prohibits leaked old allocations even if they are
   unreachable through the vector's own owner field. *)
Theorem exclusive_empty_slots : forall A (v : allocated_vector A),
  exclusive_vector_buffer v -> av_owner v = None ->
  forall i, slots (laid_heap (av_heap v)) i = None.
Proof.
  intros A v Only Empty i. destruct (slots (laid_heap (av_heap v)) i) as [p|] eqn:E; [|reflexivity].
  specialize (Only i p E). congruence.
Qed.
Theorem allocated_ownerless_empty : forall A abi tag (v : allocated_vector A),
  vector_allocation_wf abi tag v -> av_owner v = None ->
  (forall i, slots (laid_heap (av_heap v)) i = None) /\
  (forall i, cells (laid_heap (av_heap v)) i = None) /\
  (forall i, laid_layout (av_heap v) i = None).
Proof.
  intros A abi tag v [_ [[W [Live _]] [_ [_ Only]]]] Empty.
  pose proof (exclusive_empty_slots A v Only Empty) as Slots.
  assert (Cells : forall i, cells (laid_heap (av_heap v)) i = None).
  { intros i. destruct (cells (laid_heap (av_heap v)) i) as [x|] eqn:E; [|reflexivity].
    destruct (cell_has_owner W i x E) as [j Own]. unfold owns in Own. rewrite Slots in Own. discriminate. }
  split; [exact Slots|]. split; [exact Cells|]. intros i.
  destruct (laid_layout (av_heap v) i) as [l|] eqn:E; [|reflexivity].
  destruct (proj2 (Live i) (ex_intro _ l E)) as [x X]. rewrite Cells in X. discriminate.
Qed.
Theorem allocated_live_token_unique : forall A abi tag (v : allocated_vector A) p q x y,
  vector_allocation_wf abi tag v ->
  cells (laid_heap (av_heap v)) p = Some x -> cells (laid_heap (av_heap v)) q = Some y -> p = q.
Proof.
  intros A abi tag v p q x y [_ [[W _] [_ [_ Only]]]] P Q.
  destruct (cell_has_owner W p x P) as [i I]. destruct (cell_has_owner W q y Q) as [j J].
  pose proof (Only i (Some p) I) as OI. pose proof (Only j (Some q) J) as OJ.
  assert (i = j) by congruence. subst j. unfold owns in *. congruence.
Qed.
