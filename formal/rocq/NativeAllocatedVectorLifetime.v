(* Complete the storage operations of NativeVectorAllocation. Normal vector
   mutation changes the live entries but does not deallocate capacity. Scope
   exit, in contrast, releases the owning allocation. An element reference
   must pass both its vector stamp and its allocation provenance check. *)
From Stdlib Require Import List Bool Arith Lia ZArith.
From CppL Require Import NativeExecution NativeOwnedStorage NativeMemoryAccess
  NativeAllocatorBridge NativeContainers NativeVectorAllocation NativePublicLifecycle
  NativeFrameSafety NativeFrameAllocation.
From CppL Require Import NativeStackExecution NativeFrameBuffer.
Import ListNotations.
Local Open Scope nat_scope.

Definition allocated_same_buffer {A} (v : allocated_vector A) (next : vector_state A) : bool :=
  (vector_epoch (av_values v) =? vector_epoch next) &&
  (vector_capacity (av_values v) =? vector_capacity next).

Lemma allocated_commit_same_defined : forall A abi tag (v : allocated_vector A) next base fresh,
  vector_allocation_wf abi tag v -> allocated_same_buffer v next = true ->
  exists t, commit_vector abi tag v next base fresh = Returned t tt.
Proof.
  intros A abi tag v next base fresh [_ [_ [_ [R _]]]] Same.
  unfold commit_vector. unfold allocated_same_buffer in Same. rewrite Same.
  destruct (av_owner v) as [owner|] eqn:O.
  - try rewrite O in R. destruct R as [_ [_ [token [base0 [Own _]]]]].
    unfold owns in Own. rewrite Own. eexists; reflexivity.
  - eexists; reflexivity.
Qed.
Lemma allocated_commit_same_owner : forall A abi tag (v t : allocated_vector A) next base fresh,
  allocated_same_buffer v next = true -> commit_vector abi tag v next base fresh = Returned t tt ->
  av_owner t = av_owner v /\ laid_layout (av_heap t) = laid_layout (av_heap v).
Proof.
  intros A abi tag v t next base fresh Same E. unfold commit_vector in E.
  unfold allocated_same_buffer in Same. rewrite Same in E.
  destruct (av_owner v) as [owner|]; [destruct (slots (laid_heap (av_heap v)) owner) as [[p|]|]|];
    try discriminate; inversion E; split; reflexivity.
Qed.
Lemma allocated_commit_defined : forall A abi tag (v : allocated_vector A) next base fresh,
  vector_allocation_wf abi tag v -> slots (laid_heap (av_heap v)) fresh = None ->
  commit_vector abi tag v next base fresh <> Undefined.
Proof.
  intros A abi tag v next base fresh W Fresh E. unfold commit_vector in E.
  destruct (allocated_same_buffer v next) eqn:S.
  - change (allocated_same_buffer v next) with
      ((vector_epoch (av_values v) =? vector_epoch next) &&
       (vector_capacity (av_values v) =? vector_capacity next)) in S.
    rewrite S in E. destruct W as [_ [_ [_ [R _]]]].
    destruct (av_owner v) as [owner|] eqn:O; [|discriminate].
    try rewrite O in R. destruct R as [_ [_ [token [base0 [Own _]]]]].
    unfold owns in Own. rewrite Own in E. discriminate.
  - unfold allocated_same_buffer in S. rewrite S in E.
    destruct W as [_ [W [_ [R _]]]]. destruct (av_owner v) as [owner|] eqn:O.
    + try rewrite O in R. destruct R as [_ [_ [token [base0 [Own _]]]]].
      pose proof (relocate_buffer_defined _ abi (vector_capacity next) base tag owner fresh next None _ token W Own Fresh) as D.
      destruct (relocate_buffer abi (vector_capacity next) base tag owner fresh next None (av_heap v));
        try discriminate; contradiction.
    + pose proof (allocate_buffer_defined _ abi (vector_capacity next) base tag fresh next None _ Fresh) as D.
      destruct (allocate_buffer abi (vector_capacity next) base tag fresh next None (av_heap v));
        try discriminate; contradiction.
Qed.

(* The resource policy supplies an unused slot on growth. A bad choice is
   refused at the boundary, before any construction starts. This is not a
   claim that an arbitrary allocator implementation obeys its contract. *)
Definition frame_source_allocated_push {A} abi tag (x : A) base fresh
    : computation (allocated_vector A) unit := fun v =>
  if allocation_fitsb abi (S (vector_size (av_values v))) then
    match frame_buffer_push x (S (vector_size (av_values v))) None None (av_values v) with
    | Returned next _ => commit_vector abi tag v next base fresh
    | Raised _ ex => Raised v ex | Undefined => Undefined | Terminated => Terminated end
  else Raised v AllocationFailure.
Theorem frame_source_allocated_push_exact : forall A abi tag (v : allocated_vector A) x base fresh,
  frame_source_allocated_push abi tag x base fresh v =
  allocated_push abi tag x (capacity_for (av_values v)) base fresh (capacity_failure abi (av_values v)) v.
Proof.
  intros. unfold frame_source_allocated_push, allocated_push, capacity_failure, capacity_for.
  destruct (allocation_fitsb abi (S (vector_size (av_values v)))); [|reflexivity].
  rewrite frame_buffer_push_projection. unfold frame_buffer_push_failure.
  rewrite Nat.leb_refl. destruct (vector_size (av_values v) <? vector_capacity (av_values v)); reflexivity.
Qed.
Definition push_storage {A} abi tag (x : A) base fresh : computation (allocated_vector A) unit := fun v =>
  match slots (laid_heap (av_heap v)) fresh with
  | Some _ => Raised v AllocationFailure
  | None => frame_source_allocated_push abi tag x base fresh v end.
Theorem push_storage_defined : forall A abi tag (v : allocated_vector A) x base fresh,
  vector_allocation_wf abi tag v -> push_storage abi tag x base fresh v <> Undefined.
Proof.
  intros A abi tag v x base fresh W E. unfold push_storage in E.
  destruct (slots (laid_heap (av_heap v)) fresh) eqn:F; [discriminate|].
  rewrite frame_source_allocated_push_exact in E.
  unfold allocated_push in E. destruct (allocation_fitsb abi (S (vector_size (av_values v)))); [|discriminate].
  pose proof (@vector_push_defined A (av_values v) x (capacity_for (av_values v))
    (capacity_failure abi (av_values v)) ltac:(intros; apply Nat.le_refl)) as D.
  destruct (vector_push x (capacity_for (av_values v)) (capacity_failure abi (av_values v)) (av_values v))
    as [next []|u ex| |] eqn:P; try discriminate; [|contradiction].
  eapply allocated_commit_defined; eauto.
Qed.
Theorem push_storage_refines : forall A abi tag (v t : allocated_vector A) x base fresh,
  vector_allocation_wf abi tag v -> push_storage abi tag x base fresh v = Returned t tt ->
  vector_allocation_wf abi tag t /\ vector_values (av_values t) = vector_values (av_values v) ++ [x] /\
  vector_push x (capacity_for (av_values v)) (capacity_failure abi (av_values v)) (av_values v) = Returned (av_values t) tt.
Proof.
  intros. unfold push_storage in H0. destruct (slots (laid_heap (av_heap v)) fresh); [discriminate|].
  rewrite frame_source_allocated_push_exact in H0. eapply allocated_push_refines; eauto.
Qed.
Lemma push_storage_atomic : forall A abi tag (v t : allocated_vector A) x base fresh ex,
  push_storage abi tag x base fresh v = Raised t ex -> t = v.
Proof.
  intros. unfold push_storage in H. destruct (slots (laid_heap (av_heap v)) fresh); [congruence|].
  rewrite frame_source_allocated_push_exact in H. eapply allocated_push_atomic; eauto.
Qed.

Definition mutate_in_buffer {A} abi tag (op : computation (vector_state A) unit)
    : computation (allocated_vector A) unit := fun v =>
  match op (av_values v) with
  | Returned next _ => commit_vector abi tag v next 0 0
  | Raised _ ex => Raised v ex | Undefined => Undefined | Terminated => Terminated end.
Definition allocated_pop {A} abi tag : computation (allocated_vector A) unit :=
  mutate_in_buffer abi tag frame_buffer_pop_admitted.
Definition allocated_clear {A} abi tag : computation (allocated_vector A) unit :=
  mutate_in_buffer abi tag frame_buffer_clear.

Theorem allocated_pop_source_exact : forall A abi tag (v : allocated_vector A),
  allocated_pop abi tag v = mutate_in_buffer abi tag vector_pop v.
Proof. intros. unfold allocated_pop, mutate_in_buffer. now rewrite frame_buffer_pop_admitted_projection. Qed.
Theorem allocated_clear_source_exact : forall A abi tag (v : allocated_vector A),
  allocated_clear abi tag v = mutate_in_buffer abi tag vector_clear v.
Proof. intros. unfold allocated_clear, mutate_in_buffer. now rewrite frame_buffer_clear_projection. Qed.

Lemma mutate_in_buffer_refines : forall A abi tag op (v t : allocated_vector A),
  vector_allocation_wf abi tag v ->
  (forall a b, vector_wf a -> op a = Returned b tt -> vector_wf b) ->
  (forall b, op (av_values v) = Returned b tt -> allocated_same_buffer v b = true) ->
  mutate_in_buffer abi tag op v = Returned t tt ->
  vector_allocation_wf abi tag t /\ op (av_values v) = Returned (av_values t) tt /\
  av_owner t = av_owner v /\ laid_layout (av_heap t) = laid_layout (av_heap v).
Proof.
  intros A abi tag op v t W Valid Same E. unfold mutate_in_buffer in E.
  destruct (op (av_values v)) as [next []|u ex| |] eqn:Op; try discriminate.
  pose proof (Same next eq_refl) as S. pose proof (allocated_commit_values _ _ _ _ _ _ _ _ E) as V.
  pose proof (allocated_commit_same_owner _ _ _ _ _ _ _ _ S E) as O.
  split.
  - eapply allocated_commit_wf; [exact W|eapply Valid; [exact (proj1 W)|exact Op]| |exact E].
    unfold allocated_same_buffer in S. apply andb_true_iff in S as [Epoch Cap].
    apply Nat.eqb_eq in Epoch,Cap. intros [N|N]; contradiction.
  - rewrite V. split; [reflexivity|exact O].
Qed.
Lemma pop_same_buffer : forall A (v : allocated_vector A) next,
  vector_pop (av_values v) = Returned next tt -> allocated_same_buffer v next = true.
Proof.
  intros A v next E. unfold vector_pop in E. destruct (vector_entries (av_values v)); [discriminate|].
  inversion E; subst. unfold allocated_same_buffer. simpl. now rewrite !Nat.eqb_refl.
Qed.
Lemma clear_same_buffer : forall A (v : allocated_vector A) next,
  vector_clear (av_values v) = Returned next tt -> allocated_same_buffer v next = true.
Proof.
  intros. inversion H; subst. unfold allocated_same_buffer, vector_with_entries. simpl. now rewrite !Nat.eqb_refl.
Qed.
Theorem allocated_pop_refines : forall A abi tag (v t : allocated_vector A),
  vector_allocation_wf abi tag v -> allocated_pop abi tag v = Returned t tt ->
  vector_allocation_wf abi tag t /\ vector_pop (av_values v) = Returned (av_values t) tt /\
  av_owner t = av_owner v /\ laid_layout (av_heap t) = laid_layout (av_heap v).
Proof.
  intros. rewrite allocated_pop_source_exact in H0.
  eapply mutate_in_buffer_refines; [exact H|intros; eapply vector_pop_wf; eauto|apply pop_same_buffer|exact H0].
Qed.
Theorem allocated_clear_refines : forall A abi tag (v t : allocated_vector A),
  vector_allocation_wf abi tag v -> allocated_clear abi tag v = Returned t tt ->
  vector_allocation_wf abi tag t /\ vector_clear (av_values v) = Returned (av_values t) tt /\
  av_owner t = av_owner v /\ laid_layout (av_heap t) = laid_layout (av_heap v).
Proof.
  intros. rewrite allocated_clear_source_exact in H0.
  eapply mutate_in_buffer_refines; [exact H|intros A0 B0 W0 Clear; exact (proj1 (vector_clear_wf _ _ _ Clear))|apply clear_same_buffer|exact H0].
Qed.
Theorem allocated_pop_total : forall A abi tag (v : allocated_vector A),
  vector_allocation_wf abi tag v -> vector_values (av_values v) <> [] ->
  exists t, allocated_pop abi tag v = Returned t tt.
Proof.
  intros A abi tag v W Nonempty. rewrite allocated_pop_source_exact. unfold mutate_in_buffer.
  destruct (vector_pop_nonempty _ _ Nonempty) as [next Pop]. rewrite Pop.
  apply allocated_commit_same_defined; [exact W|now apply pop_same_buffer].
Qed.
Theorem allocated_clear_total : forall A abi tag (v : allocated_vector A),
  vector_allocation_wf abi tag v -> exists t, allocated_clear abi tag v = Returned t tt.
Proof.
  intros A abi tag v W. rewrite allocated_clear_source_exact. unfold mutate_in_buffer, vector_clear.
  apply allocated_commit_same_defined; [exact W|apply clear_same_buffer; reflexivity].
Qed.

(* Final retirement is different from clear(): the allocation token dies.
   The returned record is a retirement witness, not a live C++ vector. *)
Definition allocated_retire {A} (v : allocated_vector A) : allocated_vector A :=
  {| av_values := retired_vector (av_values v); av_owner := None;
     av_heap := match av_owner v with None => av_heap v | Some owner => laid_drop (av_heap v) owner end |}.
Theorem allocated_retire_wf : forall A abi tag (v : allocated_vector A),
  vector_allocation_wf abi tag v -> vector_allocation_wf abi tag (allocated_retire v).
Proof.
  intros A abi tag v [_ [W [Limit [_ Only]]]]. unfold allocated_retire, vector_allocation_wf.
  cbn [av_values av_heap av_owner]. split; [apply retired_vector_wf|].
  destruct (av_owner v) as [owner|] eqn:Owner.
  - split; [now apply laid_drop_wf|]. split; [exact Limit|]. split; [reflexivity|].
    unfold exclusive_vector_buffer in *. cbn [av_owner av_heap laid_heap laid_drop]. intros i p Live.
    destruct (Nat.eq_dec i owner) as [->|N].
    + rewrite drop_slot_same in Live. discriminate.
    + rewrite drop_slot_other in Live by exact N. specialize (Only i p Live). congruence.
  - split; [exact W|]. split; [exact Limit|]. split; [reflexivity|].
    unfold exclusive_vector_buffer in *. cbn [av_owner av_heap]. intros i p Live.
    specialize (Only i p Live). congruence.
Qed.
Theorem allocated_retire_token_dead : forall A (v : allocated_vector A) owner token,
  av_owner v = Some owner -> owns (laid_heap (av_heap v)) owner token ->
  laid_layout (av_heap (allocated_retire v)) token = None /\
  cells (laid_heap (av_heap (allocated_retire v))) token = None.
Proof.
  intros A v owner token O Own. unfold allocated_retire. simpl. rewrite O.
  split.
  - unfold laid_drop; simpl. unfold owns in Own. rewrite Own, update_same. reflexivity.
  - apply drop_cell_dead; exact Own.
Qed.

(* Couple the existing logical element stamp to a physical allocation token.
   Merely recycling an address or pushing after a pop cannot revive it. *)
Record allocated_reference := {
  allocated_ref_token : nat;
  allocated_ref_element : vector_reference
}.
Definition current_allocation {A} (v : allocated_vector A) : option nat :=
  match av_owner v with
  | Some owner => match slots (laid_heap (av_heap v)) owner with Some (Some token) => Some token | _ => None end
  | None => None end.
Definition borrow_allocated {A} (v : allocated_vector A) i : option allocated_reference :=
  match current_allocation v, vector_borrow (av_values v) i with
  | Some token, Some r => Some {| allocated_ref_token := token; allocated_ref_element := r |}
  | _,_ => None end.
Definition read_allocated {A} (r : allocated_reference) : computation (allocated_vector A) A := fun v =>
  match current_allocation v with
  | Some token => if token =? allocated_ref_token r then
      match cells (laid_heap (av_heap v)) token, laid_layout (av_heap v) token with
      | Some payload, Some _ => match vector_read_reference (allocated_ref_element r) payload with
          | Returned _ x => Returned v x | Raised _ e => Raised v e
          | Undefined => Undefined | Terminated => Terminated end
      | _,_ => Undefined end
    else Undefined
  | None => Undefined end.
Lemma allocated_payload_exact : forall A abi tag (v : allocated_vector A) token,
  vector_allocation_wf abi tag v -> current_allocation v = Some token ->
  cells (laid_heap (av_heap v)) token = Some (av_values v) /\
  exists base, laid_layout (av_heap v) token = Some (allocation_layout abi (vector_capacity (av_values v)) base tag).
Proof.
  intros A abi tag v token [_ [_ [_ [Rep _]]]] Current.
  unfold current_allocation in Current. destruct (av_owner v) as [owner|] eqn:O; [|discriminate].
  try rewrite O in Rep. destruct Rep as [_ [_ [p [base [Own [Read Layout]]]]]].
  unfold owns in Own. rewrite Own in Current. inversion Current; subst p. split; [exact Read|eauto].
Qed.
Theorem read_allocated_projects : forall A abi tag (v t : allocated_vector A) r x,
  vector_allocation_wf abi tag v -> read_allocated r v = Returned t x -> t = v /\
  current_allocation v = Some (allocated_ref_token r) /\
  vector_read_reference (allocated_ref_element r) (av_values v) = Returned (av_values v) x.
Proof.
  intros A abi tag v t r x W E. unfold read_allocated in E. destruct (current_allocation v) as [token|] eqn:T; [|discriminate].
  destruct (token =? allocated_ref_token r) eqn:B; [|discriminate]. apply Nat.eqb_eq in B. subst token.
  destruct (allocated_payload_exact _ _ _ _ _ W T) as [Read [base Layout]]. rewrite Read,Layout in E.
  destruct (vector_read_reference (allocated_ref_element r) (av_values v)) as [u value|u ex| |] eqn:R; try discriminate.
  inversion E; subst t value. split; [reflexivity|]. split; [reflexivity|].
  unfold vector_read_reference in R |- *. destruct (_ && _); [|discriminate].
  destruct (nth_error (vector_entries (av_values v)) (reference_index (allocated_ref_element r))) as [[id val]|]; [|discriminate].
  destruct (_ =? _); inversion R; reflexivity.
Qed.
Theorem read_retired_undefined : forall A (v : allocated_vector A) r,
  read_allocated r (allocated_retire v) = Undefined.
Proof. reflexivity. Qed.
Theorem read_relocated_undefined : forall A (v : allocated_vector A) r token,
  current_allocation v = Some token -> token <> allocated_ref_token r -> read_allocated r v = Undefined.
Proof. intros. unfold read_allocated. rewrite H. apply Nat.eqb_neq in H0. now rewrite H0. Qed.
Theorem borrow_allocated_reads : forall A abi tag (v : allocated_vector A) i r,
  vector_allocation_wf abi tag v -> borrow_allocated v i = Some r ->
  exists x, read_allocated r v = Returned v x.
Proof.
  intros A abi tag v i r [_ [_ [_ [W _]]]] E. unfold borrow_allocated in E.
  destruct (current_allocation v) as [token|] eqn:T; [|discriminate].
  destruct (vector_borrow (av_values v) i) as [ref|] eqn:B; [|discriminate]. inversion E; subst r.
  unfold current_allocation in T. destruct (av_owner v) as [owner|] eqn:O; [|discriminate].
  try rewrite O in W. destruct W as [_ [_ [p [base [Own [Read Layout]]]]]].
  unfold owns in Own. rewrite Own in T. inversion T; subst p.
  unfold read_allocated. cbn [allocated_ref_token allocated_ref_element].
  assert (Current : current_allocation v = Some token) by (unfold current_allocation; now rewrite O,Own).
  rewrite Current, Nat.eqb_refl, Read, Layout.
  unfold vector_borrow in B. destruct (nth_error (vector_entries (av_values v)) i) as [[stamp x]|] eqn:N; [|discriminate].
  inversion B; subst ref. exists x. unfold vector_read_reference. simpl. now rewrite !Nat.eqb_refl, N, Nat.eqb_refl.
Qed.

(* Access the actual stored payload, not just the value projection of the
   vector record. A buffer with spare capacity still cannot supply a value
   outside its constructed element range. *)
Definition read_live_element {A} i : computation (allocated_vector A) A := fun v =>
  match current_allocation v with
  | Some token => match cells (laid_heap (av_heap v)) token, laid_layout (av_heap v) token with
      | Some payload, Some _ => match frame_buffer_read_admitted i payload with
          | Returned _ x => Returned v x | Raised _ ex => Raised v ex
          | Undefined => Undefined | Terminated => Terminated end
      | _,_ => Undefined end
  | None => Undefined end.
Theorem live_element_projection : forall A abi tag (v : allocated_vector A) i,
  vector_allocation_wf abi tag v -> read_live_element i v = allocated_subscript i v.
Proof.
  intros A abi tag v i [[Size _] [_ [_ [Rep _]]]]. unfold read_live_element, current_allocation, allocated_subscript.
  destruct (av_owner v) as [owner|] eqn:O; try rewrite O in Rep.
  - destruct Rep as [_ [_ [token [base [Own [Read Layout]]]]]].
    unfold owns in Own. rewrite Own,Read,Layout. now rewrite frame_buffer_read_admitted_projection.
  - unfold vector_size in Size. assert (Empty : vector_entries (av_values v) = []).
    { destruct (vector_entries (av_values v)); [reflexivity|simpl in Size; lia]. }
    unfold vector_subscript. rewrite Empty. destruct i; reflexivity.
Qed.
Theorem live_element_in_bounds : forall A abi tag (v : allocated_vector A) i,
  vector_allocation_wf abi tag v -> i < vector_size (av_values v) ->
  exists x, read_live_element i v = Returned v x.
Proof. intros. rewrite (live_element_projection _ _ _ _ _ H). now apply allocated_subscript_defined. Qed.

(* The heap read also supplies the very value used by stack_lookup. This
   equality is stronger than merely establishing that the index is live. *)
Theorem live_element_stack_lookup : forall A abi tag (v : allocated_vector A) i x,
  vector_allocation_wf abi tag v -> i < vector_size (av_values v) ->
  read_live_element (vector_size (av_values v) - 1 - i) v = Returned v x ->
  stack_lookup i (av_values v) = Returned (av_values v) x.
Proof.
  intros A abi tag v i x W I E. rewrite (live_element_projection _ _ _ _ _ W) in E.
  unfold allocated_subscript in E. unfold stack_lookup.
  assert (B : (i <? vector_size (av_values v)) = true) by now apply Nat.ltb_lt. rewrite B.
  unfold vector_subscript in *. destruct (nth_error (vector_entries (av_values v)) (vector_size (av_values v) - 1 - i)) as [[stamp value]|];
    inversion E; reflexivity.
Qed.

(* This deliberately inconsistent fixture is not a valid vector state.
   It distinguishes a payload read from a read of the abstract cache, and
   a stale token from a live one even when the element stamp matches. *)
Definition lifetime_fixture_cache := vector_append (@vector_empty nat 3) 7 1 1.
Definition lifetime_fixture_payload := vector_append (@vector_empty nat 3) 8 1 1.
Definition lifetime_fixture_buffer : allocated_vector nat :=
  {| av_values := lifetime_fixture_cache; av_owner := Some 0;
     av_heap := laid_allocate (laid_empty 16) 0 lifetime_fixture_payload
       {| object_base := 0; object_bytes := 1; object_alignment := 1;
          object_type := 3; object_initialized := true; object_writable := true |} |}.
Definition lifetime_fixture_reference : allocated_reference :=
  {| allocated_ref_token := 0;
     allocated_ref_element := {| reference_vector := 3; reference_epoch := 1;
                                 reference_index := 0; reference_stamp := 0 |} |}.
Example allocated_reference_reads_backing_payload :
  read_allocated lifetime_fixture_reference lifetime_fixture_buffer = Returned lifetime_fixture_buffer 8.
Proof. reflexivity. Qed.
Example retired_backing_payload_cannot_be_read :
  read_allocated lifetime_fixture_reference (allocated_retire lifetime_fixture_buffer) = Undefined.
Proof. reflexivity. Qed.

Theorem allocated_retire_releases_all : forall A abi tag (v : allocated_vector A),
  vector_allocation_wf abi tag v ->
  (forall i, slots (laid_heap (av_heap (allocated_retire v))) i = None) /\
  (forall i, cells (laid_heap (av_heap (allocated_retire v))) i = None) /\
  (forall i, laid_layout (av_heap (allocated_retire v)) i = None).
Proof.
  intros A abi tag v W. eapply allocated_ownerless_empty; [exact (allocated_retire_wf A abi tag v W)|reflexivity].
Qed.

(* Query the unique live layout instead of scanning all historical tokens.
   Retired allocations are not reachable; the strengthened invariant proves
   the query complete for every constructed vector, not only test cases. *)
Definition vector_live_layout {A} (v : allocated_vector A) : option object_layout :=
  match current_allocation v with
  | Some token => laid_layout (av_heap v) token
  | None => None end.
Theorem live_layout_token_current : forall A abi tag (v : allocated_vector A) token layout,
  vector_allocation_wf abi tag v -> laid_layout (av_heap v) token = Some layout ->
  current_allocation v = Some token.
Proof.
  intros A abi tag v token layout [_ [[W [Live _]] [_ [_ Only]]]] E.
  destruct (proj2 (Live token) (ex_intro _ layout E)) as [x X].
  destruct (cell_has_owner W token x X) as [i Own].
  pose proof (Only i (Some token) Own) as Owner.
  unfold current_allocation, owns in *. now rewrite Owner, Own.
Qed.
Theorem vector_live_layout_complete : forall A abi tag (v : allocated_vector A) token layout,
  vector_allocation_wf abi tag v -> laid_layout (av_heap v) token = Some layout ->
  vector_live_layout v = Some layout.
Proof.
  intros. unfold vector_live_layout. rewrite (live_layout_token_current _ _ _ _ _ _ H H0). exact H0.
Qed.
Theorem vector_live_layout_witness : forall A (v : allocated_vector A) layout,
  vector_live_layout v = Some layout -> exists token, laid_layout (av_heap v) token = Some layout.
Proof.
  intros A v layout E. unfold vector_live_layout in E.
  destruct (current_allocation v) as [token|]; [eauto|discriminate].
Qed.
Theorem vector_live_layout_empty : forall A abi tag (v : allocated_vector A),
  vector_allocation_wf abi tag v ->
  vector_live_layout v = None <-> forall token, laid_layout (av_heap v) token = None.
Proof.
  intros A abi tag v W. split.
  - intros E token. destruct (laid_layout (av_heap v) token) as [l|] eqn:L; [|reflexivity].
    pose proof (vector_live_layout_complete _ _ _ _ _ _ W L) as V. congruence.
  - intros E. unfold vector_live_layout. destruct (current_allocation v); [apply E|reflexivity].
Qed.
Definition avoids_vector {A} (v : allocated_vector A) layout :=
  match vector_live_layout v with Some old => layout_disjointb layout old | None => true end.
Theorem avoids_vector_exact : forall A abi tag (v : allocated_vector A) layout,
  vector_allocation_wf abi tag v -> avoids_vector v layout = true <->
    forall token old, laid_layout (av_heap v) token = Some old -> layout_disjoint layout old.
Proof.
  intros A abi tag v layout W. unfold avoids_vector. split.
  - intros E token old O. rewrite (vector_live_layout_complete _ _ _ _ _ _ W O) in E.
    now apply layout_disjointb_exact.
  - intros E. destruct (vector_live_layout v) as [old|] eqn:V; [|reflexivity].
    apply layout_disjointb_exact. destruct (vector_live_layout_witness _ _ _ V) as [token T].
    exact (E token old T).
Qed.
