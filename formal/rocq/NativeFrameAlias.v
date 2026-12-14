(* The public FrameBuffer API is read-only for existing elements:
     operator[](size_t) const -> const T&
     data() const -> const T*
     operator span<const T>() const.
   Therefore push_back(std::move(buffer[i])) cannot move from that object:
   for copyable T it calls push_back(const T&); for move-only T the call is
   ill formed. An abstract proof that permits the source element to mutate
   through this public expression would over-approximate the admitted API.

   These statements model the permitted const-reference alias path. The
   source and toolchain boundary remains a separate host obligation; the
   C++ compile-time tests verify constness on the actual native header. *)
From Stdlib Require Import List Arith Lia.
From CppL Require Import NativeExecution NativeContainers NativeFrameBuffer.
Import ListNotations.
Local Open Scope nat_scope.

Definition frame_readonly_alias_push {A} (index maximum : nat)
    (allocation construction : option exception_kind)
    : computation (vector_state A) unit := fun v =>
  match nth_error (vector_entries v) index with
  | Some (_, original) => frame_buffer_push original maximum allocation construction v
  | None => Undefined end.

Theorem readonly_alias_exact : forall A (v : vector_state A) index maximum
    allocation construction stamp x,
  nth_error (vector_entries v) index = Some (stamp, x) ->
  frame_readonly_alias_push index maximum allocation construction v =
    frame_buffer_push x maximum allocation construction v.
Proof. intros. unfold frame_readonly_alias_push. now rewrite H. Qed.

Theorem readonly_alias_invalid : forall A (v : vector_state A) index maximum
    allocation construction,
  vector_size v <= index ->
  frame_readonly_alias_push index maximum allocation construction v = Undefined.
Proof.
  intros A v index maximum allocation construction Bound.
  unfold frame_readonly_alias_push, vector_size.
  assert (Missing : nth_error (vector_entries v) index = None)
    by (apply nth_error_None; exact Bound).
  now rewrite Missing.
Qed.

Theorem readonly_alias_success : forall A (v w : vector_state A) index maximum
    allocation construction,
  frame_readonly_alias_push index maximum allocation construction v = Returned w tt ->
  exists stamp original,
    nth_error (vector_entries v) index = Some (stamp, original) /\
    vector_values w = vector_values v ++ [original].
Proof.
  intros A v w index maximum allocation construction E.
  unfold frame_readonly_alias_push in E.
  destruct (nth_error (vector_entries v) index) as [[stamp original]|] eqn:Read;
    [|discriminate].
  exists stamp, original. split; [reflexivity|].
  rewrite frame_buffer_push_projection in E.
  exact (vector_push_values _ _ _ _ _ _ E).
Qed.

Theorem readonly_alias_failure_atomic : forall A (v w : vector_state A) index
    maximum allocation construction ex,
  frame_readonly_alias_push index maximum allocation construction v = Raised w ex ->
  w = v.
Proof.
  intros A v w index maximum allocation construction ex E.
  unfold frame_readonly_alias_push in E.
  destruct (nth_error (vector_entries v) index) as [[stamp original]|];
    [|discriminate].
  eapply frame_buffer_push_failure_atomic; eauto.
Qed.

Theorem readonly_alias_success_wf : forall A (v w : vector_state A) index
    maximum allocation construction,
  vector_wf v ->
  frame_readonly_alias_push index maximum allocation construction v = Returned w tt ->
  vector_wf w.
Proof.
  intros A v w index maximum allocation construction W E.
  unfold frame_readonly_alias_push in E.
  destruct (nth_error (vector_entries v) index) as [[stamp original]|];
    [|discriminate].
  pose proof (frame_buffer_push_success A v w original maximum allocation construction W E)
    as [Good Values]. exact Good.
Qed.

Theorem readonly_alias_defined : forall A (v : vector_state A) index maximum
    allocation construction,
  index < vector_size v ->
  frame_readonly_alias_push index maximum allocation construction v <> Undefined.
Proof.
  intros A v index maximum allocation construction In E.
  unfold frame_readonly_alias_push in E.
  destruct (nth_error (vector_entries v) index) as [[stamp original]|] eqn:Read.
  - eapply frame_buffer_push_no_undefined; exact E.
  - apply nth_error_None in Read. unfold vector_size in In. lia.
Qed.

(* The identical read-only alias is now also carried across the existing
   allocated-vector/unique-owner representation. No raw element pointer is
   accepted as evidence: the value is selected from the owned vector, and
   push_storage performs its already checked buffer-token transition. *)
From CppL Require Import NativeVectorAllocation NativeAllocatedVectorLifetime.
Definition allocated_readonly_alias_push {A} abi tag index base fresh
    : computation (allocated_vector A) unit := fun v =>
  match nth_error (vector_entries (av_values v)) index with
  | Some (_, original) => push_storage abi tag original base fresh v
  | None => Undefined end.

Theorem allocated_readonly_alias_success : forall A abi tag
    (v w : allocated_vector A) index base fresh,
  vector_allocation_wf abi tag v ->
  allocated_readonly_alias_push abi tag index base fresh v = Returned w tt ->
  exists stamp original,
    nth_error (vector_entries (av_values v)) index = Some (stamp, original) /\
    vector_allocation_wf abi tag w /\
    vector_values (av_values w) = vector_values (av_values v) ++ [original].
Proof.
  intros A abi tag v w index base fresh W E.
  unfold allocated_readonly_alias_push in E.
  destruct (nth_error (vector_entries (av_values v)) index)
    as [[stamp original]|] eqn:Read; [|discriminate].
  pose proof (push_storage_refines A abi tag v w original base fresh W E)
    as [Good [Values _]].
  exists stamp, original. exact (conj eq_refl (conj Good Values)).
Qed.

Theorem allocated_readonly_alias_failure_atomic : forall A abi tag
    (v w : allocated_vector A) index base fresh ex,
  allocated_readonly_alias_push abi tag index base fresh v = Raised w ex ->
  w = v.
Proof.
  intros A abi tag v w index base fresh ex E.
  unfold allocated_readonly_alias_push in E.
  destruct (nth_error (vector_entries (av_values v)) index) as [[stamp x]|];
    [eapply push_storage_atomic; eauto|discriminate].
Qed.

Theorem allocated_readonly_alias_defined : forall A abi tag
    (v : allocated_vector A) index base fresh,
  vector_allocation_wf abi tag v -> index < vector_size (av_values v) ->
  allocated_readonly_alias_push abi tag index base fresh v <> Undefined.
Proof.
  intros A abi tag v index base fresh W In E.
  unfold allocated_readonly_alias_push in E.
  destruct (nth_error (vector_entries (av_values v)) index) as [[stamp x]|] eqn:Read.
  - eapply push_storage_defined; eauto.
  - apply nth_error_None in Read. unfold vector_size in In. lia.
Qed.

(* Source admission is a necessary guard, never a proof of ISO C++ execution.
   With that guard, a successful operation has the read-only abstract effect
   instead of the unsound 'move from old buffer' effect. *)
Definition execute_frame_readonly_alias {A} src index maximum allocation construction
    (v : vector_state A) :=
  if compile_frame_buffer src then
    Some (frame_readonly_alias_push index maximum allocation construction v)
  else None.
Theorem readonly_alias_source_projection : forall A src index maximum allocation construction
    (v w : vector_state A),
  execute_frame_readonly_alias src index maximum allocation construction v =
    Some (Returned w tt) ->
  src = frame_buffer_source /\
  exists stamp x,
    nth_error (vector_entries v) index = Some (stamp, x) /\
    vector_values w = vector_values v ++ [x].
Proof.
  intros A src index maximum allocation construction v w E.
  unfold execute_frame_readonly_alias in E.
  destruct (compile_frame_buffer src) eqn:Compiled; [|discriminate].
  inversion E; subst. split; [now apply frame_buffer_source_exact|].
  eapply readonly_alias_success; eauto.
Qed.
