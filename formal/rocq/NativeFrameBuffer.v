(* Operational refinement of the dedicated native FrameBuffer. The source
   admission below fixes the entire reviewed template, including allocation,
   construction order, exception handling and destruction. The executable
   loop semantics below refine the existing vector representation. Allocator,
   object construction/move/destruction and ABI fidelity remain host contracts. *)
From Stdlib Require Import List String Bool Arith Lia.
From CppL Require Import NativeExecution NativeContainers.
Import ListNotations.
Local Open Scope nat_scope.

(* Move live entries in ascending slot order; moved roots retain their value
   and generation. The second list represents constructed destination slots
   in reverse order. The old moved-from slots are destroyed after this loop. *)
Fixpoint transfer_prefix {A} (remaining moved : list A) : list A :=
  match remaining with
  | [] => rev moved
  | x::xs => transfer_prefix xs (x::moved)
  end.
Theorem transfer_prefix_exact : forall A (remaining moved : list A),
  transfer_prefix remaining moved = rev moved ++ remaining.
Proof.
  intros A remaining. induction remaining as [|x xs IH]; intros moved; simpl.
  - now rewrite app_nil_r.
  - rewrite IH. simpl. now rewrite <- app_assoc.
Qed.
(* A slot is not a value after its move. Model the two simultaneous
   allocations explicitly: moving constructs a previously vacant destination
   and leaves a live moved-from source; retirement destroys only moved-from
   objects, in the reverse order. A preconstructed append slot is outside
   the moved prefix and must survive unchanged. *)
Inductive relocation_slot (A : Type) :=
| RelocationVacant
| RelocationLive (value : A)
| RelocationMoved.
Arguments RelocationVacant {A}.
Arguments RelocationLive {A} _.
Arguments RelocationMoved {A}.

Fixpoint move_live_slots {A} (old fresh : list (relocation_slot A))
    : option (list (relocation_slot A) * list (relocation_slot A)) :=
  match old, fresh with
  | [], _ => Some ([], fresh)
  | RelocationLive x :: xs, RelocationVacant :: ys =>
      match move_live_slots xs ys with
      | Some (moved, constructed) =>
          Some (RelocationMoved :: moved, RelocationLive x :: constructed)
      | None => None end
  | _, _ => None end.

Fixpoint destroy_moved_slots {A} (old : list (relocation_slot A))
    : option (list (relocation_slot A)) :=
  match old with
  | [] => Some []
  | RelocationMoved :: xs => option_map (cons RelocationVacant) (destroy_moved_slots xs)
  | _ => None end.

Lemma move_live_slots_exact : forall A (xs : list A) (tail : list (relocation_slot A)),
  move_live_slots (map RelocationLive xs) (repeat RelocationVacant (List.length xs) ++ tail) =
  Some (repeat RelocationMoved (List.length xs), map RelocationLive xs ++ tail).
Proof.
  intros A xs. induction xs as [|x xs IH]; intros tail; simpl.
  - reflexivity.
  - now rewrite IH.
Qed.
Lemma destroy_moved_slots_exact : forall A n,
  destroy_moved_slots (repeat (@RelocationMoved A) n) = Some (repeat RelocationVacant n).
Proof. intros A n; induction n; simpl; [reflexivity|now rewrite IHn]. Qed.
Lemma relocation_repeat_reverse : forall A (x : A) n,
  rev (repeat x n) = repeat x n.
Proof.
  intros A x n; induction n; simpl; [reflexivity|].
  rewrite IHn. clear IHn. induction n; simpl; [reflexivity|now rewrite IHn].
Qed.
Lemma move_live_slots_short_refused : forall A (xs : list A) n,
  n < List.length xs ->
  move_live_slots (map RelocationLive xs) (repeat RelocationVacant n) = None.
Proof.
  intros A xs. induction xs as [|x xs IH].
  - intros n H. simpl in H. lia.
  - intros [|n] H.
    + reflexivity.
    + simpl in *. rewrite IH; [reflexivity|lia].
Qed.
Lemma move_live_slots_occupied_refused : forall A (xs : list A) x
    (tail : list (relocation_slot A)),
  xs <> [] -> move_live_slots (map RelocationLive xs) (RelocationLive x :: tail) = None.
Proof. intros A [|x xs] y tail H; [contradiction|reflexivity]. Qed.
Lemma destroy_live_slot_refused : forall A (x : A) (tail : list (relocation_slot A)),
  destroy_moved_slots (RelocationLive x :: tail) = None.
Proof. reflexivity. Qed.
Definition execute_slot_relocation {A} (old fresh : list (relocation_slot A)) :=
  match move_live_slots old fresh with
  | Some (moved, constructed) =>
      match destroy_moved_slots (rev moved) with
      | Some retired => Some (rev retired, constructed)
      | None => None end
  | None => None end.
Theorem execute_slot_relocation_exact : forall A (xs : list A) (tail : list (relocation_slot A)),
  execute_slot_relocation (map RelocationLive xs)
    (repeat RelocationVacant (List.length xs) ++ tail) =
  Some (repeat RelocationVacant (List.length xs), map RelocationLive xs ++ tail).
Proof.
  intros. unfold execute_slot_relocation. rewrite move_live_slots_exact.
  rewrite relocation_repeat_reverse, destroy_moved_slots_exact, relocation_repeat_reverse.
  reflexivity.
Qed.
(* Every loop prefix has the same ownership partition: each value occurs
   in exactly one of the source and destination live prefixes. The suffix
   includes any already constructed append slot and is never touched. *)
Theorem relocation_prefix_partition : forall A (before after : list A)
    (tail : list (relocation_slot A)),
  move_live_slots (map RelocationLive before)
    (repeat RelocationVacant (List.length before) ++
      repeat RelocationVacant (List.length after) ++ tail) =
  Some (repeat RelocationMoved (List.length before),
    map RelocationLive before ++ repeat RelocationVacant (List.length after) ++ tail).
Proof. intros; apply move_live_slots_exact. Qed.

(* Indexed iteration of the relocation loop. The already moved prefix is
   retained on both sides, while the next source/destination pair is checked
   before a move. This makes the live partition at each step explicit. *)
Fixpoint relocate_next {A} (i : nat) (old fresh : list (relocation_slot A))
    : option (list (relocation_slot A) * list (relocation_slot A)) :=
  match i, old, fresh with
  | O, RelocationLive x :: xs, RelocationVacant :: ys =>
      Some (RelocationMoved :: xs, RelocationLive x :: ys)
  | S j, RelocationMoved :: xs, RelocationLive x :: ys =>
      match relocate_next j xs ys with
      | Some (os, fs) => Some (RelocationMoved :: os, RelocationLive x :: fs)
      | None => None end
  | _, _, _ => None end.
Theorem relocate_next_prefix : forall A (done : list A) (x : A) (todo : list A)
    (tail : list (relocation_slot A)),
  relocate_next (List.length done)
    (repeat RelocationMoved (List.length done) ++ map RelocationLive (x :: todo))
    (map RelocationLive done ++ RelocationVacant :: repeat RelocationVacant (List.length todo) ++ tail) =
  Some (repeat RelocationMoved (List.length done) ++ RelocationMoved :: map RelocationLive todo,
        map RelocationLive done ++ RelocationLive x :: repeat RelocationVacant (List.length todo) ++ tail).
Proof.
  intros A done. induction done as [|y ys IH]; intros x todo tail; simpl.
  - reflexivity.
  - cbn [map] in IH. now rewrite IH.
Qed.
Theorem relocate_next_completed_refused : forall A (done : list A) (tail : list (relocation_slot A)),
  relocate_next (List.length done) (repeat RelocationMoved (List.length done))
    (map RelocationLive done ++ tail) = None.
Proof.
  intros A done. induction done as [|x xs IH]; intros tail; simpl.
  - reflexivity.
  - now rewrite IH.
Qed.

(* Execute the actual ascending index loop, not a fold over the abstract
   entries. Each iteration validates the physical source and destination
   slot before advancing the cursor. The count is the native size_. *)
Fixpoint move_index_loop {A} (count i : nat)
    (old fresh : list (relocation_slot A))
    : option (list (relocation_slot A) * list (relocation_slot A)) :=
  match count with
  | O => Some (old, fresh)
  | S k => match relocate_next i old fresh with
    | Some (os, fs) => move_index_loop k (S i) os fs
    | None => None end
  end.
Lemma move_index_loop_prefix : forall A count i (old fresh : list (relocation_slot A)) x,
  move_index_loop count (S i) (RelocationMoved :: old) (RelocationLive x :: fresh) =
  option_map (fun p => (RelocationMoved :: fst p, RelocationLive x :: snd p))
    (move_index_loop count i old fresh).
Proof.
  intros A count. induction count as [|k IH]; intros i old fresh x.
  - reflexivity.
  - cbn [move_index_loop relocate_next].
    destruct (relocate_next i old fresh) as [[os fs]|]; [apply IH|reflexivity].
Qed.
Theorem move_index_loop_exact : forall A (xs : list A) (tail : list (relocation_slot A)),
  move_index_loop (List.length xs) 0 (map RelocationLive xs)
    (repeat RelocationVacant (List.length xs) ++ tail) =
  Some (repeat RelocationMoved (List.length xs), map RelocationLive xs ++ tail).
Proof.
  intros A xs. induction xs as [|x xs IH]; intros tail.
  - reflexivity.
  - cbn [List.length map repeat app move_index_loop relocate_next].
    rewrite move_index_loop_prefix, IH. reflexivity.
Qed.

(* The second C++ loop starts at size_ and destroys slot i-1. Retiring a
   still-live or already retired object is rejected, not a no-op. *)
Fixpoint retire_at {A} (i : nat) (old : list (relocation_slot A))
    : option (list (relocation_slot A)) :=
  match i, old with
  | O, RelocationMoved :: xs => Some (RelocationVacant :: xs)
  | S j, RelocationMoved :: xs => option_map (cons RelocationMoved) (retire_at j xs)
  | _, _ => None end.
Fixpoint retire_index_loop {A} (count : nat) (old : list (relocation_slot A))
    : option (list (relocation_slot A)) :=
  match count with
  | O => Some old
  | S k => match retire_at k old with
    | Some os => retire_index_loop k os
    | None => None end
  end.
Lemma retire_at_last : forall A n (tail : list (relocation_slot A)),
  retire_at n (repeat RelocationMoved (S n) ++ tail) =
    Some (repeat RelocationMoved n ++ RelocationVacant :: tail).
Proof.
  intros A n. induction n as [|n IH]; intros tail.
  - reflexivity.
  - cbn [repeat app retire_at]. cbn [repeat app] in IH. rewrite IH. reflexivity.
Qed.
Lemma relocation_repeat_snoc : forall A (x : A) n (tail : list A),
  repeat x n ++ x :: tail = repeat x (S n) ++ tail.
Proof.
  intros A x n. induction n as [|n IH]; intros tail; simpl.
  - reflexivity.
  - now rewrite IH.
Qed.
Theorem retire_index_loop_exact : forall A n (tail : list (relocation_slot A)),
  retire_index_loop n (repeat RelocationMoved n ++ tail) =
    Some (repeat RelocationVacant n ++ tail).
Proof.
  intros A n. induction n as [|n IH]; intros tail.
  - reflexivity.
  - cbn [retire_index_loop]. rewrite retire_at_last, IH, relocation_repeat_snoc.
    reflexivity.
Qed.
Lemma retire_at_live_refused : forall A (x : A) (tail : list (relocation_slot A)),
  retire_at 0 (RelocationLive x :: tail) = None.
Proof. reflexivity. Qed.
Lemma retire_at_vacant_refused : forall A (tail : list (relocation_slot A)),
  retire_at 0 (RelocationVacant :: tail) = None.
Proof. reflexivity. Qed.

Definition execute_indexed_relocation {A} (size : nat) (old fresh : list (relocation_slot A)) :=
  match move_index_loop size 0 old fresh with
  | Some (moved, constructed) =>
      match retire_index_loop size moved with
      | Some retired => Some (retired, constructed)
      | None => None end
  | None => None end.
Theorem indexed_relocation_exact : forall A (xs : list A) (tail : list (relocation_slot A)),
  execute_indexed_relocation (List.length xs) (map RelocationLive xs)
    (repeat RelocationVacant (List.length xs) ++ tail) =
  Some (repeat RelocationVacant (List.length xs), map RelocationLive xs ++ tail).
Proof.
  intros. unfold execute_indexed_relocation. rewrite move_index_loop_exact.
  pose proof (@retire_index_loop_exact A (List.length xs) []) as Retired.
  rewrite !app_nil_r in Retired. rewrite Retired. reflexivity.
Qed.
(* Bounds for the size_t induction variables and the two slot accesses.
   The host still owes a correctly aligned, disjoint allocation of capacity
   elements, the sizeof(T) bound and nonthrowing relocation primitives. *)
Lemma move_cursor_bounds : forall size requested maximum i,
  size <= requested -> requested <= maximum -> i < size ->
  i < requested /\ S i <= maximum.
Proof. intros; lia. Qed.
Lemma retire_cursor_bounds : forall size maximum i,
  size <= maximum -> 0 < i -> i <= size -> i - 1 < size /\ i - 1 <= maximum.
Proof. intros; lia. Qed.

Fixpoint live_slot_values {A} (slots : list (relocation_slot A)) : option (list A) :=
  match slots with
  | [] => Some []
  | RelocationLive x :: xs => option_map (cons x) (live_slot_values xs)
  | _ => None end.
Lemma live_slot_values_exact : forall A (xs : list A),
  live_slot_values (map RelocationLive xs) = Some xs.
Proof. intros A xs; induction xs; simpl; [reflexivity|now rewrite IHxs]. Qed.
(* The decoded destination is the result of the indexed loops. In growing
   append the preconstructed tail is already live; reserve has an empty
   tail. Neither operation takes its output directly from vector_append. *)
Definition relocated_entries {A} (xs extra : list A) : option (list A) :=
  match execute_indexed_relocation (List.length xs) (map RelocationLive xs)
    (repeat RelocationVacant (List.length xs) ++ map RelocationLive extra) with
  | Some (_, constructed) => live_slot_values constructed
  | None => None end.
Theorem relocated_entries_exact : forall A (xs extra : list A),
  relocated_entries xs extra = Some (xs ++ extra).
Proof.
  intros. unfold relocated_entries. rewrite indexed_relocation_exact, <- map_app.
  apply live_slot_values_exact.
Qed.

Definition frame_buffer_relocate {A} (v : vector_state A) requested :=
  set_vector_buffer (vector_with_entries v (transfer_prefix (vector_entries v) []))
    (S (vector_epoch v)) requested.
Theorem frame_buffer_relocate_exact : forall A (v : vector_state A) requested,
  frame_buffer_relocate v requested = set_vector_buffer v (S (vector_epoch v)) requested.
Proof.
  intros. unfold frame_buffer_relocate. rewrite transfer_prefix_exact. simpl.
  destruct v; reflexivity.
Qed.

Theorem frame_buffer_relocation_slot_refinement : forall A (v : vector_state A) requested
    (tail : list (relocation_slot (nat * A))),
  execute_slot_relocation (map RelocationLive (vector_entries v))
    (repeat RelocationVacant (List.length (vector_entries v)) ++ tail) =
  Some (repeat RelocationVacant (List.length (vector_entries v)),
        map RelocationLive (vector_entries (frame_buffer_relocate v requested)) ++ tail).
Proof.
  intros. rewrite execute_slot_relocation_exact, frame_buffer_relocate_exact.
  destruct v; reflexivity.
Qed.

Definition frame_buffer_push_failure {A} (v : vector_state A) maximum
    (allocation construction : option exception_kind) :=
  if vector_size v <? vector_capacity v then construction else
  if S (vector_size v) <=? maximum then
    match allocation with Some ex => Some ex | None => construction end
  else Some AllocationFailure.

(* Growth constructs the new last element before moving the old prefix.
   Failure of either allocation or that construction leaves the original
   owner, stamps, capacity and entries intact. The nonthrowing relocation
   loop runs only after successful construction. *)
Definition frame_buffer_push {A} (x : A) maximum
    (allocation construction : option exception_kind) : computation (vector_state A) unit := fun v =>
  if vector_size v <? vector_capacity v then
    match construction with
    | Some ex => Raised v ex
    | None => Returned (vector_append v x (vector_epoch v) (vector_capacity v)) tt end
  else if S (vector_size v) <=? maximum then
    match allocation with
    | Some ex => Raised v ex
    | None => match construction with
      | Some ex => Raised v ex
      | None => match relocated_entries (vector_entries v) [(vector_next_stamp v, x)] with
        | Some entries => Returned
            {| vector_identity := vector_identity v; vector_epoch := S (vector_epoch v);
               vector_capacity := S (vector_size v); vector_next_stamp := S (vector_next_stamp v);
               vector_entries := entries |} tt
        | None => Undefined end end end
  else Raised v AllocationFailure.

Theorem frame_buffer_push_projection : forall A (v : vector_state A) x maximum allocation construction,
  frame_buffer_push x maximum allocation construction v =
  vector_push x (S (vector_size v)) (frame_buffer_push_failure v maximum allocation construction) v.
Proof.
  intros. unfold frame_buffer_push, frame_buffer_push_failure, vector_push.
  destruct (vector_size v <? vector_capacity v) eqn:Spare.
  - destruct construction; reflexivity.
  - destruct (S (vector_size v) <=? maximum); [|reflexivity].
    destruct allocation; [reflexivity|]. destruct construction; [reflexivity|].
    rewrite Nat.leb_refl, relocated_entries_exact. reflexivity.
Qed.
Theorem frame_buffer_push_failure_atomic : forall A (v w : vector_state A) x maximum allocation construction ex,
  frame_buffer_push x maximum allocation construction v = Raised w ex -> w = v.
Proof.
  intros. rewrite frame_buffer_push_projection in H. symmetry. eapply vector_push_exception_unchanged; eauto.
Qed.
Theorem frame_buffer_push_no_undefined : forall A (v : vector_state A) x maximum allocation construction,
  frame_buffer_push x maximum allocation construction v <> Undefined.
Proof.
  intros. unfold frame_buffer_push. destruct (vector_size v <? vector_capacity v).
  - destruct construction; discriminate.
  - destruct (S (vector_size v) <=? maximum); [|discriminate].
    destruct allocation; [discriminate|]. destruct construction; [discriminate|].
    rewrite relocated_entries_exact. discriminate.
Qed.
Theorem frame_buffer_push_success : forall A (v w : vector_state A) x maximum allocation construction,
  vector_wf v -> frame_buffer_push x maximum allocation construction v = Returned w tt ->
  vector_wf w /\ vector_values w = vector_values v ++ [x].
Proof.
  intros. rewrite frame_buffer_push_projection in H0. split;
    [eapply vector_push_wf | eapply vector_push_values]; eauto.
Qed.
Definition frame_buffer_reserve_failure requested maximum (allocation : option exception_kind) :=
  if requested <=? maximum then allocation else Some AllocationFailure.
Definition frame_buffer_reserve {A} requested maximum allocation : computation (vector_state A) unit := fun v =>
  if requested <=? vector_capacity v then Returned v tt else
  if requested <=? maximum then
    match allocation with Some ex => Raised v ex
    | None => match relocated_entries (vector_entries v) [] with
      | Some entries => Returned (vector_with_entries
          (set_vector_buffer v (S (vector_epoch v)) requested) entries) tt
      | None => Undefined end end
  else Raised v AllocationFailure.
Theorem frame_buffer_reserve_projection : forall A (v : vector_state A) requested maximum allocation,
  frame_buffer_reserve requested maximum allocation v =
  vector_reserve requested requested (frame_buffer_reserve_failure requested maximum allocation) v.
Proof.
  intros. unfold frame_buffer_reserve, frame_buffer_reserve_failure, vector_reserve.
  destruct (requested <=? vector_capacity v); [reflexivity|].
  destruct (requested <=? maximum); [|reflexivity]. destruct allocation; [reflexivity|].
  rewrite Nat.leb_refl, relocated_entries_exact, app_nil_r. destruct v; reflexivity.
Qed.
Theorem frame_buffer_reserve_success : forall A (v w : vector_state A) requested maximum allocation,
  vector_wf v -> frame_buffer_reserve requested maximum allocation v = Returned w tt ->
  vector_wf w /\ vector_values w = vector_values v.
Proof.
  intros. rewrite frame_buffer_reserve_projection in H0. split;
    [eapply reserve_preserves_wf | eapply reserve_preserves_value]; eauto.
Qed.

(* Invalid accesses are explicit exceptions in the dedicated C++ buffer,
   not unchecked memory operations. The old abstract vector model denotes
   invalid operations by Undefined; the existing checker safety proofs
   establish that those branches cannot be reached in admitted executions. *)
Definition frame_buffer_pop {A} : computation (vector_state A) unit := fun v =>
  match vector_entries v with
  | [] => Raised v OtherException
  | _::_ => Returned (vector_with_entries v (removelast (vector_entries v))) tt end.
Theorem frame_buffer_pop_projection : forall A (v : vector_state A),
  vector_entries v <> [] -> frame_buffer_pop v = vector_pop v.
Proof. intros. unfold frame_buffer_pop, vector_pop. destruct (vector_entries v); [contradiction|reflexivity]. Qed.
Definition frame_buffer_read {A} i : computation (vector_state A) A := fun v =>
  match nth_error (vector_entries v) i with
  | Some (_,x) => Returned v x | None => Raised v OtherException end.
Theorem frame_buffer_read_projection : forall A (v : vector_state A) i,
  i < vector_size v -> frame_buffer_read i v = vector_subscript i v.
Proof.
  intros. unfold frame_buffer_read, vector_subscript.
  destruct (nth_error (vector_entries v) i) as [[stamp x]|] eqn:E; [reflexivity|].
  apply nth_error_None in E. unfold vector_size in H. lia.
Qed.
(* The existing checker domain rejects an invalid slot operation before
   entering the container. Keep its stricter Undefined marker outside that
   domain; the actual native container also checks and throws defensively. *)
Definition frame_buffer_pop_admitted {A} : computation (vector_state A) unit := fun v =>
  match vector_entries v with [] => Undefined | _::_ => frame_buffer_pop v end.
Theorem frame_buffer_pop_admitted_projection : forall A (v : vector_state A),
  frame_buffer_pop_admitted v = vector_pop v.
Proof.
  intros. unfold frame_buffer_pop_admitted, frame_buffer_pop, vector_pop.
  destruct (vector_entries v); reflexivity.
Qed.
Definition frame_buffer_read_admitted {A} i : computation (vector_state A) A := fun v =>
  if i <? vector_size v then frame_buffer_read i v else Undefined.
Theorem frame_buffer_read_admitted_projection : forall A (v : vector_state A) i,
  frame_buffer_read_admitted i v = vector_subscript i v.
Proof.
  intros. unfold frame_buffer_read_admitted. destruct (i <? vector_size v) eqn:B.
  - apply Nat.ltb_lt in B. now apply frame_buffer_read_projection.
  - apply Nat.ltb_ge in B. unfold vector_subscript, vector_size in *.
    assert (E : nth_error (vector_entries v) i = None) by (apply nth_error_None; exact B).
    now rewrite E.
Qed.
Fixpoint destroy_slots {A} (xs : list A) : list A :=
  match xs with [] => [] | _::rest => destroy_slots rest end.
Lemma destroy_slots_empty : forall A (xs : list A), destroy_slots xs = [].
Proof. induction xs; simpl; auto. Qed.
Definition frame_buffer_clear {A} : computation (vector_state A) unit := fun v =>
  Returned (vector_with_entries v (destroy_slots (rev (vector_entries v)))) tt.
Theorem frame_buffer_clear_projection : forall A (v : vector_state A),
  frame_buffer_clear v = vector_clear v.
Proof. intros. unfold frame_buffer_clear, vector_clear. now rewrite destroy_slots_empty. Qed.

Local Open Scope string_scope.
Local Open Scope list_scope.
Definition frame_buffer_source : list string := [
  "#pragma once";
  "";
  "#include <cstddef>";
  "#include <limits>";
  "#include <memory>";
  "#include <new>";
  "#include <span>";
  "#include <type_traits>";
  "#include <utility>";
  "";
  "namespace cppl::kernel {";
  "";
  "// Internal checker storage. Unlike std::vector, growth is exactly the";
  "// requested capacity, and every lifetime transition is visible here.";
  "// T's relocation and destruction cannot throw; new entries may throw.";
  "struct InvalidFrameAccess {};";
  "";
  "template <class T> class FrameBuffer {";
  "    static_assert(std::is_nothrow_move_constructible_v<T>);";
  "    static_assert(std::is_nothrow_destructible_v<T>);";
  "";
  "  public:";
  "    FrameBuffer() noexcept = default;";
  "    FrameBuffer(const FrameBuffer&) = delete;";
  "    FrameBuffer& operator=(const FrameBuffer&) = delete;";
  "    FrameBuffer(FrameBuffer&&) = delete;";
  "    FrameBuffer& operator=(FrameBuffer&&) = delete;";
  "    ~FrameBuffer() noexcept {";
  "        clear();";
  "        if (data_ != nullptr)";
  "            allocator_.deallocate(data_, capacity_);";
  "    }";
  "";
  "    [[nodiscard]] std::size_t size() const noexcept {";
  "        return size_;";
  "    }";
  "    [[nodiscard]] std::size_t capacity() const noexcept {";
  "        return capacity_;";
  "    }";
  "    [[nodiscard]] const T* data() const noexcept {";
  "        return data_;";
  "    }";
  "    [[nodiscard]] operator std::span<const T>() const noexcept {";
  "        return {data_, size_};";
  "    }";
  "";
  "    [[nodiscard]] const T& operator[](std::size_t index) const {";
  "        if (index >= size_)";
  "            throw InvalidFrameAccess{};";
  "        return data_[index];";
  "    }";
  "";
  "    [[nodiscard]] static constexpr std::size_t max_size() noexcept {";
  "        constexpr auto bytes = std::numeric_limits<std::size_t>::max() / sizeof(T);";
  "        constexpr auto distance = std::numeric_limits<std::ptrdiff_t>::max();";
  "        return std::cmp_less(distance, bytes) ? static_cast<std::size_t>(distance) : bytes;";
  "    }";
  "";
  "    void reserve(std::size_t requested) {";
  "        if (requested <= capacity_)";
  "            return;";
  "        T* fresh = allocate(requested);";
  "        relocate(fresh, requested);";
  "    }";
  "";
  "    void push_back(const T& value) {";
  "        append(value);";
  "    }";
  "    void push_back(T&& value) {";
  "        append(std::move(value));";
  "    }";
  "";
  "    void pop_back() {";
  "        if (size_ == 0)";
  "            throw InvalidFrameAccess{};";
  "        --size_;";
  "        std::destroy_at(data_ + size_);";
  "    }";
  "";
  "    void clear() noexcept {";
  "        while (size_ != 0) {";
  "            --size_;";
  "            std::destroy_at(data_ + size_);";
  "        }";
  "    }";
  "";
  "  private:";
  "    [[nodiscard]] T* allocate(std::size_t count) {";
  "        if (count > max_size())";
  "            throw std::bad_array_new_length{};";
  "        return allocator_.allocate(count);";
  "    }";
  "";
  "    // The fresh buffer has no live prefix yet. It may already contain the";
  "    // appended element at size_. Moving the old prefix is nonthrowing.";
  "    void relocate(T* fresh, std::size_t requested) noexcept {";
  "        for (std::size_t i = 0; i < size_; ++i)";
  "            std::construct_at(fresh + i, std::move(data_[i]));";
  "        for (std::size_t i = size_; i != 0; --i)";
  "            std::destroy_at(data_ + (i - 1));";
  "        if (data_ != nullptr)";
  "            allocator_.deallocate(data_, capacity_);";
  "        data_ = fresh;";
  "        capacity_ = requested;";
  "    }";
  "";
  "    template <class U> void append(U&& value) {";
  "        if (size_ < capacity_) {";
  "            std::construct_at(data_ + size_, std::forward<U>(value));";
  "            ++size_;";
  "            return;";
  "        }";
  "        if (size_ == max_size())";
  "            throw std::bad_array_new_length{};";
  "        const std::size_t requested = size_ + 1;";
  "        T* fresh = allocate(requested);";
  "        // Construct before relocating: a failed copy cannot change the old";
  "        // buffer, and a const-reference argument may name an old element.";
  "        try {";
  "            std::construct_at(fresh + size_, std::forward<U>(value));";
  "        } catch (...) {";
  "            allocator_.deallocate(fresh, requested);";
  "            throw;";
  "        }";
  "        relocate(fresh, requested);";
  "        ++size_;";
  "    }";
  "";
  "    std::allocator<T> allocator_;";
  "    T* data_ = nullptr;";
  "    std::size_t size_ = 0;";
  "    std::size_t capacity_ = 0;";
  "};";
  "";
  "} // namespace cppl::kernel"
].
Definition compile_frame_buffer (source : list string) : bool :=
  if list_eq_dec string_dec source frame_buffer_source then true else false.
Theorem frame_buffer_source_exact : forall src, compile_frame_buffer src = true -> src = frame_buffer_source.
Proof. intros. unfold compile_frame_buffer in H. destruct (list_eq_dec string_dec src frame_buffer_source); [assumption|discriminate]. Qed.
Definition execute_frame_buffer_push {A} src (x : A) maximum allocation construction v :=
  if compile_frame_buffer src then Some (frame_buffer_push x maximum allocation construction v) else None.
Theorem frame_buffer_source_push_refinement : forall A src (x : A) maximum allocation construction v r,
  execute_frame_buffer_push src x maximum allocation construction v = Some r ->
  src = frame_buffer_source /\
  r = vector_push x (S (vector_size v)) (frame_buffer_push_failure v maximum allocation construction) v.
Proof.
  intros. unfold execute_frame_buffer_push in H. destruct (compile_frame_buffer src) eqn:E; [|discriminate].
  inversion H; subst r. split; [now apply frame_buffer_source_exact|apply frame_buffer_push_projection].
Qed.

(* Admission is exact source recognition. The result below concerns the
   represented operations; it does not assert compiler/allocator fidelity. *)
Definition execute_frame_buffer_relocation {A} src (v : vector_state A) (requested : nat)
    (tail : list (relocation_slot (nat * A))) :=
  if compile_frame_buffer src then
    execute_indexed_relocation (List.length (vector_entries v)) (map RelocationLive (vector_entries v))
      (repeat RelocationVacant (List.length (vector_entries v)) ++ tail)
  else None.
Theorem frame_buffer_source_relocation_refinement : forall A src (v : vector_state A) requested
    (tail : list (relocation_slot (nat * A))),
  compile_frame_buffer src = true ->
  execute_frame_buffer_relocation src v requested tail =
    Some (repeat RelocationVacant (List.length (vector_entries v)),
          map RelocationLive (vector_entries (frame_buffer_relocate v requested)) ++ tail).
Proof.
  intros A src v requested tail E. unfold execute_frame_buffer_relocation.
  rewrite E, indexed_relocation_exact, frame_buffer_relocate_exact.
  destruct v; reflexivity.
Qed.
