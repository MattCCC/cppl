(* Complete, narrowly admitted source syntax of kernel/include/.../box.hpp.
   The eleven method declarations/bodies are fixed and interpreted through the
   ownership transitions in NativeOwnedStorage. Unknown source is not executed.
   This is a whitelist of a concrete C++ fragment, not a C++ parser or a
   verification of the standard library/compiler. *)
From Stdlib Require Import List String Bool Arith.
From CppL Require Import NativeExecution NativeOwnedStorage.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.

Inductive box_method := Make | CopyConstruct | CopyAssign | MoveConstruct
  | MoveAssign | Destroy | Deref | Arrow | Get | Equal | Peek.
Definition methods : list box_method := [Make; CopyConstruct; CopyAssign;
  MoveConstruct; MoveAssign; Destroy; Deref; Arrow; Peek; Get; Equal].
Definition render_method (m : box_method) : list string :=
  match m with
  | Make => ["    explicit Box(T value) : value_(std::make_unique<T>(std::move(value))) {}"; ""]
  | CopyConstruct => ["    Box(const Box& other) : value_(std::make_unique<T>(other.get())) {}"; ""]
  | CopyAssign => ["    Box& operator=(const Box& other) {";
      "        if (this != &other) {";
      "            value_ = std::make_unique<T>(other.get());";
      "        }"; "        return *this;"; "    }"; ""]
  | MoveConstruct => ["    Box(Box&&) noexcept = default;"]
  | MoveAssign => ["    Box& operator=(Box&&) noexcept = default;"]
  | Destroy => ["    ~Box() = default;"; ""]
  | Deref => ["    const T& operator*() const {"; "        return get();"; "    }"]
  | Arrow => ["    const T* operator->() const {"; "        return std::addressof(get());"; "    }"]
  | Peek => ["    const T* get_if() const noexcept {"; "        return value_.get();"; "    }"]
  | Get => ["    const T& get() const {"; "        if (!value_) {";
      "            throw InvalidBoxAccess{};"; "        }"; "        return *value_;"; "    }"; ""]
  | Equal => ["    friend bool operator==(const Box& lhs, const Box& rhs) {";
      "        return lhs.get() == rhs.get();"; "    }"; ""]
  end.
Definition box_header : list string :=
  ["#pragma once"; ""; "#include <memory>"; "#include <utility>"; "";
   "namespace cppl::kernel {"; ""; "struct InvalidBoxAccess {};"; "";
   "// Value-semantics indirection for recursive formal structures."; "//";
   "// Recursive core data (a proposition inside a quantifier, a proof term inside a";
   "// rule) needs indirection, but pointer identity must never become semantic";
   "// identity. Box copies deeply and compares structurally, so two independently";
   "// constructed equal structures remain equal and no address is observable."; "//";
   "// A moved-from Box is live but empty. All value access fails by exception;";
   "// get_if() is the explicit nullable observation, never a proof value.";
   "template <typename T> class Box {"; "  public:"] ++
  List.flat_map render_method methods ++
  ["  private:"; "    std::unique_ptr<T> value_;"; "};"; ""; "} // namespace cppl::kernel"].

Fixpoint lines_eqb (xs ys : list string) : bool :=
  match xs, ys with
  | [], [] => true
  | x::xs', y::ys' => String.eqb x y && lines_eqb xs' ys'
  | _, _ => false
  end.
Lemma lines_eqb_exact : forall xs ys, lines_eqb xs ys = true <-> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros ys; destruct ys as [|y ys]; simpl.
  - split; intros _; reflexivity.
  - split; intros H; discriminate H.
  - split; intros H; discriminate H.
  - split; intros E.
    + apply andb_true_iff in E as [H K]. apply String.eqb_eq in H.
      apply IH in K. congruence.
    + inversion E; subst. apply andb_true_iff. split; [apply String.eqb_refl|apply IH; reflexivity].
Qed.
Definition admits_box_source (src : list string) := lines_eqb src box_header.
Theorem admitted_box_source_exact : forall src,
  admits_box_source src = true -> src = box_header.
Proof. intros src E. unfold admits_box_source in E. now apply lines_eqb_exact in E. Qed.

(* The incoming moved argument is already a live T value. All potentially
   throwing argument evaluations occur before the method enters. Copy and
   allocation failure are explicit effects. References returned by operator*
   and get are addresses; only get_if may return null. The abstract payload's
   equality must separately be proved pure and structural. *)
Inductive invocation (A : Type) :=
| CallMake : nat -> A -> allocation_outcome -> invocation A
| CallCopy : nat -> nat -> allocation_outcome -> invocation A
| CallCopyAssign : nat -> nat -> allocation_outcome -> invocation A
| CallMove : nat -> nat -> invocation A
| CallMoveAssign : nat -> nat -> invocation A
| CallDestroy : nat -> invocation A
| CallDeref : nat -> invocation A
| CallArrow : nat -> invocation A
| CallGet : nat -> invocation A
| CallEqual : nat -> nat -> invocation A
| CallPeek : nat -> invocation A.
Arguments CallMake {A} _ _ _.
Arguments CallCopy {A} _ _ _.
Arguments CallCopyAssign {A} _ _ _.
Arguments CallMove {A} _ _.
Arguments CallMoveAssign {A} _ _.
Arguments CallDestroy {A} _.
Arguments CallDeref {A} _.
Arguments CallArrow {A} _.
Arguments CallGet {A} _.
Arguments CallEqual {A} _ _.
Arguments CallPeek {A} _.
Inductive method_result := VoidResult | OwnerReference : nat -> method_result
  | ValueReference : nat -> method_result | NullablePointer : option nat -> method_result
  | BooleanResult : bool -> method_result.

Definition method_of {A} (call : invocation A) : box_method :=
  match call with
  | CallMake _ _ _ => Make | CallCopy _ _ _ => CopyConstruct
  | CallCopyAssign _ _ _ => CopyAssign | CallMove _ _ => MoveConstruct
  | CallMoveAssign _ _ => MoveAssign | CallDestroy _ => Destroy
  | CallDeref _ => Deref | CallArrow _ => Arrow | CallGet _ => Get
  | CallEqual _ _ => Equal | CallPeek _ => Peek
  end.
Definition result_map {S A B} (f : A -> B) (c : computation S A) : computation S B :=
  bind c (fun a => pure (f a)).
Lemma result_map_returned : forall S A B (f : A -> B) (c : computation S A) s t b,
  result_map f c s = Returned t b -> exists a, c s = Returned t a /\ f a = b.
Proof.
  intros S A B f c s t b E. unfold result_map in E.
  apply bind_returned in E as [u [a [C E]]]. unfold pure in E. inversion E; subst.
  exists a. auto.
Qed.
Definition execute_method_raw {A} (eqb : A -> A -> bool) (call : invocation A)
    : computation (memory A) method_result :=
  match call with
  | CallMake dst v f => result_map (fun _ => VoidResult) (box_make dst v f)
  | CallCopy src dst f => result_map (fun _ => VoidResult) (box_copy src dst f)
  | CallCopyAssign src dst f => result_map (fun _ => OwnerReference dst) (box_copy_assign src dst f)
  | CallMove src dst => no_throw (result_map (fun _ => VoidResult) (box_move src dst))
  | CallMoveAssign src dst => no_throw (result_map (fun _ => OwnerReference dst) (box_move_assign src dst))
  | CallDestroy i => no_throw (result_map (fun _ => VoidResult) (box_destroy i))
  | CallDeref i | CallGet i => no_throw (result_map ValueReference (reference_to i))
  | CallArrow i | CallPeek i => no_throw (result_map NullablePointer (box_arrow i))
  | CallEqual i j => result_map BooleanResult (box_equal eqb i j)
  end.
(* The checked value operations all enter get() before accessing the payload.
   Only a live empty slot is a checked exception. Calling a method on a dead
   object, or constructing over a live destination, is still outside its contract. *)
Definition slot_emptyb {A} (s : memory A) i :=
  match slots s i with Some None => true | _ => false end.
Definition slot_liveb {A} (s : memory A) i :=
  match slots s i with Some _ => true | None => false end.
Definition empty_value_call {A} (s : memory A) (call : invocation A) : bool :=
  match call with
  | CallCopy src dst _ => slot_emptyb s src && negb (slot_liveb s dst)
  | CallCopyAssign src dst _ => negb (Nat.eqb src dst) && slot_emptyb s src && slot_liveb s dst
  | CallDeref i | CallArrow i | CallGet i => slot_emptyb s i
  | CallEqual i j => slot_liveb s i && slot_liveb s j && (slot_emptyb s i || slot_emptyb s j)
  | _ => false end.
Definition execute_method {A} (eqb : A -> A -> bool) (call : invocation A)
    : computation (memory A) method_result := fun s =>
  if empty_value_call s call then Raised s InvalidBoxFailure else execute_method_raw eqb call s.
Theorem checked_box_success_refines_raw : forall A eqb (call : invocation A) s t r,
  execute_method eqb call s = Returned t r ->
  empty_value_call s call = false /\ execute_method_raw eqb call s = Returned t r.
Proof.
  intros A eqb call s t r E. unfold execute_method in E.
  destruct (empty_value_call s call) eqn:B; [discriminate|auto].
Qed.
Theorem checked_box_empty_raises_unchanged : forall A eqb (call : invocation A) s,
  empty_value_call s call = true -> execute_method eqb call s = Raised s InvalidBoxFailure.
Proof. intros. unfold execute_method. now rewrite H. Qed.
Theorem checked_box_get_empty : forall A eqb (s : memory A) i,
  slots s i = Some None -> execute_method eqb (CallGet i) s = Raised s InvalidBoxFailure.
Proof. intros. apply checked_box_empty_raises_unchanged. cbn [empty_value_call]. unfold slot_emptyb. now rewrite H. Qed.
Theorem checked_box_deref_empty : forall A eqb (s : memory A) i,
  slots s i = Some None -> execute_method eqb (CallDeref i) s = Raised s InvalidBoxFailure.
Proof. intros. apply checked_box_empty_raises_unchanged. cbn [empty_value_call]. unfold slot_emptyb. now rewrite H. Qed.
Theorem checked_box_arrow_empty : forall A eqb (s : memory A) i,
  slots s i = Some None -> execute_method eqb (CallArrow i) s = Raised s InvalidBoxFailure.
Proof. intros. apply checked_box_empty_raises_unchanged. cbn [empty_value_call]. unfold slot_emptyb. now rewrite H. Qed.
Theorem checked_box_copy_empty : forall A eqb (s : memory A) i j f,
  slots s i = Some None -> slots s j = None ->
  execute_method eqb (CallCopy i j f) s = Raised s InvalidBoxFailure.
Proof. intros. apply checked_box_empty_raises_unchanged. cbn [empty_value_call]. unfold slot_emptyb, slot_liveb. now rewrite H,H0. Qed.
Theorem checked_box_assign_empty : forall A eqb (s : memory A) i j p f,
  i <> j -> slots s i = Some None -> slots s j = Some p ->
  execute_method eqb (CallCopyAssign i j f) s = Raised s InvalidBoxFailure.
Proof.
  intros A eqb s i j p f N E D. apply checked_box_empty_raises_unchanged.
  cbn [empty_value_call]. unfold slot_emptyb, slot_liveb. apply Nat.eqb_neq in N. now rewrite N,E,D.
Qed.
Theorem checked_box_equal_empty_left : forall A eqb (s : memory A) i j p,
  slots s i = Some None -> slots s j = Some p ->
  execute_method eqb (CallEqual i j) s = Raised s InvalidBoxFailure.
Proof. intros. apply checked_box_empty_raises_unchanged. cbn [empty_value_call]. unfold slot_emptyb, slot_liveb. now rewrite H,H0. Qed.
Theorem checked_box_equal_empty_right : forall A eqb (s : memory A) i j p,
  slots s i = Some p -> slots s j = Some None ->
  execute_method eqb (CallEqual i j) s = Raised s InvalidBoxFailure.
Proof.
  intros. apply checked_box_empty_raises_unchanged. cbn [empty_value_call]. unfold slot_emptyb, slot_liveb.
  rewrite H,H0. destruct p; reflexivity.
Qed.
Theorem checked_box_peek_empty : forall A eqb (s : memory A) i,
  slots s i = Some None -> execute_method eqb (CallPeek i) s = Returned s (NullablePointer None).
Proof. intros. unfold execute_method, empty_value_call, execute_method_raw, no_throw, result_map, box_arrow, bind, pure. now rewrite H. Qed.
Theorem checked_box_get_dead : forall A eqb (s : memory A) i,
  slots s i = None -> execute_method eqb (CallGet i) s = Undefined.
Proof. intros. unfold execute_method, empty_value_call, slot_emptyb, execute_method_raw, no_throw, result_map, reference_to, bind, pure. now rewrite H. Qed.
Theorem checked_box_assign_self_empty : forall A eqb (s : memory A) i f,
  slots s i = Some None -> execute_method eqb (CallCopyAssign i i f) s = Returned s (OwnerReference i).
Proof.
  intros. unfold execute_method, empty_value_call. rewrite Nat.eqb_refl. cbn [negb andb].
  unfold execute_method_raw, result_map, box_copy_assign, bind, pure. now rewrite H,Nat.eqb_refl.
Qed.
Definition execute_box_source {A} (source : list string) eqb (call : invocation A) (s : memory A)
    : option (outcome (memory A) method_result) :=
  if admits_box_source source then Some (execute_method eqb call s) else None.

Lemma noexcept_returned : forall S A (c : computation S A) s t a,
  no_throw c s = Returned t a -> c s = Returned t a.
Proof. intros S A c s t a E. unfold no_throw in E. destruct (c s); try discriminate. exact E. Qed.
Lemma reference_read_only : forall A (s t : memory A) i a,
  reference_to i s = Returned t a -> s = t.
Proof. intros. apply reference_denotes_value in H. exact (proj1 H). Qed.
Lemma arrow_read_only : forall A (s t : memory A) i p,
  box_arrow i s = Returned t p -> s = t.
Proof. intros A s t i p E. unfold box_arrow in E. destruct (slots s i); inversion E; reflexivity. Qed.

Theorem every_box_method_preserves_wf : forall A eqb (call : invocation A) s t result,
  memory_wf s -> execute_method eqb call s = Returned t result -> memory_wf t.
Proof.
  intros A eqb call s t result W E. apply checked_box_success_refines_raw in E as [_ E].
  destruct call; cbn [execute_method_raw] in E;
    try (apply noexcept_returned in E); apply result_map_returned in E as [r [E _]].
  - destruct r. eapply box_make_wf; eauto.
  - destruct r. eapply box_copy_wf; eauto.
  - destruct r. eapply box_copy_assign_wf; eauto.
  - destruct r. eapply box_move_wf; eauto.
  - destruct r. eapply box_move_assign_wf; eauto.
  - destruct r. eapply box_destroy_wf; eauto.
  - apply reference_read_only in E. subst t. exact W.
  - apply arrow_read_only in E. subst t. exact W.
  - apply reference_read_only in E. subst t. exact W.
  - apply box_equality_value in E as [x [y [_ [_ [S _]]]]]. subst t. exact W.
  - apply arrow_read_only in E. subst t. exact W.
Qed.
Theorem admitted_box_execution_preserves_wf : forall A source eqb (call : invocation A) s t r,
  memory_wf s -> execute_box_source source eqb call s = Some (Returned t r) ->
  source = box_header /\ memory_wf t.
Proof.
  intros A source eqb call s t r W E. unfold execute_box_source in E.
  destruct (admits_box_source source) eqn:S; [|discriminate]. injection E as K.
  split; [now apply admitted_box_source_exact|]. eapply every_box_method_preserves_wf; eauto.
Qed.
Theorem changed_box_source_refused : forall A source eqb (call : invocation A) s,
  source <> box_header -> execute_box_source source eqb call s = None.
Proof.
  intros A source eqb call s N. unfold execute_box_source.
  destruct (admits_box_source source) eqn:E; [|reflexivity].
  apply admitted_box_source_exact in E. contradiction.
Qed.

(* Small machine-checked examples. The native regression program exercises
   the same transitions using the original Box header, including exceptions. *)
Definition one_box := allocate (@empty_memory nat) 0 42.
Definition two_boxes := allocate one_box 1 7.
Example independent_box_copy : box_copy 0 2 None two_boxes =
  Returned (allocate two_boxes 2 42) tt.
Proof. reflexivity. Qed.
Example box_assignment_rolls_back : box_copy_assign 0 1 (Some CopyFailure) two_boxes =
  Raised two_boxes CopyFailure.
Proof. reflexivity. Qed.
Example box_move_clears_source : read_owned (transfer one_box 0 1 (Some 0)) 0 = None.
Proof. reflexivity. Qed.
Example box_copy_self_is_identity : box_copy_assign 0 0 (Some CopyFailure) two_boxes = Returned two_boxes tt.
Proof. reflexivity. Qed.
