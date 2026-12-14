(* Post-publication capability refinement. Each live handle is either empty
   after a move, or holds one entire proposition that the kernel published.
   No successful or exceptional operation can synthesize a mixed proposition.
   The model tracks values and transfer, not the linked variant implementation. *)
From Stdlib Require Import List String Bool Arith Lia ZArith.
From CppL Require Import Syntax Semantics NativeBoxSource NativePhysicalFrames
  NativeConfiguredCheck NativeBudget NativeExecution NativeRecursiveLifetime Linear KernelFuel NativeLayoutInjectivity NativeRecursiveValue.
Import ListNotations.
Local Open Scope nat_scope.

Section HandleValues.
Context {A : Type}.
Definition acceptance_handles := nat -> option A.
Definition set_acceptance_handle (s : acceptance_handles) (slot : nat) (value : option A) : acceptance_handles :=
  fun i => if Nat.eqb i slot then value else s i.
Definition empty_acceptance_handles : acceptance_handles := fun _ => None.
Definition singleton_acceptance_handle (P : A) := set_acceptance_handle empty_acceptance_handles 0 (Some P).

Inductive acceptance_operation :=
| HandleCopy (source destination : nat) (allocation_failed : bool)
| HandleMove (source destination : nat)
| HandleDrop (slot : nat).
(* The same value transfer describes construction into a fresh slot and
   assignment into a live slot. A failure during construction publishes no
   handle; a failure during assignment preserves the previous destination.
   An empty live handle can be copied or moved, but can never publish a value. *)
Definition acceptance_step op (s : acceptance_handles) : acceptance_handles :=
  match op with
  | HandleCopy source destination failed =>
      if Nat.eqb source destination || failed then s
      else set_acceptance_handle s destination (s source)
  | HandleMove source destination =>
      if Nat.eqb source destination then s
      else set_acceptance_handle (set_acceptance_handle s destination (s source)) source None
  | HandleDrop slot => set_acceptance_handle s slot None
  end.
Fixpoint acceptance_trace (ops : list acceptance_operation) (s : acceptance_handles) : acceptance_handles :=
  match ops with [] => s | op :: tail => acceptance_trace tail (acceptance_step op s) end.
Definition acceptance_handles_valid (allowed : A -> Prop) (s : acceptance_handles) : Prop :=
  forall i P, s i = Some P -> allowed P.

Lemma set_acceptance_handle_valid : forall allowed s slot value,
  acceptance_handles_valid allowed s -> (forall P, value = Some P -> allowed P) ->
  acceptance_handles_valid allowed (set_acceptance_handle s slot value).
Proof.
  intros allowed s slot value V W i P R. unfold set_acceptance_handle in R.
  destruct (Nat.eqb i slot); [eapply W|eapply V]; eauto.
Qed.
Theorem acceptance_step_preserves_origin : forall allowed op s,
  acceptance_handles_valid allowed s -> acceptance_handles_valid allowed (acceptance_step op s).
Proof.
  intros allowed [source destination failed|source destination|slot] s V; simpl.
  - destruct (Nat.eqb source destination || failed); [exact V|].
    apply set_acceptance_handle_valid; [exact V|intros P R; eapply V; exact R].
  - destruct (Nat.eqb source destination); [exact V|].
    apply set_acceptance_handle_valid.
    + apply set_acceptance_handle_valid; [exact V|intros P R; eapply V; exact R].
    + intros P R; discriminate.
  - apply set_acceptance_handle_valid; [exact V|intros P R; discriminate].
Qed.
Theorem acceptance_trace_preserves_origin : forall allowed ops s,
  acceptance_handles_valid allowed s -> acceptance_handles_valid allowed (acceptance_trace ops s).
Proof.
  intros allowed ops. induction ops as [|op ops IH]; intros s V; simpl; [exact V|].
  apply IH. now apply acceptance_step_preserves_origin.
Qed.
Theorem acceptance_copy_failure_atomic : forall source destination s,
  acceptance_step (HandleCopy source destination true) s = s.
Proof. intros. simpl. now rewrite orb_true_r. Qed.
Theorem acceptance_copy_preserves_source : forall source destination failed s,
  acceptance_step (HandleCopy source destination failed) s source = s source.
Proof.
  intros. unfold acceptance_step, set_acceptance_handle.
  destruct (Nat.eqb source destination) eqn:E, failed; try reflexivity.
  cbn [orb]. now rewrite E.
Qed.
Theorem acceptance_copy_commit_exact : forall source destination s,
  acceptance_step (HandleCopy source destination false) s destination = s source.
Proof.
  intros. simpl. destruct (Nat.eqb source destination) eqn:E.
  - apply Nat.eqb_eq in E. now subst destination.
  - cbn [orb]. unfold set_acceptance_handle. now rewrite Nat.eqb_refl.
Qed.
Theorem acceptance_move_invalidates : forall source destination s,
  source <> destination -> acceptance_step (HandleMove source destination) s source = None.
Proof.
  intros. simpl. apply Nat.eqb_neq in H. rewrite H. unfold set_acceptance_handle. now rewrite Nat.eqb_refl.
Qed.
Theorem acceptance_move_commit_exact : forall source destination s,
  acceptance_step (HandleMove source destination) s destination = s source.
Proof.
  intros. simpl. destruct (Nat.eqb source destination) eqn:E.
  - apply Nat.eqb_eq in E. now subst destination.
  - assert (R : (destination =? source) = false) by (rewrite Nat.eqb_sym; exact E).
    unfold set_acceptance_handle. now rewrite R, Nat.eqb_refl.
Qed.
Theorem acceptance_self_move_exact : forall slot s, acceptance_step (HandleMove slot slot) s = s.
Proof. intros. simpl. now rewrite Nat.eqb_refl. Qed.
Theorem acceptance_self_copy_exact : forall slot failed s, acceptance_step (HandleCopy slot slot failed) s = s.
Proof. intros. simpl. now rewrite Nat.eqb_refl. Qed.
Theorem acceptance_drop_invalidates : forall slot s, acceptance_step (HandleDrop slot) s slot = None.
Proof. intros. simpl. unfold set_acceptance_handle. now rewrite Nat.eqb_refl. Qed.
Theorem acceptance_trace_no_forgery : forall P ops i Q,
  acceptance_trace ops (singleton_acceptance_handle P) i = Some Q -> Q = P.
Proof.
  intros P ops i Q R.
  assert (V : acceptance_handles_valid (fun Q => Q = P) (singleton_acceptance_handle P)).
  { unfold acceptance_handles_valid, singleton_acceptance_handle, set_acceptance_handle, empty_acceptance_handles.
    intros j Q' E. destruct (Nat.eqb j 0); inversion E; reflexivity. }
  exact (acceptance_trace_preserves_origin _ _ _ V i Q R).
Qed.

End HandleValues.

Local Open Scope string_scope.
Definition acceptance_handle_source : list string := [
  "#pragma once";
  "";
  "#include ""cppl/kernel/context.hpp""";
  "#include ""cppl/kernel/proof.hpp""";
  "#include ""cppl/kernel/proposition.hpp""";
  "";
  "#include <cstdint>";
  "#include <expected>";
  "#include <string>";
  "#include <type_traits>";
  "#include <utility>";
  "";
  "namespace cppl::kernel {";
  "";
  "enum class RejectionKind : std::uint8_t {";
  "    MalformedProposition,   // the goal itself is not a well-formed proposition";
  "    MalformedProofTerm,     // the evidence is structurally invalid";
  "    ProofShapeMismatch,     // the rule applied does not introduce this goal";
  "    NotDefinitionallyEqual, // reflexivity was offered for terms that differ";
  "    CoreFailure,            // typing, depth or budget failure while checking";
  "};";
  "";
  "std::string describe(RejectionKind kind);";
  "";
  "struct Rejection {";
  "    RejectionKind kind = RejectionKind::MalformedProofTerm;";
  "    std::string detail;";
  "};";
  "";
  "class Acceptance;";
  "class Context;";
  "";
  "// The single entry point that can establish a proposition.";
  "[[nodiscard]] std::expected<Acceptance, Rejection> check(const Context& context, const Proposition& proposition,";
  "                                                         const ProofTerm& proof, const CoreLimits& limits);";
  "";
  "// An object whose proof capability was moved away cannot publish a claim.";
  "struct InvalidAcceptanceAccess {};";
  "";
  "// Evidence that the kernel accepted a specific proposition.";
  "//";
  "// Acceptance cannot be constructed anywhere else: check() is its only friend.";
  "// Every layer above the kernel that reports PROVEN must hold one of these and";
  "// must compare the proposition it carries against the obligation it claims to";
  "// have discharged, so an acceptance obtained for one goal cannot be presented";
  "// for another (TRUST.md, AGENTS.md 5).";
  "class Acceptance {";
  "  public:";
  "    Acceptance(const Acceptance&) = default;";
  "";
  "    // Copy into a temporary before modifying a published capability. In-place";
  "    // assignment of recursive variant fields can throw after changing only";
  "    // part of a proposition, which must never create a new accepted claim.";
  "    Acceptance& operator=(const Acceptance& other) {";
  "        if (this != &other) {";
  "            auto replacement = other.proposition_;";
  "            proposition_ = std::move(replacement);";
  "            revision_ = other.revision_;";
  "            valid_ = other.valid_;";
  "        }";
  "        return *this;";
  "    }";
  "";
  "    // Transfer the capability without a second deep copy. A moved-from";
  "    // Acceptance is empty, not evidence for a moved-from proposition.";
  "    Acceptance(Acceptance&& other) noexcept";
  "        : proposition_(std::move(other.proposition_)),";
  "          revision_(std::move(other.revision_)),";
  "          valid_(other.valid_) {";
  "        other.invalidate();";
  "    }";
  "    Acceptance& operator=(Acceptance&& other) noexcept {";
  "        if (this != &other) {";
  "            proposition_ = std::move(other.proposition_);";
  "            revision_ = std::move(other.revision_);";
  "            valid_ = other.valid_;";
  "            other.invalidate();";
  "        }";
  "        return *this;";
  "    }";
  "";
  "    [[nodiscard]] bool has_proposition() const noexcept {";
  "        return valid_;";
  "    }";
  "    // A proposition checked under one definition revision is not evidence";
  "    // under another, even if its syntactic DefIds and goal are identical.";
  "    [[nodiscard]] bool matches_context(const Context& context) const noexcept {";
  "        return valid_ && revision_ == context.revision_;";
  "    }";
  "    [[nodiscard]] const Proposition& proposition() const {";
  "        if (!valid_)";
  "            throw InvalidAcceptanceAccess{};";
  "        return proposition_;";
  "    }";
  "";
  "  private:";
  "    explicit Acceptance(const Context& context, Proposition proposition)";
  "        : proposition_(std::move(proposition)),";
  "          revision_(context.revision_) {}";
  "";
  "    friend std::expected<Acceptance, Rejection> check(const Context&, const Proposition&, const ProofTerm&,";
  "                                                      const CoreLimits&);";
  "";
  "    // The commit and transfer paths must stay nonthrowing on every supported";
  "    // standard library. If a new payload changes that, the build must fail.";
  "    static_assert(std::is_nothrow_move_constructible_v<Proposition>);";
  "    static_assert(std::is_nothrow_move_assignable_v<Proposition>);";
  "    static_assert(std::is_nothrow_destructible_v<Proposition>);";
  "    static_assert(noexcept(Proposition{Falsity{}}));";
  "";
  "    void invalidate() noexcept {";
  "        valid_ = false;";
  "        revision_.reset();";
  "        // Replace the moved-from payload with an inert, well-formed value.";
  "        // Falsity is never exposed by proposition() when the handle is empty.";
  "        proposition_ = Proposition{Falsity{}};";
  "    }";
  "";
  "    Proposition proposition_;";
  "    Context::Revision revision_;";
  "    bool valid_ = true;";
  "};";
  "";
  "using CheckResult = std::expected<Acceptance, Rejection>;";
  "";
  "} // namespace cppl::kernel"
].
Definition compile_acceptance_handles src := lines_eqb src acceptance_handle_source.
Theorem acceptance_handle_source_exact : forall src,
  compile_acceptance_handles src = true -> src = acceptance_handle_source.
Proof. intros. now apply lines_eqb_exact. Qed.
Definition execute_acceptance_trace {A : Type} src ops (initial : @acceptance_handles A) :=
  if compile_acceptance_handles src then Some (acceptance_trace ops initial) else None.
Theorem source_acceptance_trace_no_forgery : forall (A : Type) src ops (P : A) s i Q,
  execute_acceptance_trace src ops (singleton_acceptance_handle P) = Some s ->
  s i = Some Q -> Q = P.
Proof.
  intros A src ops P s i Q E R. unfold execute_acceptance_trace in E.
  destruct (compile_acceptance_handles src); [|discriminate]. inversion E; subst s.
  now apply (acceptance_trace_no_forgery P ops i Q).
Qed.

(* Compose the source-interpreter acceptance theorem with arbitrarily many
   capability operations. The checked proposition is not a caller-supplied
   assumption of truth, and a read after transfer cannot silently expose a
   moved-from variant or a partially assigned proposition. *)
Theorem physical_acceptance_handle_trace_sound : forall ps vs cs hs (C : context) (M : model C)
    L allowed l h place budget heap goal evidence P e after copy retired ops s i Q,
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf heap ->
  execute_physical_source ps vs cs C L allowed l h place budget heap goal evidence P e =
    PhysicalExecuted (Some (Returned after (Some copy)),Some retired) ->
  execute_acceptance_trace hs ops (singleton_acceptance_handle P) = Some s ->
  s i = Some Q -> Q = P /\ holds (m_carrier C M) (m_interp C M) [] Q.
Proof.
  intros ps vs cs hs C M L allowed l h place budget heap goal evidence P e after copy retired ops s i Q B W E T R.
  pose proof (physical_source_acceptance_refinement ps vs cs C M L allowed l h place budget heap goal evidence P e after copy retired B W E) as Sound.
  assert (Identity : Q = P) by (eapply source_acceptance_trace_no_forgery; eauto).
  split; [exact Identity|]. subst Q. tauto.
Qed.

Example acceptance_move_chain : forall (P : prop),
  acceptance_trace [HandleCopy 0 1 false; HandleMove 1 2; HandleCopy 1 3 false;
    HandleCopy 2 0 true; HandleMove 2 2; HandleDrop 0]
    (singleton_acceptance_handle P) 2 = Some P /\
  acceptance_trace [HandleCopy 0 1 false; HandleMove 1 2; HandleCopy 1 3 false;
    HandleCopy 2 0 true; HandleMove 2 2; HandleDrop 0]
    (singleton_acceptance_handle P) 3 = None.
Proof. intros. split; reflexivity. Qed.
