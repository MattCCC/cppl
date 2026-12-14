(* Context revision provenance. Revision IDs are abstract lifetime identities,
   not machine addresses. The immutable history represents the token retained
   by any context or published capability. Actual shared_ptr execution and
   allocator correspondence remain separate native refinement obligations. *)
From Stdlib Require Import List Bool Arith Lia String ZArith.
From CppL Require Import Syntax Semantics Linear EvidenceReplay NativeBoundedContext
  NativeContextAdmission NativeExecution NativeAcceptanceHandles NativeBoxSource
  NativeConfiguredCheck NativeBudget NativePhysicalFrames NativeRecursiveLifetime
  NativeRecursiveValue.
Import ListNotations.
Local Open Scope nat_scope.

Definition revision_history := list (list replay_definition).
Definition context_slots := nat -> nat.
Record revision_state := RevisionState {
  revision_rows : revision_history;
  revision_slots : context_slots
}.
Definition empty_revision_state := RevisionState [[]] (fun _ => 0).
Definition set_revision (s : context_slots) i id : context_slots :=
  fun j => if Nat.eqb j i then id else s j.
Definition context_rows (s : revision_state) i := nth_error (revision_rows s) (revision_slots s i).
Definition revision_wf s := nth_error (revision_rows s) 0 = Some [] /\
  forall i, revision_slots s i < List.length (revision_rows s).
Lemma empty_revision_wf : revision_wf empty_revision_state.
Proof. split; [reflexivity|intros; simpl; lia]. Qed.

Definition revision_copy src dst (failed : bool) s :=
  if Nat.eqb src dst || failed then s else
  RevisionState (revision_rows s) (set_revision (revision_slots s) dst (revision_slots s src)).
Definition revision_move src dst s :=
  if Nat.eqb src dst then s else RevisionState (revision_rows s)
    (set_revision (set_revision (revision_slots s) dst (revision_slots s src)) src 0).
Definition revision_reset slot s := RevisionState (revision_rows s) (set_revision (revision_slots s) slot 0).
Definition revision_commit slot rows s := RevisionState (revision_rows s ++ [rows])
  (set_revision (revision_slots s) slot (List.length (revision_rows s))).
(* The new token is allocated before the vector append. Neither failure
   publishes a new revision. The final token assignment is nonthrowing. *)
Definition revision_define slot row token_failed vector_failed (s : revision_state)
    : outcome revision_state bool :=
  match context_rows s slot with
  | None => Undefined
  | Some ds => match bounded_define ds row with
    | None => Returned s false
    | Some rows => if token_failed || vector_failed then Raised s AllocationFailure
      else Returned (revision_commit slot rows s) true end end.

Definition history_extends (before after : revision_history) :=
  forall id ds, nth_error before id = Some ds -> nth_error after id = Some ds.
Lemma history_snoc_extends : forall h rows, history_extends h (h ++ [rows]).
Proof.
  unfold history_extends. intros h rows id ds R.
  rewrite nth_error_app1; [exact R|]. apply nth_error_Some. rewrite R. discriminate.
Qed.
Lemma history_extends_trans : forall a b c, history_extends a b -> history_extends b c -> history_extends a c.
Proof. unfold history_extends; eauto. Qed.
Lemma set_revision_bound : forall slots i r n,
  (forall j, slots j < n) -> r < n -> forall j, set_revision slots i r j < n.
Proof. intros. unfold set_revision. destruct (Nat.eqb j i); auto. Qed.
Lemma revision_copy_wf : forall src dst f s, revision_wf s -> revision_wf (revision_copy src dst f s).
Proof.
  intros src dst f s W. unfold revision_copy. destruct (Nat.eqb src dst || f); [exact W|].
  destruct W as [E B]. split; [exact E|]. simpl. apply set_revision_bound; auto.
Qed.
Lemma revision_move_wf : forall src dst s, revision_wf s -> revision_wf (revision_move src dst s).
Proof.
  intros src dst s W. unfold revision_move. destruct (Nat.eqb src dst); [exact W|].
  destruct W as [E B]. split; [exact E|]. simpl. apply set_revision_bound.
  - apply set_revision_bound; auto.
  - specialize (B src). lia.
Qed.
Lemma revision_reset_wf : forall i s, revision_wf s -> revision_wf (revision_reset i s).
Proof. intros i s [E B]. split; [exact E|]. simpl. apply set_revision_bound; auto. specialize (B i). lia. Qed.
Lemma revision_commit_wf : forall i rows s, revision_wf s -> revision_wf (revision_commit i rows s).
Proof.
  intros i rows s [E B]. split.
  - cbn [revision_commit revision_rows]. eapply history_snoc_extends; exact E.
  - simpl. rewrite length_app. simpl. apply set_revision_bound; [intros j; specialize (B j); lia|lia].
Qed.
Theorem revision_define_success : forall slot row tf vf s t,
  revision_define slot row tf vf s = Returned t true ->
  exists old rows, context_rows s slot = Some old /\ bounded_define old row = Some rows /\
    t = revision_commit slot rows s /\ context_rows t slot = Some rows /\
    revision_slots t slot = List.length (revision_rows s) /\ history_extends (revision_rows s) (revision_rows t).
Proof.
  intros slot row tf vf s t E. unfold revision_define in E.
  destruct (context_rows s slot) as [old|] eqn:O; [|discriminate].
  destruct (bounded_define old row) as [rows|] eqn:R; [|discriminate].
  destruct (tf || vf); [discriminate|]. inversion E; subst t. exists old, rows.
  repeat split; try reflexivity; try assumption.
  - unfold context_rows, revision_commit; simpl. unfold set_revision. rewrite Nat.eqb_refl.
    rewrite nth_error_app2 by lia. replace (List.length (revision_rows s) - List.length (revision_rows s)) with 0 by lia. reflexivity.
  - simpl. unfold set_revision. now rewrite Nat.eqb_refl.
  - apply history_snoc_extends.
Qed.
Theorem revision_define_failure : forall i row tf vf s t e,
  revision_define i row tf vf s = Raised t e -> t = s /\ e = AllocationFailure.
Proof.
  intros i row tf vf s t e E. unfold revision_define in E.
  destruct (context_rows s i); [|discriminate]. destruct (bounded_define l row); [|discriminate].
  destruct (tf || vf); inversion E; auto.
Qed.
Theorem revision_define_refusal : forall i row tf vf s t,
  revision_define i row tf vf s = Returned t false -> t = s.
Proof.
  intros i row tf vf s t E. unfold revision_define in E.
  destruct (context_rows s i); [|discriminate]. destruct (bounded_define l row).
  - destruct (tf || vf); discriminate.
  - now inversion E.
Qed.
Theorem revision_define_never_undefined : forall i row tf vf s,
  revision_wf s -> revision_define i row tf vf s <> Undefined.
Proof.
  intros i row tf vf s [_ W]. unfold revision_define, context_rows.
  pose proof (W i) as B. destruct (nth_error (revision_rows s) (revision_slots s i)) eqn:E.
  - destruct (bounded_define l row); [destruct (tf || vf)|]; discriminate.
  - apply nth_error_None in E. lia.
Qed.
Theorem revision_define_preserves_wf : forall i row tf vf s t b,
  revision_wf s -> revision_define i row tf vf s = Returned t b -> revision_wf t.
Proof.
  intros i row tf vf s t [|] W E.
  - apply revision_define_success in E as [old [rows [_ [_ [-> _]]]]]. now apply revision_commit_wf.
  - apply revision_define_refusal in E. now subst t.
Qed.
Theorem revision_copy_exact : forall src dst s,
  revision_slots (revision_copy src dst false s) dst = revision_slots s src.
Proof.
  intros. unfold revision_copy. rewrite orb_false_r. destruct (Nat.eqb src dst) eqn:E.
  - apply Nat.eqb_eq in E. now subst dst.
  - simpl. unfold set_revision. now rewrite Nat.eqb_refl.
Qed.
Theorem revision_copy_failure_atomic : forall src dst s, revision_copy src dst true s = s.
Proof. intros; unfold revision_copy; now rewrite orb_true_r. Qed.
Theorem revision_move_exact : forall src dst s, src <> dst ->
  revision_slots (revision_move src dst s) src = 0 /\
  revision_slots (revision_move src dst s) dst = revision_slots s src.
Proof.
  intros src dst s D. unfold revision_move. apply Nat.eqb_neq in D. rewrite D. simpl.
  assert (R : (dst =? src) = false) by (rewrite Nat.eqb_sym; exact D).
  unfold set_revision. split; [now rewrite Nat.eqb_refl|now rewrite R, Nat.eqb_refl].
Qed.

Inductive context_operation :=
| ContextCopy (src dst : nat) (failed : bool)
| ContextMove (src dst : nat)
| ContextReset (slot : nat)
| ContextDefine (slot : nat) (row : replay_definition) (token_failed vector_failed : bool).
Definition context_step op s := match op with
  | ContextCopy a b f => revision_copy a b f s
  | ContextMove a b => revision_move a b s
  | ContextReset i => revision_reset i s
  | ContextDefine i r tf vf => match revision_define i r tf vf s with
      | Returned t _ | Raised t _ => t | Undefined | Terminated => s end end.
Fixpoint context_trace ops s := match ops with [] => s | op :: tail => context_trace tail (context_step op s) end.
Theorem context_step_history : forall op s, history_extends (revision_rows s) (revision_rows (context_step op s)).
Proof.
  intros [a b f|a b|i|i row tf vf] s; simpl.
  - unfold revision_copy. destruct (Nat.eqb a b || f); simpl; unfold history_extends; auto.
  - unfold revision_move. destruct (Nat.eqb a b); simpl; unfold history_extends; auto.
  - unfold revision_reset; simpl; unfold history_extends; auto.
  - destruct (revision_define i row tf vf s) as [t [|]|t e| |] eqn:E.
    + apply revision_define_success in E as [old [rows [_ [_ [_ [_ [_ H]]]]]]]. exact H.
    + apply revision_define_refusal in E. subst t. unfold history_extends; auto.
    + apply revision_define_failure in E as [-> _]. unfold history_extends; auto.
    + unfold history_extends; auto.
    + unfold history_extends; auto.
Qed.
Theorem context_trace_history : forall ops s,
  history_extends (revision_rows s) (revision_rows (context_trace ops s)).
Proof.
  induction ops as [|op ops IH]; intros s; simpl.
  - unfold history_extends; auto.
  - eapply history_extends_trans; [apply context_step_history|apply IH].
Qed.
Theorem context_step_wf : forall op s, revision_wf s -> revision_wf (context_step op s).
Proof.
  intros [a b f|a b|i|i row tf vf] s W; simpl.
  - now apply revision_copy_wf.
  - now apply revision_move_wf.
  - now apply revision_reset_wf.
  - destruct (revision_define i row tf vf s) as [t b|t e| |] eqn:E; try exact W.
    + eapply revision_define_preserves_wf; eauto.
    + apply revision_define_failure in E as [-> _]. exact W.
Qed.
Theorem context_trace_wf : forall ops s, revision_wf s -> revision_wf (context_trace ops s).
Proof. induction ops; intros; simpl; auto. apply IHops. now apply context_step_wf. Qed.

(* Reuse the polymorphic post-publication calculus for a whole (revision,goal)
   capability. The context check runs before structural proposition equality. *)
Definition contextual_handles := @acceptance_handles (nat * prop).
Definition contextual_read (s : revision_state) context_slot (h : contextual_handles) handle_slot : option prop :=
  match h handle_slot with
  | Some (r,P) => if Nat.eqb r (revision_slots s context_slot) then Some P else None
  | None => None end.
Theorem contextual_read_origin : forall r P hops s i j Q,
  contextual_read s i (acceptance_trace hops (singleton_acceptance_handle (r,P))) j = Some Q ->
  r = revision_slots s i /\ Q = P.
Proof.
  intros r P hops s i j Q E. unfold contextual_read in E.
  destruct (acceptance_trace hops (singleton_acceptance_handle (r,P)) j) as [[id G]|] eqn:H; [|discriminate].
  apply acceptance_trace_no_forgery in H. inversion H; subst id G.
  destruct (Nat.eqb r (revision_slots s i)) eqn:B; [|discriminate].
  apply Nat.eqb_eq in B. inversion E; auto.
Qed.
Theorem contextual_read_same_rows : forall r P hops cops s i j Q rows,
  nth_error (revision_rows s) r = Some rows ->
  contextual_read (context_trace cops s) i (acceptance_trace hops (singleton_acceptance_handle (r,P))) j = Some Q ->
  context_rows (context_trace cops s) i = Some rows /\ Q = P.
Proof.
  intros r P hops cops s i j Q rows R E. apply contextual_read_origin in E as [Id ->].
  split; [|reflexivity]. unfold context_rows. rewrite <- Id.
  eapply context_trace_history; eauto.
Qed.
Theorem contextual_read_other_revision_refused : forall r P hops s i j,
  revision_slots s i <> r ->
  contextual_read s i (acceptance_trace hops (singleton_acceptance_handle (r,P))) j = None.
Proof.
  intros. destruct (contextual_read s i (acceptance_trace hops (singleton_acceptance_handle (r,P))) j) eqn:E; [|reflexivity].
  apply contextual_read_origin in E as [Id _]. congruence.
Qed.

(* Derive the admitted semantic context from the immutable revision, rather
   than accepting an unrelated context witness at the reporting boundary. *)
Theorem contextual_physical_acceptance_sound : forall ps vs cs (C C' : context) (M : model C')
    L allowed l h place budget heap goal evidence P e after copy retired s r rows cops hops i j Q rows',
  (0 <= configured_steps L <= uint64_max)%Z -> recursive_heap_wf heap ->
  nth_error (revision_rows s) r = Some rows -> bounded_context rows = Some C ->
  execute_physical_source ps vs cs C L allowed l h place budget heap goal evidence P e =
    PhysicalExecuted (Some (Returned after (Some copy)),Some retired) ->
  contextual_read (context_trace cops s) i (acceptance_trace hops (singleton_acceptance_handle (r,P))) j = Some Q ->
  context_rows (context_trace cops s) i = Some rows' -> bounded_context rows' = Some C' ->
  Q = P /\ holds (m_carrier C' M) (m_interp C' M) [] Q.
Proof.
  intros ps vs cs C C' M L allowed l h place budget heap goal evidence P e after copy retired s r rows cops hops i j Q rows' B W R C0 E A R' C1.
  pose proof (contextual_read_same_rows r P hops cops s i j Q rows R A) as [Same ->].
  assert (rows' = rows) by congruence. subst rows'. assert (C = C') by congruence. subst C.
  pose proof (physical_source_acceptance_refinement ps vs cs C' M L allowed l h place budget heap goal evidence P e after copy retired B W E) as Sound.
  tauto.
Qed.

Local Open Scope string_scope.
Definition revision_context_source : list string := [
  "#pragma once";
  "";
  "#include ""cppl/kernel/term.hpp""";
  "#include ""cppl/kernel/types.hpp""";
  "";
  "#include <cstddef>";
  "#include <cstdint>";
  "#include <expected>";
  "#include <memory>";
  "#include <span>";
  "#include <string>";
  "#include <type_traits>";
  "#include <utility>";
  "#include <vector>";
  "";
  "namespace cppl::kernel {";
  "";
  "enum class CoreErrorKind : std::uint8_t {";
  "    DuplicateDefinition,";
  "    UnknownDefinition,";
  "    ArityMismatch,";
  "    TypeMismatch,";
  "    VariableOutOfScope,";
  "    MalformedLiteral,";
  "    MalformedPrimitive,";
  "    MalformedType,";
  "    DepthLimitExceeded,";
  "    NormalizationBudgetExhausted,";
  "};";
  "";
  "std::string describe(CoreErrorKind kind);";
  "";
  "struct CoreError {";
  "    CoreErrorKind kind = CoreErrorKind::MalformedType;";
  "    std::string detail;";
  "};";
  "";
  "// A definition names a total first-order function over machine integers.";
  "//";
  "// `name` is diagnostic text only. Semantic identity is `id`.";
  "//";
  "// Inside `body`, the parameters are the enclosing binders: parameter 0 is the";
  "// outermost one, so it carries the largest de Bruijn index";
  "// (see parameter_reference()).";
  "struct Definition {";
  "    DefId id;";
  "    std::string name;";
  "    std::vector<Type> parameters;";
  "    Type result;";
  "    Term body;";
  "};";
  "";
  "// The set of definitions a proposition may mention.";
  "//";
  "// A definition may only call definitions already present, so the call graph is";
  "// acyclic by construction. That is what makes normalization terminate: this";
  "// core admits no recursion, and divergence therefore cannot manufacture";
  "// evidence (SPEC.md 22, AGENTS.md 9).";
  "class Acceptance;";
  "";
  "class Context {";
  "  public:";
  "    Context() = default;";
  "    Context(const Context&) = default;";
  "    Context& operator=(const Context& other) {";
  "        if (this != &other) {";
  "            Context replacement(other);";
  "            *this = std::move(replacement);";
  "        }";
  "        return *this;";
  "    }";
  "    Context(Context&& other) noexcept";
  "        : definitions_(std::move(other.definitions_)),";
  "          revision_(std::move(other.revision_)) {";
  "        other.definitions_.clear();";
  "    }";
  "    Context& operator=(Context&& other) noexcept {";
  "        if (this != &other) {";
  "            definitions_ = std::move(other.definitions_);";
  "            revision_ = std::move(other.revision_);";
  "            other.definitions_.clear();";
  "        }";
  "        return *this;";
  "    }";
  "";
  "    // Admits a definition after checking it is well formed and well typed.";
  "    // A malformed definition is rejected; nothing is added.";
  "    [[nodiscard]] std::expected<void, CoreError> define(Definition definition);";
  "";
  "    [[nodiscard]] const Definition* lookup(DefId id) const noexcept;";
  "";
  "    [[nodiscard]] std::size_t definition_count() const noexcept {";
  "        return definitions_.size();";
  "    }";
  "";
  "    [[nodiscard]] const std::vector<Definition>& definitions() const noexcept {";
  "        return definitions_;";
  "    }";
  "";
  "  private:";
  "    // One opaque lifetime identity per committed nonempty revision. The empty";
  "    // context has no definitions and uses the null identity. A capability keeps";
  "    // the token alive even after its originating Context is destroyed.";
  "    // Tokens are never serialized and never depend on a Context object's address.";
  "    struct RevisionTag {};";
  "    using Revision = std::shared_ptr<const RevisionTag>;";
  "    friend class Acceptance;";
  "";
  "    void append_definition(Definition&& definition) {";
  "        // Allocate first; a failed token allocation or vector growth must";
  "        // preserve both the old definitions and the old revision.";
  "        auto next = std::make_shared<const RevisionTag>();";
  "        definitions_.push_back(std::move(definition));";
  "        revision_ = std::move(next);";
  "    }";
  "    static_assert(std::is_nothrow_move_constructible_v<Definition>);";
  "    static_assert(std::is_nothrow_destructible_v<Definition>);";
  "    static_assert(std::is_nothrow_move_assignable_v<std::vector<Definition>>);";
  "    std::vector<Definition> definitions_;";
  "    Revision revision_;";
  "};";
  "";
  "// Structural limits applied to untrusted formal input.";
  "struct CoreLimits {";
  "    std::uint64_t max_normalization_steps = 1u << 20;";
  "    std::uint32_t max_term_depth = 512;";
  "    // Monomials in one polynomial, and factors in one monomial. A rendered";
  "    // polynomial nests about as deep as the two together, so they stay well";
  "    // inside max_term_depth.";
  "    std::uint32_t max_polynomial_terms = 256;";
  "    std::uint32_t max_monomial_degree = 64;";
  "    // Facts one arithmetic step may use, and nodes in its certificate.";
  "    std::uint32_t max_arithmetic_facts = 256;";
  "    std::uint32_t max_certificate_nodes = 1u << 14;";
  "};";
  "";
  "// The type of `term` under `locals`, which lists enclosing binders";
  "// outermost-first: Var{0} refers to locals.back().";
  "[[nodiscard]] std::expected<Type, CoreError> type_of(const Context& context, std::span<const Type> locals,";
  "                                                     const Term& term, const CoreLimits& limits = {});";
  "";
  "// Reduction to normal form: definitions are unfolded and primitive operations";
  "// on literals are folded. Free variables are opaque. Deterministic.";
  "[[nodiscard]] std::expected<Term, CoreError> normalize(const Context& context, const Term& term,";
  "                                                       const CoreLimits& limits = {});";
  "";
  "std::string describe(const Context& context, const Term& term);";
  "";
  "} // namespace cppl::kernel"
].
Definition recognize_revision_context src := lines_eqb src revision_context_source.
Theorem revision_context_source_exact : forall src, recognize_revision_context src = true -> src = revision_context_source.
Proof. intros. now apply lines_eqb_exact. Qed.
