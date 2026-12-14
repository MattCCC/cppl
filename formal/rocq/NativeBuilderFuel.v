(* Active recursive Builder calls share a fixed budget. A rejected entry
   does not decrement. Every completed scope returns exactly its token on
   normal return, refusal or exception; siblings reuse the parent's budget.
   This is the represented call-stack contract, not an OS stack-size claim. *)
From Stdlib Require Import List String Bool Arith Lia.
From CppL Require Import Linear NativeBoxSource NativeRecursiveBuilder.
Import ListNotations.
Local Open Scope nat_scope.

Definition builder_native_fuel : nat := 4096.
Theorem builder_native_fuel_exact : builder_native_fuel = max_linear_depth.
Proof. reflexivity. Qed.
Inductive call_status := CallReturned | CallRefused | CallRaised.
Inductive call_program :=
| CallLeaf (status : call_status)
| CallEnter (body : call_program)
| CallSequence (first second : call_program).
Definition fuel_enter (remaining : nat) : option nat :=
  match remaining with 0 => None | S n => Some n end.
Definition fuel_leave (remaining : nat) (entered : bool) : nat :=
  if entered then S remaining else remaining.
Theorem fuel_entry_exact : forall n m, fuel_enter n = Some m <-> n = S m.
Proof. intros [|n] m; cbn [fuel_enter]; split; intro H; congruence. Qed.
Theorem fuel_entry_refused : forall n, fuel_enter n = None <-> n=0.
Proof. intros [|n]; cbn [fuel_enter]; split; intro H; congruence. Qed.
Theorem fuel_leave_exact : forall n m, fuel_enter n = Some m -> fuel_leave m true = n.
Proof. intros n m E. apply fuel_entry_exact in E. subst n. reflexivity. Qed.
Fixpoint execute_call_program (p : call_program) (remaining : nat) : call_status * nat :=
  match p with
  | CallLeaf result => (result,remaining)
  | CallEnter body => match fuel_enter remaining with
      | None => (CallRefused,remaining)
      | Some next => let '(result,rest) := execute_call_program body next in
          (result,fuel_leave rest true) end
  | CallSequence first second =>
      let '(result,rest) := execute_call_program first remaining in
      match result with CallReturned => execute_call_program second rest
      | _ => (result,rest) end end.
Theorem execute_call_restores : forall p n, snd (execute_call_program p n) = n.
Proof.
  induction p as [result|p IH|p IH q J]; intros n; cbn [execute_call_program].
  - reflexivity.
  - destruct n as [|n]; [reflexivity|]. cbn [fuel_enter].
    pose proof (IH n) as H. destruct (execute_call_program p n) as [r m]. cbn [snd] in H. subst m. reflexivity.
  - pose proof (IH n) as H. destruct (execute_call_program p n) as [r m]. cbn [snd] in H. subst m.
    destruct r; [apply J|reflexivity|reflexivity].
Qed.
Fixpoint call_peak (p : call_program) : nat :=
  match p with CallLeaf _ => 0 | CallEnter body => S (call_peak body)
  | CallSequence a b => Nat.max (call_peak a) (call_peak b) end.
Theorem execute_call_success_bounded : forall p n,
  fst (execute_call_program p n) = CallReturned -> call_peak p <= n.
Proof.
  induction p as [result|p IH|p IH q J]; intros n E; cbn [execute_call_program call_peak] in *.
  - lia.
  - destruct n as [|n]; [discriminate|]. cbn [fuel_enter] in E.
    destruct (execute_call_program p n) as [r m] eqn:R. cbn [fst] in E. subst r.
    assert (B : call_peak p <= n) by (apply IH; rewrite R; reflexivity). lia.
  - pose proof (execute_call_restores p n) as H.
    destruct (execute_call_program p n) as [r m] eqn:R. cbn [snd] in H. subst m.
    destruct r; try discriminate E. apply Nat.max_lub.
    + apply IH. rewrite R. reflexivity.
    + exact (J n E).
Qed.
Theorem execute_siblings_same_budget : forall p q n,
  fst (execute_call_program p n) = CallReturned ->
  execute_call_program (CallSequence p q) n = execute_call_program q n.
Proof.
  intros p q n E. pose proof (execute_call_restores p n) as R.
  cbn [execute_call_program]. destruct (execute_call_program p n) as [r m].
  cbn [fst snd] in *. now subst r m.
Qed.
Theorem execute_refused_stops : forall p q n,
  fst (execute_call_program p n) = CallRefused ->
  execute_call_program (CallSequence p q) n = (CallRefused,n).
Proof.
  intros p q n E. pose proof (execute_call_restores p n) as R.
  cbn [execute_call_program]. destruct (execute_call_program p n) as [r m]. cbn [fst snd] in *. now subst r m.
Qed.
Theorem execute_exception_stops : forall p q n,
  fst (execute_call_program p n) = CallRaised ->
  execute_call_program (CallSequence p q) n = (CallRaised,n).
Proof.
  intros p q n E. pose proof (execute_call_restores p n) as R.
  cbn [execute_call_program]. destruct (execute_call_program p n) as [r m]. cbn [fst snd] in *. now subst r m.
Qed.

(* The four actual recursive operations all consume the same predecessor,
   including cached hits. This is the fuel already used by the configured
   mathematical evaluator, not a second independent counter. *)
Theorem recursive_builder_zero_refused : forall C depth degree limit terms G a t w s fs i u,
  let ops := recursive_operations_with_terms C depth degree limit terms G 0 in
  bo_value ops a t w s = None /\ bo_variable ops a w s fs = None /\
  bo_conversion ops a i w s t = None /\ bo_division ops a w s t u = None.
Proof. intros. repeat split; reflexivity. Qed.
Example fuel_exact_boundary : execute_call_program (CallEnter (CallEnter (CallLeaf CallReturned))) 2 = (CallReturned,2).
Proof. reflexivity. Qed.
Example fuel_zero_at_nested_entry : execute_call_program (CallEnter (CallEnter (CallLeaf CallReturned))) 1 = (CallRefused,1).
Proof. reflexivity. Qed.
Example fuel_exception_restored : execute_call_program (CallEnter (CallEnter (CallLeaf CallRaised))) 2 = (CallRaised,2).
Proof. reflexivity. Qed.

Local Open Scope string_scope.

Definition builder_fuel_header : list string := [
  "#pragma once";
  "";
  "#include <cstdint>";
  "";
  "namespace cppl::kernel::detail {";
  "";
  "// Keep this fixed public-builder budget in sync with Linear.max_linear_depth.";
  "// This bounds active recursive calls, not the total number of sibling calls.";
  "class BuilderFuel {";
  "  public:";
  "    static constexpr std::uint32_t max_depth = 4096;";
  "    explicit BuilderFuel(std::uint32_t limit = max_depth) noexcept : remaining_(limit) {}";
  "    BuilderFuel(const BuilderFuel&) = delete;";
  "    BuilderFuel& operator=(const BuilderFuel&) = delete;";
  "    [[nodiscard]] std::uint32_t remaining() const noexcept {";
  "        return remaining_;";
  "    }";
  "";
  "    class Scope {";
  "      public:";
  "        explicit Scope(BuilderFuel& fuel) noexcept : fuel_(fuel), entered_(fuel.remaining_ != 0) {";
  "            if (entered_)";
  "                --fuel_.remaining_;";
  "        }";
  "        ~Scope() noexcept {";
  "            if (entered_)";
  "                ++fuel_.remaining_;";
  "        }";
  "        Scope(const Scope&) = delete;";
  "        Scope& operator=(const Scope&) = delete;";
  "        [[nodiscard]] explicit operator bool() const noexcept {";
  "            return entered_;";
  "        }";
  "";
  "      private:";
  "        BuilderFuel& fuel_;";
  "        bool entered_;";
  "    };";
  "";
  "  private:";
  "    std::uint32_t remaining_;";
  "};";
  "";
  "} // namespace cppl::kernel::detail"
].

Definition builder_fuel_prologues : list string := [
  "    std::expected<Expression, CoreError> value(const Term& term, const IntType& type) {";
  "        detail::BuilderFuel::Scope frame(fuel_);";
  "        if (!frame)";
  "            return fail(""arithmetic translation recursion limit exceeded"");";
  "    std::expected<std::uint32_t, CoreError> variable(const IntType& type, const std::vector<Term>& factors) {";
  "        detail::BuilderFuel::Scope frame(fuel_);";
  "        if (!frame)";
  "            return fail(""arithmetic translation recursion limit exceeded"");";
  "    std::expected<void, CoreError> define_conversion(std::uint32_t variable, const Prim& primitive) {";
  "        detail::BuilderFuel::Scope frame(fuel_);";
  "        if (!frame)";
  "            return fail(""arithmetic translation recursion limit exceeded"");";
  "    std::expected<void, CoreError> define_division(const Prim& primitive) {";
  "        detail::BuilderFuel::Scope frame(fuel_);";
  "        if (!frame)";
  "            return fail(""arithmetic translation recursion limit exceeded"");"
].

Definition recognize_builder_fuel header prologues :=
  lines_eqb header builder_fuel_header && lines_eqb prologues builder_fuel_prologues.
Theorem builder_fuel_source_exact : forall h p,
  recognize_builder_fuel h p = true -> h=builder_fuel_header /\ p=builder_fuel_prologues.
Proof. intros h p E. unfold recognize_builder_fuel in E. apply andb_true_iff in E as [H P]. split; now apply lines_eqb_exact. Qed.
