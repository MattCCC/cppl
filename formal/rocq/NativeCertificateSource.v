(* Closed source grammar for the certificate-checking class in certificate.cpp.
   The grammar consumes the entire class, with productions for individual
   control-flow regions, plus the public entry and its support declarations.
   Each production has the operational meaning implemented in
   NativeCertificateLoops and NativeCertificateRunner. This is a restricted
   source semantics for defined executions of represented objects; it is not
   a C++ frontend, a standard-library verification, or a compiler theorem. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeBuilderGrammar NativeCertificateLoops
  NativeCertificateRunner NativeCertificateExecution Certificate NativeSystemTransport.
Import ListNotations.
Local Open Scope string_scope.

Inductive certificate_piece :=
| ConstructChecker | EnterNode | DispatchSum | ReadSplitRows | ConstructOpposite
| CheckSplitChildren | CheckDisjunctionChildren | DescendStack | InitializeSum
| ReadMultiplier | AccumulateMultiplier | CheckContradiction | CheckerFields.

Definition syntax_construct_checker : list string := [
  "class Checker {";
  "  public:";
  "    Checker(const ArithmeticSystem& system, const CoreLimits& limits)";
  "        : system_(system),";
  "          limits_(limits),";
  "          active_(system.constraints) {}";
  ""
].

Definition syntax_enter_node : list string := [
  "    std::expected<void, std::string> check(const ArithmeticCertificate& certificate, std::uint32_t depth) {";
  "        if (nodes_ >= limits_.max_certificate_nodes) {";
  "            return std::unexpected(""the certificate has more than "" + std::to_string(limits_.max_certificate_nodes) +";
  "                                   "" nodes"");";
  "        }";
  "        ++nodes_;";
  "        if (depth > limits_.max_term_depth) {";
  "            return std::unexpected(""the certificate nests deeper than the core allows"");";
  "        }";
  ""
].

Definition syntax_dispatch_sum : list string := [
  "        if (const auto* sum = std::get_if<FarkasSum>(&certificate.node)) {";
  "            return contradiction(*sum);";
  "        }";
  ""
].

Definition syntax_read_split_rows : list string := [
  "        if (const auto* split = std::get_if<IntegerSplit>(&certificate.node)) {";
  "            LinearConstraint form;";
  "            form.constant = split->constant;";
  "            for (std::size_t index = 0; index < split->terms.size(); ++index) {";
  "                const auto& [variable, coefficient] = split->terms[index];";
  "                if (variable >= system_.variables.size() || coefficient == 0 ||";
  "                    (index > 0 && variable <= split->terms[index - 1].first)) {";
  "                    return std::unexpected(""a split names its variables in increasing order, each once, each """;
  "                                           ""with a nonzero coefficient"");";
  "                }";
  "                form.terms.emplace_back(variable, Wide{coefficient});";
  "            }";
  "            // form <= 0, or form >= 1, which is -form + 1 <= 0."
].

Definition syntax_construct_opposite : list string := [
  "            LinearConstraint opposite;";
  "            for (const auto& [variable, coefficient] : form.terms) {";
  "                opposite.terms.emplace_back(variable, -coefficient);";
  "            }";
  "            opposite.constant = -form.constant;";
  "            if (!add(opposite.constant, 1)) {";
  "                return std::unexpected(""a split constant overflows the core's integers"");";
  "            }"
].

Definition syntax_check_split_children : list string := [
  "            if (auto below = descend(std::move(form), *split->at_most_zero, depth); !below) {";
  "                return below;";
  "            }";
  "            return descend(std::move(opposite), *split->at_least_one, depth);";
  "        }";
  ""
].

Definition syntax_check_disjunction_children : list string := [
  "        const auto& cases = std::get<DisjunctionCases>(certificate.node);";
  "        if (cases.disjunction >= system_.disjunctions.size()) {";
  "            return std::unexpected(""the certificate names a disjunction the system does not have"");";
  "        }";
  "        const auto& members = system_.disjunctions[cases.disjunction];";
  "        if (auto first = descend(members[0], *cases.first, depth); !first) {";
  "            return first;";
  "        }";
  "        return descend(members[1], *cases.second, depth);";
  "    }";
  ""
].

Definition syntax_descend_stack : list string := [
  "  private:";
  "    std::expected<void, std::string> descend(LinearConstraint added, const ArithmeticCertificate& certificate,";
  "                                             std::uint32_t depth) {";
  "        if (depth == std::numeric_limits<std::uint32_t>::max()) {";
  "            return std::unexpected(""the certificate depth cannot be incremented"");";
  "        }";
  "        active_.push_back(std::move(added));";
  "        auto result = check(certificate, depth + 1);";
  "        active_.pop_back();";
  "        return result;";
  "    }"
].

Definition syntax_initialize_sum : list string := [
  "";
  "    // The multiples are summed here, and the sum must leave no variable and a";
  "    // positive constant: then the constraints cannot all hold.";
  "    std::expected<void, std::string> contradiction(const FarkasSum& sum) {";
  "        if (sum.multipliers.empty()) {";
  "            return std::unexpected(""a contradiction must combine at least one constraint"");";
  "        }";
  "        detail::OrderedTable<std::uint32_t, Wide> coefficients;";
  "        Wide constant = 0;"
].

Definition syntax_read_multiplier : list string := [
  "        for (std::size_t index = 0; index < sum.multipliers.size(); ++index) {";
  "            const auto& [position, multiplier] = sum.multipliers[index];";
  "            if (position >= active_.size() || multiplier <= 0 ||";
  "                (index > 0 && position <= sum.multipliers[index - 1].first)) {";
  "                return std::unexpected(""a contradiction names standing constraints in increasing order, each once, """;
  "                                       ""each with a positive multiplier"");";
  "            }";
  "            const LinearConstraint& constraint = active_[position];"
].

Definition syntax_accumulate_multiplier : list string := [
  "            for (const auto& [variable, coefficient] : constraint.terms) {";
  "                Wide scaled = 0;";
  "                if (!multiply(coefficient, multiplier, scaled)) {";
  "                    return std::unexpected(""the combination overflows the core's integers"");";
  "                }";
  "                Wide& value = coefficients[variable];";
  "                if (!add(value, scaled)) {";
  "                    return std::unexpected(""the combination overflows the core's integers"");";
  "                }";
  "            }";
  "            Wide scaled = 0;";
  "            if (!multiply(constraint.constant, multiplier, scaled) || !add(constant, scaled)) {";
  "                return std::unexpected(""the combination overflows the core's integers"");";
  "            }";
  "        }"
].

Definition syntax_check_contradiction : list string := [
  "        for (const auto& [variable, coefficient] : coefficients) {";
  "            if (coefficient != 0) {";
  "                return std::unexpected(""the combination leaves variable "" + std::to_string(variable) + "" standing"");";
  "            }";
  "        }";
  "        if (constant <= 0) {";
  "            return std::unexpected(""the combination sums to a constant that is not positive, which is no """;
  "                                   ""contradiction"");";
  "        }";
  "        return {};";
  "    }"
].

Definition syntax_checker_fields : list string := [
  "";
  "    const ArithmeticSystem& system_;";
  "    const CoreLimits& limits_;";
  "    std::vector<LinearConstraint> active_;";
  "    std::size_t nodes_ = 0;";
  "};"
].

Definition syntax_refutes_entry : list string := [
  "std::expected<void, std::string> refutes(const ArithmeticSystem& system, const ArithmeticCertificate& certificate,";
  "                                         const CoreLimits& limits) try {";
  "    Checker checker(system, limits);";
  "    return checker.check(certificate, 0);";
  "} catch (const InvalidBoxAccess&) {";
  "    return std::unexpected(""empty recursive certificate value"");";
  "}"
].

Definition syntax_checked_integer_helpers : list string := [
  "[[nodiscard]] bool add(Wide& into, Wide value) {";
  "    return !__builtin_add_overflow(into, value, &into);";
  "}";
  "";
  "[[nodiscard]] bool multiply(Wide lhs, Wide rhs, Wide& out) {";
  "    return !__builtin_mul_overflow(lhs, rhs, &out);";
  "}"
].

Definition syntax_wide_alias : list string := [
  "__extension__ using Wide = __int128;";
  "__extension__ using WideUnsigned = unsigned __int128;"
].

Definition syntax_certificate_layout : list string := [
  "struct FarkasSum {";
  "    std::vector<std::pair<std::uint32_t, Wide>> multipliers;";
  "";
  "    friend bool operator==(const FarkasSum&, const FarkasSum&) = default;";
  "};";
  "";
  "// Every integer assignment makes an integer linear form at most zero or at";
  "// least one, so both are examined and nothing is assumed.";
  "struct IntegerSplit {";
  "    std::vector<std::pair<std::uint32_t, std::int64_t>> terms;";
  "    std::int64_t constant = 0;";
  "    Box<ArithmeticCertificate> at_most_zero;";
  "    Box<ArithmeticCertificate> at_least_one;";
  "";
  "    friend bool operator==(const IntegerSplit&, const IntegerSplit&) = default;";
  "};";
  "";
  "// One of the two members of a disjunction of the system holds; both cases are";
  "// examined.";
  "struct DisjunctionCases {";
  "    std::uint32_t disjunction = 0;";
  "    Box<ArithmeticCertificate> first;";
  "    Box<ArithmeticCertificate> second;";
  "";
  "    friend bool operator==(const DisjunctionCases&, const DisjunctionCases&) = default;";
  "};";
  "";
  "struct ArithmeticCertificate {";
  "    std::variant<FarkasSum, IntegerSplit, DisjunctionCases> node;";
  "";
  "    friend bool operator==(const ArithmeticCertificate&, const ArithmeticCertificate&) = default;";
  "};"
].

Definition syntax_limits_layout : list string := [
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
  "};"
].

Definition syntax_system_layout : list string := [
  "struct LinearConstraint {";
  "    std::vector<std::pair<std::uint32_t, Wide>> terms;";
  "    Wide constant = 0;";
  "";
  "    friend bool operator==(const LinearConstraint&, const LinearConstraint&) = default;";
  "};";
  "";
  "enum class VariableRole : std::uint8_t {";
  "    // The machine value of `term`: an integer within the bounds of its type.";
  "    Value,";
  "    // How many multiples of 2^width separate `term`'s polynomial, read over";
  "    // the integers, from the machine value it denotes.";
  "    Wrap,";
  "};";
  "";
  "struct ArithmeticVariable {";
  "    VariableRole role = VariableRole::Value;";
  "    IntType type;";
  "    Term term;";
  "    // For a Wrap variable, the least and greatest multiple the bounds of the";
  "    // factors allow. It is a hint to producers; the kernel checks nothing";
  "    // against it.";
  "    Wide lowest = 0;";
  "    Wide highest = 0;";
  "};";
  "";
  "// The facts of an arithmetic step, and the negation of its goal, stated as";
  "// integer linear constraints. The goal holds exactly when no integer";
  "// assignment satisfies every constraint and one member of every disjunction.";
  "struct ArithmeticSystem {";
  "    std::vector<ArithmeticVariable> variables;";
  "    std::vector<LinearConstraint> constraints;";
  "    std::vector<std::array<LinearConstraint, 2>> disjunctions;";
  "};"
].

Definition piece_source (p : certificate_piece) : list string :=
  match p with
  | ConstructChecker => syntax_construct_checker
  | EnterNode => syntax_enter_node
  | DispatchSum => syntax_dispatch_sum
  | ReadSplitRows => syntax_read_split_rows
  | ConstructOpposite => syntax_construct_opposite
  | CheckSplitChildren => syntax_check_split_children
  | CheckDisjunctionChildren => syntax_check_disjunction_children
  | DescendStack => syntax_descend_stack
  | InitializeSum => syntax_initialize_sum
  | ReadMultiplier => syntax_read_multiplier
  | AccumulateMultiplier => syntax_accumulate_multiplier
  | CheckContradiction => syntax_check_contradiction
  | CheckerFields => syntax_checker_fields
  end.
Definition checker_program : list certificate_piece :=
  [ConstructChecker; EnterNode; DispatchSum; ReadSplitRows; ConstructOpposite;
   CheckSplitChildren; CheckDisjunctionChildren; DescendStack; InitializeSum;
   ReadMultiplier; AccumulateMultiplier; CheckContradiction; CheckerFields].
Definition certificate_productions := map (fun p => (piece_source p,p)) checker_program.

(* This compiler is deliberately closed to the reviewed syntax. It consumes
   all lines, not merely a hash of the file. The fuel bounds the number of
   productions consumed; it is independent of the runtime proof budget. *)
Fixpoint parse_certificate_pieces (fuel : nat) (src : list string)
    : option (list certificate_piece) :=
  match src with
  | [] => Some []
  | _::_ => match fuel with
      | O => None
      | S remaining =>
          match read_production certificate_productions src with
          | Some (piece,rest) =>
              match parse_certificate_pieces remaining rest with
              | Some pieces => Some (piece::pieces)
              | None => None end
          | None => None end
      end
  end.
Lemma production_is_piece_source : forall prefix piece,
  In (prefix,piece) certificate_productions -> prefix = piece_source piece.
Proof.
  intros prefix piece H. unfold certificate_productions in H.
  apply in_map_iff in H as [p [E _]]. inversion E. reflexivity.
Qed.
Theorem parsed_certificate_pieces_exact : forall fuel src pieces,
  parse_certificate_pieces fuel src = Some pieces -> src = List.concat (map piece_source pieces).
Proof.
  induction fuel as [|fuel IH]; intros src pieces E; destruct src as [|head tail];
    cbn [parse_certificate_pieces] in E.
  - inversion E. reflexivity.
  - discriminate E.
  - inversion E. reflexivity.
  - destruct (read_production certificate_productions (head::tail)) as [[piece rest]|] eqn:R;
      [|discriminate E].
    destruct (parse_certificate_pieces fuel rest) as [ps|] eqn:P; [|discriminate E].
    inversion E; subst pieces.
    destruct (read_production_exact _ _ _ _ _ R) as [prefix [I A]].
    apply production_is_piece_source in I. rewrite A,I,(IH _ _ P). reflexivity.
Qed.
Definition certificate_piece_eqb (a b : certificate_piece) : bool :=
  match a, b with
  | ConstructChecker, ConstructChecker | EnterNode, EnterNode | DispatchSum, DispatchSum
  | ReadSplitRows, ReadSplitRows | ConstructOpposite, ConstructOpposite
  | CheckSplitChildren, CheckSplitChildren | CheckDisjunctionChildren, CheckDisjunctionChildren
  | DescendStack, DescendStack | InitializeSum, InitializeSum | ReadMultiplier, ReadMultiplier
  | AccumulateMultiplier, AccumulateMultiplier | CheckContradiction, CheckContradiction
  | CheckerFields, CheckerFields => true | _, _ => false end.
Lemma certificate_piece_eqb_eq : forall a b, certificate_piece_eqb a b = true -> a = b.
Proof. destruct a,b; simpl; congruence. Qed.
Fixpoint certificate_code_eqb (xs ys : list certificate_piece) : bool :=
  match xs,ys with
  | [],[] => true
  | a::xs,b::ys => certificate_piece_eqb a b && certificate_code_eqb xs ys
  | _,_ => false end.
Lemma certificate_code_eqb_eq : forall xs ys, certificate_code_eqb xs ys = true -> xs = ys.
Proof.
  induction xs as [|x xs IH]; intros [|y ys] E; cbn [certificate_code_eqb] in E; try discriminate; auto.
  apply andb_true_iff in E as [H T]. apply certificate_piece_eqb_eq in H. subst y. f_equal. now apply IH.
Qed.
Definition closed_checker_program pieces := certificate_code_eqb pieces checker_program.
Lemma closed_checker_program_exact : forall pieces,
  closed_checker_program pieces = true -> pieces = checker_program.
Proof. intros. now apply certificate_code_eqb_eq. Qed.

Definition certificate_support : list string :=
  List.concat [syntax_checked_integer_helpers; syntax_wide_alias;
    syntax_certificate_layout; syntax_limits_layout; syntax_system_layout].
Record certificate_source := CertificateSource {
  cpp_checker_class : list string;
  cpp_refutes_entry : list string;
  cpp_certificate_support : list string
}.
Definition compile_certificate_source (src : certificate_source) : option (list certificate_piece) :=
  match consume_lines syntax_refutes_entry (cpp_refutes_entry src),
        consume_lines certificate_support (cpp_certificate_support src) with
  | Some [], Some [] =>
      match parse_certificate_pieces (List.length (cpp_checker_class src)) (cpp_checker_class src) with
      | Some code => if closed_checker_program code then Some code else None
      | None => None
      end
  | _, _ => None
  end.

(* Link only the well-formed control-flow program. The interpreter of the
   recognized entry, loops and stack operations is run_refutes. *)
Definition execute_certificate_program code sys limits fuel cert : option certificate_state :=
  if closed_checker_program code then run_refutes sys limits fuel cert else None.
Definition execute_certificate_source src sys limits fuel cert : option certificate_state :=
  match compile_certificate_source src with
  | Some code => execute_certificate_program code sys limits fuel cert
  | None => None
  end.
Theorem execute_certificate_source_exact : forall src sys limits fuel cert t,
  execute_certificate_source src sys limits fuel cert = Some t -> check_certificate sys cert = true.
Proof.
  intros src sys limits fuel cert t E. unfold execute_certificate_source in E.
  destruct (compile_certificate_source src) as [code|]; [|discriminate E].
  unfold execute_certificate_program in E.
  destruct (closed_checker_program code); [|discriminate E].
  eapply run_refutes_exact; exact E.
Qed.
Theorem execute_certificate_source_count : forall src sys limits fuel cert t,
  execute_certificate_source src sys limits fuel cert = Some t ->
  certificate_nodes t = certificate_node_count cert /\
  (certificate_nodes t <= certificate_max_nodes limits)%nat /\
  (certificate_nodes t <= certificate_size_max limits)%nat.
Proof.
  intros src sys limits fuel cert t E. unfold execute_certificate_source in E.
  destruct (compile_certificate_source src) as [code|]; [|discriminate E].
  unfold execute_certificate_program in E. destruct (closed_checker_program code); [|discriminate E].
  unfold run_refutes in E. pose proof (run_certificate_count _ _ _ _ _ _ _ E) as H.
  exact H.
Qed.
Theorem execute_certificate_source_transport : forall src sys target limits fuel cert t,
  system_equiv sys target -> execute_certificate_source src sys limits fuel cert = Some t ->
  check_certificate target cert = true.
Proof.
  intros src sys target limits fuel cert t R E.
  eapply certificate_transport; [exact R|eapply execute_certificate_source_exact; exact E].
Qed.

(* Integrate the parsed certificate execution at the existing control model's
   arithmetic leaf. This uses the already defined builder correspondence;
   it does not assert that production Builder establishes that premise. *)
From CppL Require Import Syntax Linear Checker Normalize KernelFuel NativeControlExecution.
Definition source_arithmetic_accept (src : certificate_source) (limits : certificate_limits)
    (fuel : nat) (build : builder_procedure) G Fs P k : bool :=
  match build G Fs P with
  | Some sys => match execute_certificate_source src sys limits fuel k with
                | Some _ => true | None => false end
  | None => false end.
Theorem source_arithmetic_refines : forall src C l limits fuel build G Fs P k,
  builder_correspondence C l build ->
  source_arithmetic_accept src limits fuel build G Fs P k = true ->
  lin_ok_at l check_certificate (c_sig C) (c_body C) G Fs P k = true.
Proof.
  intros src C l limits fuel build G Fs P k R E.
  unfold source_arithmetic_accept in E.
  destruct (build G Fs P) as [sys|] eqn:B; [|discriminate E].
  destruct (execute_certificate_source src sys limits fuel k) as [t|] eqn:Ck;
    [|discriminate E].
  destruct (R _ _ _ _ B) as [target [T Q]]. unfold lin_ok_at, arithmetic_system. rewrite T.
  eapply execute_certificate_source_transport; [exact Q|exact Ck].
Qed.
Theorem source_control_refines_with_builder : forall src C n l m facts control_fuel
    limits certificate_fuel build P e,
  builder_correspondence C l build ->
  execute_public (c_sig C) (fun t => Some (norm (c_sig C) (c_body C) n t))
    (source_arithmetic_accept src limits certificate_fuel build) m facts control_fuel P e = true ->
  kernel_check_at C n l check_certificate P e = true.
Proof.
  intros src C n l m facts control_fuel limits certificate_fuel build P e R E.
  unfold kernel_check_at. eapply execute_public_refines_with_normal; [| |exact E]. { intros t r H. now inversion H. }
  intros G Fs Q k A. eapply source_arithmetic_refines; [exact R|exact A].
Qed.
