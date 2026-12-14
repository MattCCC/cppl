(* Operational counterpart of compare_lists and the variant dispatch in
   kernel/src/arithmetic.cpp. Both input arrays are represented as lists,
   with the native index and the exact loop bound. No unchecked subscript is
   modeled as a successful read. Recursive calls use the existing tcmp
   relation; NativeTermOrder establishes its global ordering laws. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import Syntax Normalize NativeTermOrder NativeFactorMap NativePolynomialSource.
Import ListNotations.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Fixpoint compare_prefix (a b : list term) : comparison :=
  match a,b with
  | x::xs,y::ys => lex (tcmp x y) (compare_prefix xs ys)
  | _,_ => Eq
  end.
Fixpoint compare_index_loop (remaining index : nat) (a b : list term) : option comparison :=
  match remaining with
  | 0 => Some Eq
  | S n => match nth_error a index, nth_error b index with
      | Some x,Some y => match tcmp x y with
          | Eq => compare_index_loop n (S index) a b
          | c => Some c end
      | _,_ => None end
  end.
Lemma compare_skipn_read : forall A (xs : list A) i x rest,
  skipn i xs = x::rest -> nth_error xs i = Some x /\ skipn (S i) xs = rest.
Proof.
  intros A xs i. revert xs. induction i as [|i IH]; intros [|y ys] x rest E;
    cbn [skipn nth_error] in *; try discriminate.
  - inversion E; subst. split; reflexivity.
  - apply IH. exact E.
Qed.
Lemma compare_prefix_index_exact : forall a b lhs rhs i,
  skipn i lhs = a -> skipn i rhs = b ->
  compare_index_loop (Nat.min (List.length a) (List.length b)) i lhs rhs = Some (compare_prefix a b).
Proof.
  induction a as [|x xs IH]; intros [|y ys] lhs rhs i L R;
    cbn [List.length Nat.min compare_index_loop compare_prefix]; try reflexivity.
  apply compare_skipn_read in L as [LX LT]. apply compare_skipn_read in R as [RY RT].
  rewrite LX,RY. destruct (tcmp x y); cbn [lex]; [eapply IH; eauto|reflexivity|reflexivity].
Qed.
Lemma compare_prefix_length_exact : forall a b,
  lex (compare_prefix a b) (Nat.compare (List.length a) (List.length b)) = lcmp a b.
Proof.
  induction a as [|x xs IH]; intros [|y ys]; cbn [compare_prefix List.length Nat.compare lcmp]; try reflexivity.
  rewrite order_lex_assoc. destruct (tcmp x y); cbn [lex]; [apply IH|reflexivity|reflexivity].
Qed.
Definition execute_compare_lists a b : option comparison :=
  option_map (fun prefix => lex prefix (Nat.compare (List.length a) (List.length b)))
    (compare_index_loop (Nat.min (List.length a) (List.length b)) 0 a b).
Theorem execute_compare_lists_exact : forall a b,
  execute_compare_lists a b = Some (lcmp a b).
Proof.
  intros. unfold execute_compare_lists. rewrite (compare_prefix_index_exact a b a b 0) by reflexivity.
  cbn [option_map]. now rewrite compare_prefix_length_exact.
Qed.
Theorem compare_index_no_bad_subscript : forall a b i n,
  i+n <= List.length a -> i+n <= List.length b ->
  exists c, compare_index_loop n i a b = Some c.
Proof.
  intros a b i n. revert i. induction n as [|n IH]; intros i A B; [exists Eq; reflexivity|].
  cbn [compare_index_loop].
  destruct (nth_error a i) as [x|] eqn:X.
  2: { apply nth_error_None in X. lia. }
  destruct (nth_error b i) as [y|] eqn:Y.
  2: { apply nth_error_None in Y. lia. }
  destruct (tcmp x y); [apply IH; lia|eexists; reflexivity|eexists; reflexivity].
Qed.

(* The continuation is a thunk, so comparison of a later field occurs only
   after equality of the earlier fields. This is the native short circuit. *)
Definition compare_next (c : comparison) (later : unit -> option comparison) : option comparison :=
  match c with Eq => later tt | _ => Some c end.
Lemma compare_next_exact : forall c next expected,
  next tt = Some expected -> compare_next c next = Some (lex c expected).
Proof. destruct c; intros; cbn [compare_next lex]; auto. Qed.
Lemma compare_single_exact : forall a b, execute_compare_lists [a] [b] = Some (tcmp a b).
Proof. intros. rewrite execute_compare_lists_exact. cbn [lcmp]. now rewrite order_lex_end. Qed.
Lemma compare_pair_exact : forall a b c d,
  execute_compare_lists [a;b] [c;d] = Some (lex (tcmp a c) (tcmp b d)).
Proof. intros. rewrite execute_compare_lists_exact. cbn [lcmp]. now rewrite order_lex_end. Qed.
Definition execute_compare_dispatch (a b : term) : option comparison :=
  compare_next (Nat.compare (rank a) (rank b)) (fun _ =>
  match a,b with
  | Var i,Var j => Some (Nat.compare i j)
  | Lit w s z,Lit w' s' z' => compare_next (Nat.compare w w') (fun _ =>
      compare_next (bcmp s s') (fun _ => Some (Z.compare z z')))
  | Call d ts,Call d' us => compare_next (Nat.compare d d') (fun _ => execute_compare_lists ts us)
  | Prim o w s ts,Prim o' w' s' us => compare_next (Nat.compare (op_rank o) (op_rank o')) (fun _ =>
      compare_next (Nat.compare w w') (fun _ => compare_next (bcmp s s') (fun _ => execute_compare_lists ts us)))
  | Proj D i u,Proj D' j u' => compare_next (type_order_cmp D D') (fun _ =>
      compare_next (Nat.compare i j) (fun _ => execute_compare_lists [u] [u']))
  | Elem D u x,Elem D' u' x' => compare_next (type_order_cmp D D') (fun _ => execute_compare_lists [u;x] [u';x'])
  | FLit F z,FLit F' z' => compare_next (Nat.compare (fmt_rank F) (fmt_rank F')) (fun _ => Some (Z.compare z z'))
  | FPrim o T ts,FPrim o' T' us => compare_next (Nat.compare (fop_rank o) (fop_rank o')) (fun _ =>
      compare_next (type_order_cmp T T') (fun _ => execute_compare_lists ts us))
  | _,_ => None (* wrong std::get alternative; unreachable after equal rank *)
  end).
Theorem execute_compare_dispatch_exact : forall a b,
  execute_compare_dispatch a b = Some (tcmp a b).
Proof.
  intros a b. destruct a,b; unfold execute_compare_dispatch; cbn [rank Nat.compare compare_next tcmp]; try reflexivity;
    repeat apply compare_next_exact;
    try apply execute_compare_lists_exact; try apply compare_single_exact; try apply compare_pair_exact;
    reflexivity.
Qed.
Theorem execute_compare_dispatch_defined : forall a b, execute_compare_dispatch a b <> None.
Proof. intros. rewrite execute_compare_dispatch_exact. discriminate. Qed.
Definition execute_factor_compare a b :=
  compare_next (Nat.compare (List.length a) (List.length b)) (fun _ => execute_compare_lists a b).
Theorem execute_factor_compare_exact : forall a b, execute_factor_compare a b = Some (native_factor_order a b).
Proof. intros. rewrite native_factor_degree_order. unfold execute_factor_compare,degree_order. apply compare_next_exact, execute_compare_lists_exact. Qed.

(* Strict weak order and index safety are properties of the represented
   executable dispatcher for all inputs, not finite regression samples. *)
Theorem factor_dispatch_strict_weak :
  (forall a, execute_factor_compare a a <> Some Lt) /\
  (forall a b c, execute_factor_compare a b = Some Lt -> execute_factor_compare b c = Some Lt -> execute_factor_compare a c = Some Lt) /\
  (forall a b c, execute_factor_compare a b <> Some Lt -> execute_factor_compare b a <> Some Lt ->
     execute_factor_compare b c <> Some Lt -> execute_factor_compare c b <> Some Lt ->
     execute_factor_compare a c <> Some Lt /\ execute_factor_compare c a <> Some Lt).
Proof.
  destruct native_factor_order_strict_weak as [R [T E]]. split.
  - intro a. rewrite execute_factor_compare_exact. intro H. apply (R a). congruence.
  - split.
    + intros a b c. rewrite !execute_factor_compare_exact. intros A B. f_equal. apply (T a b c); congruence.
    + intros a b c. rewrite !execute_factor_compare_exact. intros A B C D.
      pose proof (E a b c ltac:(congruence) ltac:(congruence) ltac:(congruence) ltac:(congruence)) as [L K].
      split; congruence.
Qed.

Local Open Scope string_scope.
Definition comparator_helpers_source : list string := [
  "std::strong_ordering compare_types(const IntType& lhs, const IntType& rhs) {";
  "    if (const auto order = lhs.width <=> rhs.width; std::is_neq(order)) {";
  "        return order;";
  "    }";
  "    return static_cast<std::uint8_t>(lhs.signedness) <=> static_cast<std::uint8_t>(rhs.signedness);";
  "}";
  "";
  "std::strong_ordering compare_lists(const std::vector<Term>& lhs, const std::vector<Term>& rhs) {";
  "    const std::size_t common = std::min(lhs.size(), rhs.size());";
  "    for (std::size_t index = 0; index < common; ++index) {";
  "        if (const auto order = compare(lhs[index], rhs[index]); std::is_neq(order)) {";
  "            return order;";
  "        }";
  "    }";
  "    return lhs.size() <=> rhs.size();";
  "}";
  "";
  "// Monomials are ordered by degree, then by their factors.";
  "struct FactorOrder {";
  "    bool operator()(const std::vector<Term>& lhs, const std::vector<Term>& rhs) const {";
  "        if (lhs.size() != rhs.size()) {";
  "            return lhs.size() < rhs.size();";
  "        }";
  "        return std::is_lt(compare_lists(lhs, rhs));";
  "    }";
  "};"
].

Definition comparator_dispatch_source : list string := [
  "std::strong_ordering compare(const Term& lhs, const Term& rhs) {";
  "    if (const auto order = lhs.node.index() <=> rhs.node.index(); std::is_neq(order)) {";
  "        return order;";
  "    }";
  "    return std::visit(";
  "        [&rhs](const auto& left) -> std::strong_ordering {";
  "            using Node = std::decay_t<decltype(left)>;";
  "            const auto& right = std::get<Node>(rhs.node);";
  "            if constexpr (std::is_same_v<Node, Var>) {";
  "                return left.index.value <=> right.index.value;";
  "            } else if constexpr (std::is_same_v<Node, Literal>) {";
  "                if (const auto order = compare_types(left.type, right.type); std::is_neq(order)) {";
  "                    return order;";
  "                }";
  "                return left.value <=> right.value;";
  "            } else if constexpr (std::is_same_v<Node, Call>) {";
  "                if (const auto order = left.callee.value <=> right.callee.value; std::is_neq(order)) {";
  "                    return order;";
  "                }";
  "                return compare_lists(left.arguments, right.arguments);";
  "            } else if constexpr (std::is_same_v<Node, Projection>) {";
  "                if (const auto order = describe(left.domain) <=> describe(right.domain); std::is_neq(order))";
  "                    return order;";
  "                if (const auto order = left.index <=> right.index; std::is_neq(order))";
  "                    return order;";
  "                return compare_lists(left.arguments, right.arguments);";
  "            } else if constexpr (std::is_same_v<Node, Element>) {";
  "                // The index is an argument, so two observations of one array";
  "                // order by their index terms and are equal only when those";
  "                // terms are identical. Nothing here decides whether two";
  "                // different index terms denote the same element.";
  "                if (const auto order = describe(left.domain) <=> describe(right.domain); std::is_neq(order))";
  "                    return order;";
  "                return compare_lists(left.arguments, right.arguments);";
  "            } else if constexpr (std::is_same_v<Node, FloatLiteral>) {";
  "                // (F, b): two literals of a format are one value exactly when";
  "                // their encodings are equal (`decode_inj`).";
  "                if (const auto order = left.format <=> right.format; std::is_neq(order)) {";
  "                    return order;";
  "                }";
  "                return left.bits <=> right.bits;";
  "            } else if constexpr (std::is_same_v<Node, FloatPrim>) {";
  "                if (const auto order = static_cast<std::uint8_t>(left.op) <=> static_cast<std::uint8_t>(right.op);";
  "                    std::is_neq(order)) {";
  "                    return order;";
  "                }";
  "                if (const auto order = describe(left.type) <=> describe(right.type); std::is_neq(order)) {";
  "                    return order;";
  "                }";
  "                return compare_lists(left.arguments, right.arguments);";
  "            } else {";
  "                static_assert(std::is_same_v<Node, Prim>, ""every term former is ordered by its own rule"");";
  "                if (const auto order = static_cast<std::uint8_t>(left.op) <=> static_cast<std::uint8_t>(right.op);";
  "                    std::is_neq(order)) {";
  "                    return order;";
  "                }";
  "                if (const auto order = compare_types(left.type, right.type); std::is_neq(order)) {";
  "                    return order;";
  "                }";
  "                return compare_lists(left.arguments, right.arguments);";
  "            }";
  "        },";
  "        lhs.node);";
  "}"
].

Definition comparator_describe_source : list string := [
  "std::string describe(Wide value) {";
  "    if (value == 0) {";
  "        return ""0"";";
  "    }";
  "    Unsigned rest = magnitude(value);";
  "    std::string digits;";
  "    while (rest != 0) {";
  "        digits.push_back(static_cast<char>('0' + static_cast<int>(rest % 10u)));";
  "        rest /= 10u;";
  "    }";
  "    if (value < 0) {";
  "        digits.push_back('-');";
  "    }";
  "    return {digits.rbegin(), digits.rend()};";
  "}";
  "";
  "std::string describe(const IntType& type) {";
  "    // No machine type prints as `z`, so the printed forms of distinct types";
  "    // stay distinct (KERNEL.md 2).";
  "    if (is_unbounded(type)) {";
  "        return ""z"";";
  "    }";
  "    std::string text = type.signedness == Signedness::Signed ? ""i"" : ""u"";";
  "    text += std::to_string(type.width);";
  "    return text;";
  "}";
  "";
  "std::string describe(FloatFormat format) {";
  "    switch (format) {";
  "        case FloatFormat::Binary32:";
  "            return ""binary32"";";
  "        case FloatFormat::Binary64:";
  "            return ""binary64"";";
  "    }";
  "    return ""binary?"";";
  "}";
  "";
  "std::string describe(const Type& type) {";
  "    if (type.is_integer()) {";
  "        return describe(type.integer_type());";
  "    }";
  "    // No integer type prints as `float`, so the printed forms stay distinct.";
  "    if (type.is_float()) {";
  "        return ""float("" + describe(std::get<FloatType>(type.node).format) + "")"";";
  "    }";
  "    if (type.is_indexed()) {";
  "        const auto& indexed = std::get<IndexedType>(type.node);";
  "        const std::string element = indexed.element.size() == 1 ? describe(indexed.element[0]) : ""?"";";
  "        return ""indexed["" + describe(indexed.extent) + ""]{"" + element + ""}"";";
  "    }";
  "    const auto& value = std::get<ValueType>(type.node);";
  "    std::string result = ""value["" + std::to_string(value.identity.size()) + "":"" + value.identity + ""]{"";";
  "    for (const auto& projection : value.projections)";
  "        result += describe(projection) + "";"";";
  "    return result + ""}"";";
  "}"
].

Definition compile_comparator_source helpers dispatch description :=
  source_lines_equal helpers comparator_helpers_source &&
  source_lines_equal dispatch comparator_dispatch_source &&
  source_lines_equal description comparator_describe_source.
Theorem compile_comparator_source_exact : forall h d s,
  compile_comparator_source h d s = true <-> h = comparator_helpers_source /\
    d = comparator_dispatch_source /\ s = comparator_describe_source.
Proof. intros. unfold compile_comparator_source. repeat rewrite andb_true_iff. repeat rewrite source_lines_equal_exact. tauto. Qed.
Definition execute_comparator_source h d s a b :=
  if compile_comparator_source h d s then execute_compare_dispatch a b else None.
Definition execute_factor_source h d s a b :=
  if compile_comparator_source h d s then execute_factor_compare a b else None.
Theorem comparator_source_refines : forall h d s a b c,
  execute_comparator_source h d s a b = Some c -> c = tcmp a b /\
  h = comparator_helpers_source /\ d = comparator_dispatch_source /\ s = comparator_describe_source.
Proof.
  intros h d s a b c E. unfold execute_comparator_source in E.
  destruct (compile_comparator_source h d s) eqn:C; [|discriminate].
  rewrite execute_compare_dispatch_exact in E. inversion E; subst c.
  split; [reflexivity|now apply compile_comparator_source_exact].
Qed.
Theorem factor_source_exact : forall h d s a b,
  compile_comparator_source h d s = true -> execute_factor_source h d s a b = Some (native_factor_order a b).
Proof. intros. unfold execute_factor_source. rewrite H. apply execute_factor_compare_exact. Qed.
Theorem factor_source_refusal : forall h d s a b,
  compile_comparator_source h d s = false -> execute_factor_source h d s a b = None.
Proof. intros. unfold execute_factor_source. now rewrite H. Qed.
Theorem factor_source_strict_weak : forall h d s,
  compile_comparator_source h d s = true ->
  (forall a, execute_factor_source h d s a a <> Some Lt) /\
  (forall a b c, execute_factor_source h d s a b = Some Lt -> execute_factor_source h d s b c = Some Lt -> execute_factor_source h d s a c = Some Lt) /\
  (forall a b c, execute_factor_source h d s a b <> Some Lt -> execute_factor_source h d s b a <> Some Lt ->
     execute_factor_source h d s b c <> Some Lt -> execute_factor_source h d s c b <> Some Lt ->
     execute_factor_source h d s a c <> Some Lt /\ execute_factor_source h d s c a <> Some Lt).
Proof. intros h d s H. unfold execute_factor_source. rewrite H. apply factor_dispatch_strict_weak. Qed.

Example comparator_recognized : compile_comparator_source comparator_helpers_source comparator_dispatch_source comparator_describe_source = true.
Proof. vm_compute. reflexivity. Qed.
Example comparator_empty_body_refused : execute_comparator_source comparator_helpers_source [] comparator_describe_source (Var 0) (Var 0) = None.
Proof. vm_compute. reflexivity. Qed.
Example compare_list_shorter : execute_compare_lists [Var 1] [Var 1; Var 0] = Some Lt.
Proof. vm_compute. reflexivity. Qed.
Example compare_list_early_exit : compare_index_loop 2 0 [Var 1] [Var 2] = Some Lt.
Proof. vm_compute. reflexivity. Qed.
Example compare_list_bad_index_refused : compare_index_loop 1 1 [Var 1] [Var 1] = None.
Proof. vm_compute. reflexivity. Qed.

(* The parsed comparator's Eq result is no longer merely equivalence of
   text encodings: it identifies the entire represented payload. *)
From CppL Require Import NativeTermIdentity.
Theorem comparator_source_equal_exact : forall h d s a b,
  compile_comparator_source h d s = true ->
  execute_comparator_source h d s a b = Some Eq <-> a=b.
Proof.
  intros h d s a b C. unfold execute_comparator_source. rewrite C,execute_compare_dispatch_exact.
  split; [intro E; injection E as E; now apply term_compare_equal_exact|intros ->; now rewrite term_compare_self].
Qed.
Theorem factor_source_equal_exact : forall h d s a b,
  compile_comparator_source h d s = true ->
  execute_factor_source h d s a b = Some Eq <-> a=b.
Proof.
  intros h d s a b C. rewrite factor_source_exact by exact C.
  split; [intro E; injection E as E; now apply native_factor_equal_exact|intros ->; now rewrite native_factor_order_self].
Qed.
