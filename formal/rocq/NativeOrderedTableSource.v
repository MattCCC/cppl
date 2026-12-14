(* Exact capture of the small production table. The operational tree model
   establishes its represented map behavior; this is not an ISO C++ parser. *)
From Stdlib Require Import List String Bool Arith.
From CppL Require Import NativeOrderedTable NativeContainers NativeMapOrder NativeBoxSource.
Import ListNotations.
Local Open Scope string_scope.
Definition ordered_table_source : list string := [
  "#pragma once";
  "";
  "#include <cassert>";
  "#include <functional>";
  "#include <memory>";
  "#include <tuple>";
  "#include <type_traits>";
  "#include <utility>";
  "";
  "namespace cppl::kernel::detail {";
  "";
  "// Internal ordered table used by the arithmetic builder. A stateless strict";
  "// weak order is required. Nodes never move: rotations transfer ownership, not";
  "// values. No comparison, allocation or payload copy occurs during a rotation.";
  "// This is deliberately not a replacement for the public std::map interface.";
  "template <class Key, class Value, class Less = std::less<Key>> class OrderedTable {";
  "    static_assert(std::is_empty_v<Less> && std::is_nothrow_default_constructible_v<Less>);";
  "    static_assert(std::is_nothrow_destructible_v<Key> && std::is_nothrow_destructible_v<Value>);";
  "    struct Node {";
  "        std::pair<const Key, Value> row;";
  "        std::unique_ptr<Node> left, right;";
  "        Node* parent;";
  "        int height = 1;";
  "        template <class K, class... Args>";
  "        Node(Node* p, K&& key, Args&&... args)";
  "            : row(std::piecewise_construct, std::forward_as_tuple(std::forward<K>(key)),";
  "                  std::forward_as_tuple(std::forward<Args>(args)...)),";
  "              parent(p) {}";
  "    };";
  "    using Owner = std::unique_ptr<Node>;";
  "";
  "    static int height(const Owner& n) noexcept {";
  "        return n ? n->height : 0;";
  "    }";
  "    static void refresh(Node& n) noexcept {";
  "        const int l = height(n.left), r = height(n.right);";
  "        n.height = 1 + (l > r ? l : r);";
  "    }";
  "    static int balance(const Node& n) noexcept {";
  "        return height(n.left) - height(n.right);";
  "    }";
  "    static void rotate_left(Owner& root) noexcept {";
  "        assert(root && root->right);";
  "        auto x = std::move(root);";
  "        auto y = std::move(x->right);";
  "        x->right = std::move(y->left);";
  "        if (x->right)";
  "            x->right->parent = x.get();";
  "        y->parent = x->parent;";
  "        x->parent = y.get();";
  "        refresh(*x);";
  "        y->left = std::move(x);";
  "        refresh(*y);";
  "        root = std::move(y);";
  "    }";
  "    static void rotate_right(Owner& root) noexcept {";
  "        assert(root && root->left);";
  "        auto x = std::move(root);";
  "        auto y = std::move(x->left);";
  "        x->left = std::move(y->right);";
  "        if (x->left)";
  "            x->left->parent = x.get();";
  "        y->parent = x->parent;";
  "        x->parent = y.get();";
  "        refresh(*x);";
  "        y->right = std::move(x);";
  "        refresh(*y);";
  "        root = std::move(y);";
  "    }";
  "    static void rebalance(Owner& root) noexcept {";
  "        if (!root)";
  "            return;";
  "        refresh(*root);";
  "        if (balance(*root) > 1) {";
  "            if (balance(*root->left) < 0)";
  "                rotate_left(root->left);";
  "            rotate_right(root);";
  "        } else if (balance(*root) < -1) {";
  "            if (balance(*root->right) > 0)";
  "                rotate_right(root->right);";
  "            rotate_left(root);";
  "        }";
  "    }";
  "    static const Node* first(const Node* n) noexcept {";
  "        while (n && n->left)";
  "            n = n->left.get();";
  "        return n;";
  "    }";
  "    static const Node* successor(const Node* n) noexcept {";
  "        assert(n);";
  "        if (n->right)";
  "            return first(n->right.get());";
  "        while (n->parent && n == n->parent->right.get())";
  "            n = n->parent;";
  "        return n->parent;";
  "    }";
  "    static Owner clone(const Owner& source, Node* parent) {";
  "        if (!source)";
  "            return {};";
  "        auto copy = std::make_unique<Node>(parent, source->row.first, source->row.second);";
  "        copy->left = clone(source->left, copy.get());";
  "        copy->right = clone(source->right, copy.get());";
  "        refresh(*copy);";
  "        return copy;";
  "    }";
  "    template <class K, class... Args>";
  "    static std::pair<Node*, bool> insert(Owner& root, Node* parent, K&& key, Args&&... args) {";
  "        if (!root) {";
  "            // Construct off-tree; on any exception the old tree is unchanged.";
  "            root = std::make_unique<Node>(parent, std::forward<K>(key), std::forward<Args>(args)...);";
  "            return {root.get(), true};";
  "        }";
  "        std::pair<Node*, bool> result;";
  "        if (Less{}(key, root->row.first)) {";
  "            result = insert(root->left, root.get(), std::forward<K>(key), std::forward<Args>(args)...);";
  "        } else if (Less{}(root->row.first, key)) {";
  "            result = insert(root->right, root.get(), std::forward<K>(key), std::forward<Args>(args)...);";
  "        } else {";
  "            return {root.get(), false};";
  "        }";
  "        if (result.second)";
  "            rebalance(root);";
  "        return result;";
  "    }";
  "    static Owner detach_first(Owner& root) noexcept {";
  "        assert(root);";
  "        if (!root->left) {";
  "            auto old = std::move(root);";
  "            root = std::move(old->right);";
  "            if (root)";
  "                root->parent = old->parent;";
  "            return old;";
  "        }";
  "        auto old = detach_first(root->left);";
  "        rebalance(root);";
  "        return old;";
  "    }";
  "    static bool remove(Owner& root, const Key& key) {";
  "        if (!root)";
  "            return false;";
  "        if (Less{}(key, root->row.first)) {";
  "            if (!remove(root->left, key))";
  "                return false;";
  "        } else if (Less{}(root->row.first, key)) {";
  "            if (!remove(root->right, key))";
  "                return false;";
  "        } else {";
  "            auto old = std::move(root);";
  "            if (!old->left) {";
  "                root = std::move(old->right);";
  "            } else if (!old->right) {";
  "                root = std::move(old->left);";
  "            } else {";
  "                root = detach_first(old->right);";
  "                root->left = std::move(old->left);";
  "                root->right = std::move(old->right);";
  "                root->left->parent = root.get();";
  "                if (root->right)";
  "                    root->right->parent = root.get();";
  "            }";
  "            if (root)";
  "                root->parent = old->parent;";
  "        }";
  "        rebalance(root);";
  "        return true;";
  "    }";
  "    // Used by native tests; never invoked by Builder's hot path.";
  "    static bool valid(const Node* n, const Node* parent, const Key* lo, const Key* hi) {";
  "        if (!n)";
  "            return true;";
  "        const int l = height(n->left), r = height(n->right);";
  "        return n->parent == parent && (!lo || Less{}(*lo, n->row.first)) && (!hi || Less{}(n->row.first, *hi)) &&";
  "               l - r >= -1 && l - r <= 1 && n->height == 1 + (l > r ? l : r) &&";
  "               valid(n->left.get(), n, lo, &n->row.first) && valid(n->right.get(), n, &n->row.first, hi);";
  "    }";
  "";
  "  public:";
  "    class const_iterator {";
  "        friend class OrderedTable;";
  "        const Node* node_ = nullptr;";
  "        explicit const_iterator(const Node* n) noexcept : node_(n) {}";
  "";
  "      public:";
  "        const_iterator() = default;";
  "        const std::pair<const Key, Value>& operator*() const noexcept {";
  "            assert(node_);";
  "            return node_->row;";
  "        }";
  "        const std::pair<const Key, Value>* operator->() const noexcept {";
  "            return std::addressof(**this);";
  "        }";
  "        const_iterator& operator++() noexcept {";
  "            node_ = successor(node_);";
  "            return *this;";
  "        }";
  "        friend bool operator==(const_iterator, const_iterator) = default;";
  "    };";
  "    OrderedTable() = default;";
  "    OrderedTable(const OrderedTable& other) : root_(clone(other.root_, nullptr)) {}";
  "    OrderedTable(OrderedTable&&) noexcept = default;";
  "    OrderedTable& operator=(const OrderedTable& other) {";
  "        if (this != &other) {";
  "            auto copy = clone(other.root_, nullptr);";
  "            root_ = std::move(copy);";
  "        }";
  "        return *this;";
  "    }";
  "    OrderedTable& operator=(OrderedTable&& other) noexcept {";
  "        if (this != &other)";
  "            root_ = std::move(other.root_);";
  "        return *this;";
  "    }";
  "    [[nodiscard]] bool empty() const noexcept {";
  "        return !root_;";
  "    }";
  "    [[nodiscard]] const_iterator begin() const noexcept {";
  "        return const_iterator(first(root_.get()));";
  "    }";
  "    [[nodiscard]] const_iterator end() const noexcept {";
  "        return const_iterator(nullptr);";
  "    }";
  "    [[nodiscard]] const_iterator find(const Key& key) const {";
  "        const Node* n = root_.get();";
  "        while (n) {";
  "            if (Less{}(key, n->row.first))";
  "                n = n->left.get();";
  "            else if (Less{}(n->row.first, key))";
  "                n = n->right.get();";
  "            else";
  "                return const_iterator(n);";
  "        }";
  "        return end();";
  "    }";
  "    template <class K, class... Args> std::pair<const_iterator, bool> try_emplace(K&& key, Args&&... args) {";
  "        auto [n, inserted] = insert(root_, nullptr, std::forward<K>(key), std::forward<Args>(args)...);";
  "        return {const_iterator(n), inserted};";
  "    }";
  "    template <class K, class V> std::pair<const_iterator, bool> emplace(K&& key, V&& value) {";
  "        return try_emplace(std::forward<K>(key), std::forward<V>(value));";
  "    }";
  "    Value& operator[](const Key& key) {";
  "        return insert(root_, nullptr, key).first->row.second;";
  "    }";
  "    bool erase(const Key& key) {";
  "        return remove(root_, key);";
  "    }";
  "    [[nodiscard]] int tree_height() const noexcept {";
  "        return height(root_);";
  "    }";
  "    [[nodiscard]] bool invariant() const {";
  "        return valid(root_.get(), nullptr, nullptr, nullptr);";
  "    }";
  "";
  "  private:";
  "    Owner root_;";
  "};";
  "";
  "} // namespace cppl::kernel::detail"
].
Definition recognize_ordered_table src := lines_eqb src ordered_table_source.
Theorem ordered_table_source_exact : forall src,
  recognize_ordered_table src = true -> src = ordered_table_source.
Proof. intros src E. unfold recognize_ordered_table in E. now apply lines_eqb_exact in E. Qed.
Definition execute_table_find {V} src k (t : ordered_tree (nat*V)) :=
  if recognize_ordered_table src then Some (@tree_find nat V Nat.compare k t) else None.
Definition execute_table_insert {V} src k v (t : ordered_tree (nat*V)) :=
  if recognize_ordered_table src then Some (@tree_insert nat V Nat.compare k v t) else None.
Definition execute_table_remove {V} src k (t : ordered_tree (nat*V)) :=
  if recognize_ordered_table src then Some (@tree_remove nat V Nat.compare k t) else None.
Theorem source_table_find_refines : forall V src k (t : ordered_tree (nat*V)) r,
  @table_ordered nat V Nat.compare t -> execute_table_find src k t = Some r ->
  r = @ordered_find nat Nat.compare V k (tree_rows t).
Proof. intros V src k t r O E. unfold execute_table_find in E. destruct (recognize_ordered_table src); [|discriminate].
  inversion E; subst r. now apply uint_tree_lookup. Qed.
Theorem source_table_insert_refines : forall V src k v (t u : ordered_tree (nat*V)) flag,
  @table_ordered nat V Nat.compare t -> execute_table_insert src k v t = Some (u,flag) ->
  @table_ordered nat V Nat.compare u /\
  tree_rows u = match @ordered_find nat Nat.compare V k (tree_rows t) with Some _ => tree_rows t
      | None => @ordered_put nat Nat.compare V k v (tree_rows t) end.
Proof.
  intros V src k v t u flag O E. unfold execute_table_insert in E. destruct (recognize_ordered_table src); [|discriminate].
  assert (Result : @tree_insert nat V Nat.compare k v t = (u,flag)) by congruence.
  pose proof (uint_tree_insert V t k v O) as W. rewrite Result in W. cbn [fst] in W. split; [exact W|].
  assert (R : tree_rows (fst (@tree_insert nat V Nat.compare k v t)) =
    match @ordered_find nat Nat.compare V k (tree_rows t) with Some _ => tree_rows t
      | None => @ordered_put nat Nat.compare V k v (tree_rows t) end).
  { eapply tree_insert_map_refines; eauto using Nat.compare_eq_iff, natural_compare_reverse, natural_compare_transitive. }
  now rewrite Result in R.
Qed.
Theorem source_table_remove_refines : forall V src k (t u : ordered_tree (nat*V)) flag,
  @table_ordered nat V Nat.compare t -> execute_table_remove src k t = Some (u,flag) ->
  @table_ordered nat V Nat.compare u /\ tree_rows u = @ordered_erase nat Nat.compare V k (tree_rows t).
Proof.
  intros V src k t u flag O E. unfold execute_table_remove in E. destruct (recognize_ordered_table src); [|discriminate].
  assert (Result : @tree_remove nat V Nat.compare k t = (u,flag)) by congruence.
  pose proof (uint_tree_remove V t k O) as W. rewrite Result in W. cbn [fst] in W. split; [exact W|].
  assert (R : tree_rows (fst (@tree_remove nat V Nat.compare k t)) = @ordered_erase nat Nat.compare V k (tree_rows t)).
  { eapply tree_remove_rows; eauto using Nat.compare_eq_iff, natural_compare_reverse, natural_compare_transitive. }
  now rewrite Result in R.
Qed.

(* Stronger source projections include operation flags, global balance and
   the actual cursor's parent-path steps, not just row-set equality. *)
From CppL Require Import NativeOrderedBalance NativeOrderedCursor NativeOrderedSearch.
Theorem source_table_insert_complete : forall V src k v (t u : ordered_tree (nat*V)) flag,
  @table_ordered nat V Nat.compare t -> avl_balanced t ->
  execute_table_insert src k v t = Some (u,flag) ->
  @table_ordered nat V Nat.compare u /\ avl_balanced u /\ height_gap t u 1 /\
  flag = negb (@has_value V (@tree_find nat V Nat.compare k t)).
Proof.
  intros V src k v t u flag O B E.
  destruct (source_table_insert_refines V src k v t u flag O E) as [W _].
  unfold execute_table_insert in E. destruct (recognize_ordered_table src); [|discriminate].
  assert (R : @tree_insert nat V Nat.compare k v t = (u,flag)) by congruence.
  pose proof (@tree_insert_avl nat V Nat.compare k v t B) as A. rewrite R in A.
  pose proof (@insert_flag_exact nat V Nat.compare k v t) as F. rewrite R in F.
  cbn [fst snd] in A,F. tauto.
Qed.
Theorem source_table_remove_complete : forall V src k (t u : ordered_tree (nat*V)) flag,
  @table_ordered nat V Nat.compare t -> avl_balanced t ->
  execute_table_remove src k t = Some (u,flag) ->
  @table_ordered nat V Nat.compare u /\ avl_balanced u /\ height_gap t u 1 /\
  flag = @has_value V (@tree_find nat V Nat.compare k t).
Proof.
  intros V src k t u flag O B E.
  destruct (source_table_remove_refines V src k t u flag O E) as [W _].
  unfold execute_table_remove in E. destruct (recognize_ordered_table src); [|discriminate].
  assert (R : @tree_remove nat V Nat.compare k t = (u,flag)) by congruence.
  pose proof (@tree_remove_avl nat V Nat.compare k t B) as A. rewrite R in A.
  pose proof (@remove_flag_exact nat V Nat.compare k t) as F. rewrite R in F.
  cbn [fst snd] in A,F. tauto.
Qed.
Definition execute_table_iteration {A} src (t : ordered_tree A) :=
  if recognize_ordered_table src then Some (cursor_run (List.length (tree_rows t)) (cursor_first t [])) else None.
Theorem source_table_iteration_exact : forall A src (t : ordered_tree A) rows,
  execute_table_iteration src t = Some rows -> rows = tree_rows t.
Proof.
  intros A src t rows E. unfold execute_table_iteration in E.
  destruct (recognize_ordered_table src); [|discriminate]. inversion E; subst rows. apply cursor_walk_all.
Qed.
