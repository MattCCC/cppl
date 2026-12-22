(* ISO C++ makes every operation of an associative container undefined unless
   its comparison induces a strict weak ordering on the keys
   ([associative.reqmts.general], [alg.sorting]). The interpreter runs a map
   with whatever comparison the program supplies, so this is a fact about the
   kernel's comparators, proved here: the order of every map of the kernel is
   a strict weak order, indeed a strict total one, and the comparison the
   interpreter runs for the map computes it.

   The maps of the kernel, and the order the interpreter runs for each
   (NativeCxxSemantics.map_order: `natural_order` when the type names no
   comparison, else the operator() of the named class):
   - Work::terms, std::map<std::vector<Term>, Wide, FactorOrder>
     (arithmetic.cpp): FactorOrder::operator().
   - Builder::variables_, values_, divisions_,
     detail::OrderedTable<TypedTerm, _, TypedTermOrder> (linear.cpp):
     TypedTermOrder::operator().
   - Expression::terms, Builder::ranges_ (linear.cpp) and the coefficients of
     certificate.cpp, detail::OrderedTable<std::uint32_t, _>: std::less, run
     as `natural_order` on integers of one kind. *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Normalize NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxMaps NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelInterface NativeKernelPolynomials
  NativeKernelDescriptions NativeKernelComparison NativeKernelReader NativeKernelLinearState NativeKernelLinearValues.
From CppL Require NativeComparatorLaws.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* ------------------------------------------------------------------------ *)
(* The order of terms: compare() of arithmetic.cpp, as Normalize.tcmp.      *)

Theorem tcmp_reflexive : forall t, tcmp t t = Eq.
Proof. exact NativeComparatorLaws.term_comparison_reflexive. Qed.
Theorem tcmp_antisymmetric : forall a b, tcmp a b = CompOpp (tcmp b a).
Proof. intros a b. exact (NativeComparatorLaws.term_comparison_reverse a b). Qed.
Theorem tcmp_transitive : forall a b c, tcmp a b = Lt -> tcmp b c = Lt -> tcmp a c = Lt.
Proof. exact NativeComparatorLaws.term_comparison_lt_trans. Qed.
Theorem tcmp_equal : forall a b, tcmp a b = Eq -> a = b.
Proof. intros a b. apply NativeComparatorLaws.term_comparison_eq. Qed.

(* ------------------------------------------------------------------------ *)
(* FactorOrder: the shorter list first; lists of one length by their first  *)
(* difference under compare().                                              *)

Definition factor_less (a b : list term) : bool :=
  if Nat.eqb (List.length a) (List.length b) then match lcmp a b with Lt => true | _ => false end
  else Nat.ltb (List.length a) (List.length b).

Lemma factor_less_flt : forall a b, factor_less a b = flt a b.
Proof.
  intros a b. unfold factor_less, flt. destruct (Nat.eqb_spec (List.length a) (List.length b)) as [E|N].
  - rewrite E, Nat.ltb_irrefl. reflexivity.
  - rewrite andb_false_l, orb_false_r. reflexivity.
Qed.
Lemma factor_less_key : forall a b, factor_less a b = true <-> NativeComparatorLaws.factor_key_cmp a b = Lt.
Proof. intros a b. rewrite factor_less_flt. apply NativeComparatorLaws.factor_order_exact. Qed.
Lemma factor_less_not : forall a b, factor_less a b = false <-> NativeComparatorLaws.factor_key_cmp a b <> Lt.
Proof. intros a b. rewrite <- factor_less_key. destruct (factor_less a b); split; congruence. Qed.

Theorem factor_less_irreflexive : forall a, factor_less a a = false.
Proof.
  intros a. apply factor_less_not. rewrite (proj2 (NativeComparatorLaws.factor_key_eq a a) eq_refl). discriminate.
Qed.
Theorem factor_less_transitive : forall a b c,
  factor_less a b = true -> factor_less b c = true -> factor_less a c = true.
Proof.
  intros a b c E F. apply factor_less_key in E, F. apply factor_less_key.
  exact (NativeComparatorLaws.factor_key_lt_trans a b c E F).
Qed.
Theorem factor_less_asymmetric : forall a b, factor_less a b = true -> factor_less b a = false.
Proof.
  intros a b E. apply factor_less_key in E. apply factor_less_not. intro F.
  pose proof (NativeComparatorLaws.factor_key_reverse a b) as R. rewrite E, F in R. discriminate.
Qed.
Theorem factor_equivalent_equal : forall a b,
  factor_less a b = false -> factor_less b a = false -> a = b.
Proof.
  intros a b E F. apply factor_less_not in E, F. apply NativeComparatorLaws.factor_key_eq.
  pose proof (NativeComparatorLaws.factor_key_reverse a b) as R.
  destruct (NativeComparatorLaws.factor_key_cmp a b); [reflexivity|contradiction|].
  destruct (NativeComparatorLaws.factor_key_cmp b a); cbn in R; try discriminate. contradiction.
Qed.
Theorem factor_equivalence_transitive : forall a b c,
  factor_less a b = false -> factor_less b a = false -> factor_less b c = false -> factor_less c b = false ->
  factor_less a c = false /\ factor_less c a = false.
Proof.
  intros a b c E F G H. apply factor_equivalent_equal in E; [|exact F]. apply factor_equivalent_equal in G; [|exact H].
  subst. split; apply factor_less_irreflexive.
Qed.
(* Two keys are ordered one way or the other, or they are the same key. *)
Theorem factor_less_total : forall a b, factor_less a b = true \/ a = b \/ factor_less b a = true.
Proof.
  intros a b. destruct (factor_less a b) eqn:E; [left; reflexivity|].
  destruct (factor_less b a) eqn:F; [right; right; reflexivity|].
  right; left. exact (factor_equivalent_equal a b E F).
Qed.

(* ------------------------------------------------------------------------ *)
(* FactorOrder::operator(), run from its source.                            *)

Abbreviation factor_order_function :=
  ltac:(function_number "kernel/src/arithmetic.cpp" "FactorOrder::operator()" 0) (only parsing).

#[local] Hint Resolve describe_type_spec : kernel_specs.

(* The keys by value or by place, as compare() takes its arguments: the
   result is the order above, the store is as it was, the only exception is a
   failed allocation, and nothing is undefined. *)
Theorem factor_order_runs : forall refuse a b ts us M n,
  below n M -> gives M a (enc_factors ts) -> gives M b (enc_factors us) ->
  every term_fits ts -> every term_fits us -> fits_size (List.length ts) -> fits_size (List.length us) ->
  pure (kernel refuse factor_order_function [RVal (VObj C_FactorOrder []); a; b]) M n
    (yields (VBool (factor_less ts us))) only_allocation.
Proof.
  intros refuse a b k k' M n B A1 A2 K K' L L'. rewrite factor_less_flt. unfold enc_factors in *. enter.
  cbn [located]. apply pure_cell; [below_tac|]. intros M1 p1 n1 B1 Ln X1 F1.
  repeat bind. known_bounds. numerals. run'.
  all: leave; unfold yields, flt; rewrite ?length_map in *; booleans.
Qed.

(* The comparison the interpreter runs for the map of a Work. *)
Lemma factor_order_registered :
  for_class C_FactorOrder (functors kernel_tables) = Some factor_order_function.
Proof. vm_compute. reflexivity. Qed.
Theorem factor_map_compares : forall refuse ts us M n,
  below n M -> every term_fits ts -> every term_fits us -> fits_size (List.length ts) -> fits_size (List.length us) ->
  pure (map_order (kernel refuse) (functors kernel_tables) (Some C_FactorOrder) (enc_factors ts) (enc_factors us)) M n
    (fun x => x = factor_less ts us) only_allocation.
Proof.
  intros refuse ts us M n B T U L L'. rewrite factor_less_flt.
  exact (factor_map_order refuse (functors kernel_tables) factor_order_registered ts us M n B (conj T L) (conj U L')).
Qed.

(* ------------------------------------------------------------------------ *)
(* TypedTermOrder: by width, then signedness, then compare() on the term.   *)

Theorem typed_less_irreflexive : forall a, key_ltb a a = false.
Proof. intros a. apply key_ltb_false, key_lt_irrefl. Qed.
Theorem typed_less_transitive : forall a b c, key_ltb a b = true -> key_ltb b c = true -> key_ltb a c = true.
Proof. intros a b c E F. apply key_ltb_lt in E, F. apply key_ltb_lt. exact (key_lt_trans a b c E F). Qed.
Theorem typed_less_asymmetric : forall a b, key_ltb a b = true -> key_ltb b a = false.
Proof. intros a b E. apply key_ltb_lt in E. apply key_ltb_false. exact (key_lt_asym a b E). Qed.
Theorem typed_equivalent_equal : forall a b, key_ltb a b = false -> key_ltb b a = false -> a = b.
Proof.
  intros a b E F. apply key_ltb_false in E, F.
  destruct (key_lt_total a b) as [H|[H|H]]; [contradiction|exact H|contradiction].
Qed.

Lemma typed_order_registered :
  for_class C_TypedTermOrder (functors kernel_tables) = Some (NativeKernelLinearValues.here "TypedTermOrder::operator()" 0).
Proof. vm_compute. reflexivity. Qed.
(* The comparison the interpreter runs for the tables of a Builder. *)
Theorem typed_map_compares : forall refuse a b M n,
  below n M -> key_fits a -> key_fits b ->
  pure (map_order (kernel refuse) (functors kernel_tables) (Some C_TypedTermOrder) (enc_key a) (enc_key b)) M n
    (fun x => x = key_ltb a b) only_allocation.
Proof.
  intros refuse. exact (typed_map_order (compare_refines_proof describe_type_spec) refuse (functors kernel_tables) typed_order_registered).
Qed.

(* ------------------------------------------------------------------------ *)
(* std::less on integers: the interpreter's natural_order.                 *)

(* Two integers of one kind are compared by value; nothing is thrown. *)
Theorem natural_order_runs : forall refuse k x y M n,
  pure (map_order (kernel refuse) (functors kernel_tables) None (VInt k x) (VInt k y)) M n
    (fun c => c = Z.ltb x y) nothing.
Proof.
  intros refuse k x y M n. cbn [map_order]. unfold natural_order.
  assert (K : ikind_eqb k k = true) by (destruct k; cbn [ikind_eqb]; rewrite ?Z.eqb_refl; reflexivity).
  rewrite K. unfold pure. apply wp_ret. unfold returns. cbn [memory next]. auto.
Qed.
Theorem integer_less_irreflexive : forall x, Z.ltb x x = false.
Proof. exact Z.ltb_irrefl. Qed.
Theorem integer_less_transitive : forall x y z, Z.ltb x y = true -> Z.ltb y z = true -> Z.ltb x z = true.
Proof. intros x y z. rewrite !Z.ltb_lt. lia. Qed.
Theorem integer_equivalent_equal : forall x y, Z.ltb x y = false -> Z.ltb y x = false -> x = y.
Proof. intros x y. rewrite !Z.ltb_ge. lia. Qed.

(* ------------------------------------------------------------------------ *)
(* The order std::ranges::merge is given in arithmetic.cpp:                 *)
(* std::is_lt(compare(a, b)), which is tlt.                                 *)

Theorem term_less_irreflexive : forall t, tlt t t = false.
Proof. intros t. unfold tlt. rewrite tcmp_reflexive. reflexivity. Qed.
Theorem term_less_transitive : forall a b c, tlt a b = true -> tlt b c = true -> tlt a c = true.
Proof.
  intros a b c. unfold tlt. destruct (tcmp a b) eqn:E; try discriminate. destruct (tcmp b c) eqn:F; try discriminate.
  rewrite (tcmp_transitive a b c E F). reflexivity.
Qed.
Theorem term_equivalent_equal : forall a b, tlt a b = false -> tlt b a = false -> a = b.
Proof.
  intros a b. unfold tlt. rewrite (tcmp_antisymmetric b a).
  destruct (tcmp a b) eqn:E; cbn; try discriminate; intros _ _. exact (tcmp_equal a b E).
Qed.

(* ------------------------------------------------------------------------ *)
(* What ISO C++ requires of the comparison of an associative container or a *)
(* sorted algorithm: irreflexive, transitive, and incomparability           *)
(* transitive. Every order here is moreover total: incomparable keys are    *)
(* equal.                                                                   *)

Definition strict_weak_order {K} (less : K -> K -> bool) : Prop :=
  (forall a, less a a = false) /\
  (forall a b c, less a b = true -> less b c = true -> less a c = true) /\
  (forall a b c, less a b = false -> less b a = false -> less b c = false -> less c b = false ->
     less a c = false /\ less c a = false).
Definition strict_total_order {K} (less : K -> K -> bool) : Prop :=
  strict_weak_order less /\ forall a b, less a b = false -> less b a = false -> a = b.

Lemma total_from_equal : forall K (less : K -> K -> bool),
  (forall a, less a a = false) ->
  (forall a b c, less a b = true -> less b c = true -> less a c = true) ->
  (forall a b, less a b = false -> less b a = false -> a = b) ->
  strict_total_order less.
Proof.
  intros K less I T E. split; [split; [exact I | split; [exact T|]]|exact E].
  intros a b c F G H J. rewrite (E a b F G), (E b c H J). split; apply I.
Qed.

Theorem kernel_comparators_strict_weak :
  (* Work::terms, std::map<std::vector<Term>, Wide, FactorOrder>. *)
  strict_total_order factor_less /\
  (forall refuse a b ts us M n,
     below n M -> gives M a (enc_factors ts) -> gives M b (enc_factors us) ->
     every term_fits ts -> every term_fits us -> fits_size (List.length ts) -> fits_size (List.length us) ->
     pure (kernel refuse factor_order_function [RVal (VObj C_FactorOrder []); a; b]) M n
       (yields (VBool (factor_less ts us))) only_allocation) /\
  (forall refuse ts us M n,
     below n M -> every term_fits ts -> every term_fits us -> fits_size (List.length ts) -> fits_size (List.length us) ->
     pure (map_order (kernel refuse) (functors kernel_tables) (Some C_FactorOrder) (enc_factors ts) (enc_factors us)) M n
       (fun x => x = factor_less ts us) only_allocation) /\
  (* The tables of a Builder, detail::OrderedTable<TypedTerm, _, TypedTermOrder>. *)
  strict_total_order key_ltb /\
  (forall refuse a b M n, below n M -> key_fits a -> key_fits b ->
     pure (map_order (kernel refuse) (functors kernel_tables) (Some C_TypedTermOrder) (enc_key a) (enc_key b)) M n
       (fun x => x = key_ltb a b) only_allocation) /\
  (* detail::OrderedTable<std::uint32_t, _>: integers of one kind. *)
  strict_total_order Z.ltb /\
  (forall refuse k x y M n,
     pure (map_order (kernel refuse) (functors kernel_tables) None (VInt k x) (VInt k y)) M n
       (fun c => c = Z.ltb x y) nothing) /\
  (* The order of std::ranges::merge on the factors of two monomials. *)
  strict_total_order tlt.
Proof.
  split; [apply total_from_equal; [exact factor_less_irreflexive | exact factor_less_transitive | exact factor_equivalent_equal]|].
  split; [exact factor_order_runs|]. split; [exact factor_map_compares|].
  split; [apply total_from_equal; [exact typed_less_irreflexive | exact typed_less_transitive | exact typed_equivalent_equal]|].
  split; [exact typed_map_compares|].
  split; [apply total_from_equal; [exact integer_less_irreflexive | exact integer_less_transitive | exact integer_equivalent_equal]|].
  split; [exact natural_order_runs|].
  apply total_from_equal; [exact term_less_irreflexive | exact term_less_transitive | exact term_equivalent_equal].
Qed.
