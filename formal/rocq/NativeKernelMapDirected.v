(* The maps of the kernel, searched as the platform directs.

   NativeKernelMapSearch gives, for each map of the kernel, the premises
   NativeCxxSearch asks of an order: the comparison the interpreter runs
   computes a strict weak order, and the invariant of the rows keeps them
   sorted by it. NativeCxxDirected.wp_search asks the same. So a search that
   compares the key with the rows the platform names, in the order it names
   them, ends at the row where the interpreter's search along the rows ends,
   on every platform:
   - Work::terms, std::map<std::vector<Term>, Wide, FactorOrder>
     (arithmetic.cpp), whose comparison asks for storage;
   - the tables of a Builder, detail::OrderedTable<TypedTerm, _,
     TypedTermOrder> (linear.cpp), whose comparison asks for storage;
   - the tables from std::uint32_t, whose comparison has no effect.

   Relation to M7: these are the rules a proof about the kernel sources needs
   once the host searches a map this way (tools/formal/UNR.md, "Why the table
   needs another library map"). The host still searches along the rows, and
   no proof about the sources uses these rules yet. *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Sorted.
From CppL Require Import NativeOrderedTable.
From CppL Require Import Syntax Normalize NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxMaps NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelInterface NativeKernelPolynomials
  NativeKernelDescriptions NativeKernelComparison NativeKernelReader NativeKernelLinearState NativeKernelLinearValues
  NativeKernelStrictOrder.
From CppL Require Import NativeCxxSearch NativeCxxDirected NativeKernelMapSearch.
From CppL Require LinearCanonical.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* Work::terms: the slot of the key among the monomials. *)
Theorem factor_directed_search : forall refuse w l k (Q : state -> nat * bool -> Prop) E M n,
  below n M -> ordered l -> every (mono_fits w) l -> factors_fit k ->
  (forall n', n <= n' -> Q (State M n') (slot k l)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (search refuse (map_order (kernel refuse) (functors kernel_tables) (Some C_FactorOrder)) (enc_factors k)
        (map factor_row l)) Q E (State M n).
Proof.
  intros refuse w l k Q E M n B Ord F Fk HQ HE.
  apply (wp_search refuse (list term) enc_factors factors_fit flt factor_weak _ (map factor_row l) (map fst l) k Q E M n
           (factor_search_order refuse) B).
  - apply factor_rows_keys.
  - exact (factor_keys_fit w l F).
  - exact Fk.
  - exact (ordered_sorted l Ord).
  - intros n' L. rewrite seat_slot. exact (HQ n' L).
  - exact HE.
Qed.

(* The tables of a Builder. *)
Theorem typed_directed_search : forall refuse rs ks k (Q : state -> nat * bool -> Prop) E M n,
  below n M -> map fst rs = map enc_key ks -> StronglySorted key_lt ks -> every key_fits ks -> key_fits k ->
  (forall n', n <= n' -> Q (State M n') (seat (nat * bool * term)%type key_ltb k ks)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (search refuse (map_order (kernel refuse) (functors kernel_tables) (Some C_TypedTermOrder)) (enc_key k) rs)
    Q E (State M n).
Proof.
  intros refuse rs ks k Q E M n B Hm So F Fk HQ HE.
  apply (wp_search refuse (nat * bool * term)%type enc_key key_fits key_ltb typed_weak _ rs ks k Q E M n
           (typed_search_order refuse) B Hm).
  - apply every_forall. exact F.
  - exact Fk.
  - eapply sorted_by; [|exact So]. intros a b L. cbv beta. apply key_ltb_lt. exact L.
  - exact HQ.
  - exact HE.
Qed.

(* Tables from uint32: the terms of an Expression, the ranges of a Builder
   and the coefficients of a certificate. *)
Theorem index_directed_search : forall refuse R v (Q : state -> nat * bool -> Prop) E M n,
  below n M -> LinearCanonical.increasing R ->
  (forall n', n <= n' -> Q (State M n') (seat Z Z.ltb (Z.of_nat v) (index_keys R))) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (search refuse (map_order (kernel refuse) (functors kernel_tables) None) (V_index v)
        (NativeKernelLinearState.enc_terms R)) Q E (State M n).
Proof.
  intros refuse R v Q E M n B Inc HQ HE.
  apply (wp_search refuse Z (VInt (KU 32)) (fun _ => True) Z.ltb integer_weak _ (NativeKernelLinearState.enc_terms R)
           (index_keys R) (Z.of_nat v) Q E M n (integer_search_order refuse (KU 32)) B).
  - apply index_rows_keys.
  - apply index_keys_fit.
  - exact I.
  - exact (increasing_sorted R Inc).
  - exact HQ.
  - exact HE.
Qed.
