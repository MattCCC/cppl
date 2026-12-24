(* The maps of the kernel that a function of the program orders, searched as
   the platform directs.

   The host searches such a map by NativeCxxMachine.find_row: it issues the
   comparisons the platform names, each on the key of a row where it is in
   the map and on the caller's key where that is. NativeCxxDirected.wp_find_row
   gives the row such a search ends at when the comparison computes a strict
   weak order and the rows are sorted by it. Here that rule is stated for the
   two kinds of such maps the kernel has, with the comparison the kernel text
   declares for each:
   - Work::terms, std::map<std::vector<Term>, Wide, FactorOrder>
     (arithmetic.cpp), whose comparison asks for storage;
   - the tables of a Builder, detail::OrderedTable<TypedTerm, _,
     TypedTermOrder> (linear.cpp), whose comparison asks for storage.
   A search ends at the row where the search along the rows ends, with the
   store as it was, on every platform, and raises nothing but a failed
   allocation. The comparisons a library repeats once it has the storage of a
   new row end the same way.

   The tables from std::uint32_t are ordered by <, and the host searches them
   along the rows (NativeCxxMachine.position). A comparison of two integers
   has no effect and does not fail, so which of them a library issues shows in
   no run.

   Relation to M7: these are the rules by which the proofs about the kernel
   sources pass a member call of such a map (NativeKernelReader.find_factors,
   NativeKernelLinearValues.find_key): the host that runs the kernel text
   searches its maps this way (tools/formal/UNR.md, "Why the table needs
   another library map"). *)
From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Sorted.
From CppL Require Import Syntax Normalize NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxMachine
  NativeCxxSemantics NativeCxxLogic NativeCxxMaps NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  NativeKernelValues NativeKernelTrees NativeKernelLogic NativeKernelTypes NativeKernelInterface NativeKernelPolynomials
  NativeKernelDescriptions NativeKernelComparison NativeKernelReader NativeKernelLinearState NativeKernelLinearValues.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.

(* Work::terms: the slot of the key among the monomials. *)
Theorem factor_directed_search : forall refuse p key o kt wt w l k (Q : state -> nat * bool -> Prop) E M n,
  below n M -> fetch M p = Some (VMap o kt wt (map factor_row l)) -> gives M key (enc_factors k) ->
  ordered l -> every (mono_fits w) l -> factors_fit k ->
  (forall n', n <= n' -> Q (State M n') (slot k l)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (find_row refuse (map_compare (kernel refuse) (functors kernel_tables) C_FactorOrder) p key (List.length l))
    Q E (State M n).
Proof.
  intros refuse p key o kt wt w l k Q E M n B Fp G Ord F Fk HQ HE.
  eapply wp_find_row_factors;
    [apply factor_map_compare; vm_compute; reflexivity | exact B | exact Fp | exact G | exact Ord | exact F | exact Fk
    | reflexivity | exact HQ | exact HE].
Qed.
(* The comparisons after the storage of a new row, for a key it lacks. *)
Theorem factor_directed_again : forall refuse p key o kt wt w l k j (Q : state -> bounds -> Prop) E M n,
  below n M -> fetch M p = Some (VMap o kt wt (map factor_row l)) -> gives M key (enc_factors k) ->
  ordered l -> every (mono_fits w) l -> factors_fit k -> slot k l = (j, false) ->
  (forall n' b, n <= n' -> Q (State M n') b) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (again refuse (List.length l) (ask_row (map_compare (kernel refuse) (functors kernel_tables) C_FactorOrder) p key)
        (Bounds j j j j)) Q E (State M n).
Proof.
  intros refuse p key o kt wt w l k j Q E M n B Fp G Ord F Fk Ej HQ HE.
  eapply wp_again_factors;
    [apply factor_map_compare; vm_compute; reflexivity | exact B | exact Fp | exact G | exact Ord | exact F | exact Fk
    | exact Ej | reflexivity | exact HQ | exact HE].
Qed.

(* The tables of a Builder: the number of the keys below the key, and whether
   the key is among them. *)
Theorem typed_directed_search : forall refuse p key o kt wt rows ks k (Q : state -> nat * bool -> Prop) E M n,
  below n M -> fetch M p = Some (VMap o kt wt rows) -> gives M key (enc_key k) ->
  map fst rows = map enc_key ks -> StronglySorted key_lt ks -> every key_fits ks -> key_fits k ->
  (forall n', n <= n' -> Q (State M n') (keys_below k ks, key_in k ks)) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (find_row refuse (map_compare (kernel refuse) (functors kernel_tables) C_TypedTermOrder) p key (List.length rows))
    Q E (State M n).
Proof.
  intros refuse p key o kt wt rows ks k Q E M n B Fp G Hm So F Fk HQ HE.
  eapply wp_find_row_keys;
    [apply (typed_map_compare (compare_refines_proof describe_type_spec)); vm_compute; reflexivity | exact B | exact Fp | exact G | exact Hm
    | exact So | exact F | exact Fk | reflexivity | exact HQ | exact HE].
Qed.
Theorem typed_directed_again : forall refuse p key o kt wt rows ks k (Q : state -> bounds -> Prop) E M n,
  below n M -> fetch M p = Some (VMap o kt wt rows) -> gives M key (enc_key k) ->
  map fst rows = map enc_key ks -> StronglySorted key_lt ks -> every key_fits ks -> key_fits k ->
  key_in k ks = false ->
  (forall n' b, n <= n' -> Q (State M n') b) ->
  (forall n' x, n <= n' -> only_allocation x -> E (State M n') x) ->
  wp (again refuse (List.length rows) (ask_row (map_compare (kernel refuse) (functors kernel_tables) C_TypedTermOrder) p key)
        (Bounds (keys_below k ks) (keys_below k ks) (keys_below k ks) (keys_below k ks))) Q E (State M n).
Proof.
  intros refuse p key o kt wt rows ks k Q E M n B Fp G Hm So F Fk Miss HQ HE.
  eapply wp_again_keys;
    [apply (typed_map_compare (compare_refines_proof describe_type_spec)); vm_compute; reflexivity | exact B | exact Fp | exact G | exact Hm
    | exact So | exact F | exact Fk | exact Miss | reflexivity | exact HQ | exact HE].
Qed.
