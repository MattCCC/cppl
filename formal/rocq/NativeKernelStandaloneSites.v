From Stdlib Require Import String List Bool Arith ZArith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxOperands NativeCxxLogic NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxReadOrder
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxEquations NativeCxxSimpleCalls NativeKernelProgram
  NativeKernelEntryOrder NativeKernelCallSites NativeCxxSingleAction NativeCxxSparseOrder
  NativeKernelSparseCalls Syntax NativeKernelObjects NativeKernelEncoding NativeKernelLogic
  NativeKernelFloatFactTerms NativeKernelIntFactTerms NativeKernelVariableOrder NativeKernelFactOrder NativeCxxSparseFailure
  NativeKernelFieldOrder NativeCxxMoveNames NativeCxxMoveOrder NativeKernelMoveOrder NativeKernelReturnOrder
  NativeKernelVariableClock NativeCxxTimedArguments NativeKernelVariableTiming NativeKernelCompletedOrder NativeKernelDepth
  NativeCxxFrames NativeKernelBoxes NativeKernelObserverTruth NativeKernelObserverBox NativeKernelObserverPlaces NativeKernelObserverOrder NativeKernelCallCoverage
  NativeKernelArithmeticReads NativeKernelGuardReads NativeKernelInterface NativeKernelGuardOrder NativeKernelOrderScope NativeKernelTraversalSites NativeKernelTableSites
  NativeKernelLiteralOrder NativeKernelDivisionOrder NativeKernelNaturalOrder NativeKernelRoundOrder
  NativeKernelListOrder NativeKernelMemberOrder NativeKernelPredicateOrder NativeKernelIndexedSites
  NativeKernelOrderedConversion NativeKernelUnboundedOrder NativeKernelPropositions NativeKernelRangePredicate.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

(* Classify each occurrence once, using the resolved caller and callee.
   These counts relate the local order lemmas to the captured bodies.
   They make no claim that every occurrence executes on every input. *)
Definition local_bodies :=
  [literal_fold; op_at "divide"; op_at "remainder"; guard_id; round_id;
   arith_id "compare_lists"; arith_id "representability"; proposition_function "predicate" 0;
   builder_id "Builder::bound"; builder_id "Builder::outside";
   builder_id "Builder::unbounded"; builder_id "Builder::define_conversion"].

(* These proofs start at a represented vector in the caller's store.
   Keep the results separate from the function entry contracts. *)
Definition indexed_bodies :=
  [arith_id "normalize_primitive"; context_function "type_of_impl" 0;
   float_term_function "normalize_float_primitive" 0].

Definition standalone_sites :=
  flat_map (fun fn =>
    if existsb (String.eqb (fn_file (snd fn)))
         ["kernel/src/int_facts.cpp"; "kernel/src/float_facts.cpp"; "kernel/src/substitution.cpp"]
       || existsb (Pos.eqb (fst fn)) premise_constructors then []
    else map (fun p => (fst fn, p))
      (filter (fun p => negb (calling (check_function "check_under" 0) p)) (effect_calls (snd fn))))
    relevant_functions.

Definition from_local_body (p : positive * site) :=
  existsb (Pos.eqb (fst p)) local_bodies.

Definition independent_sites := filter from_local_body standalone_sites.
Definition other_sites := filter (fun p => negb (from_local_body p)) standalone_sites.
Definition from_indexed_body (p : positive * site) :=
  existsb (Pos.eqb (fst p)) indexed_bodies.
Definition indexed_sites := filter from_indexed_body other_sites.
Definition further_sites := filter (fun p => negb (from_indexed_body p)) other_sites.

Lemma classify_occurrences : forall (test : positive * site -> bool) xs,
  Permutation xs (filter test xs ++ filter (fun p => negb (test p)) xs).
Proof.
  intros test xs. induction xs as [|p ps IH]; [constructor|].
  cbn [filter]. destruct (test p); cbn [negb app].
  - now constructor.
  - eapply Permutation_trans; [apply perm_skip; exact IH|apply Permutation_middle].
Qed.

Lemma classify_twice : forall (a b : positive * site -> bool) xs,
  let remaining := filter (fun p => negb (a p)) xs in
  Permutation xs (filter a xs ++ filter b remaining ++ filter (fun p => negb (b p)) remaining).
Proof.
  intros a b xs remaining.
  eapply Permutation_trans; [exact (classify_occurrences a xs)|].
  apply Permutation_app_head. exact (classify_occurrences b remaining).
Qed.

Lemma standalone_partition :
  Permutation standalone_sites (independent_sites ++ indexed_sites ++ further_sites).
Proof. exact (classify_twice from_local_body from_indexed_body standalone_sites). Qed.

Definition occurrence_counts ids xs :=
  map (fun i => length (filter (fun p : positive * site => Pos.eqb (fst p) i) xs)) ids.

Example independent_inventory :
  (length standalone_sites, length independent_sites, occurrence_counts local_bodies independent_sites) =
    (39, 25, [9;1;1;2;1;1;1;3;1;1;1;3]).
Proof. vm_compute. reflexivity. Qed.

Example indexed_inventory :
  (length indexed_sites, occurrence_counts indexed_bodies indexed_sites) = (10, [4;5;1]).
Proof. vm_compute. reflexivity. Qed.

Example further_inventory :
  (length further_sites,
   occurrence_counts [check_function "check_under" 0] further_sites) =
    (4, [4]).
Proof. vm_compute. reflexivity. Qed.
(* Count each direct site in the three bodies reached by the new
   branch selection. Direct two-argument predicate calls occur both in
   check_under and in the two functions that build induction ranges. *)
Definition branch_bodies :=
  [check_function "check_under" 0; guard_id; proposition_function "predicate" 0].

Definition in_branch_body (p : positive * site) :=
  existsb (Pos.eqb (fst p)) branch_bodies.

Definition branch_occurrences := filter in_branch_body standalone_sites.
Definition outside_branches := filter (fun p => negb (in_branch_body p)) standalone_sites.

Lemma branch_partition :
  Permutation standalone_sites (branch_occurrences ++ outside_branches).
Proof. apply classify_occurrences. Qed.

Example branch_inventory :
  (length branch_occurrences, occurrence_counts branch_bodies branch_occurrences,
   length outside_branches, length (filter from_local_body outside_branches),
   length (filter from_indexed_body outside_branches)) = (9, [4;2;3], 30, 20, 10).
Proof. vm_compute. reflexivity. Qed.

Definition predicate_sites :=
  flat_map (fun fn =>
    map (fun p => (fst fn, p))
      (filter (calling (proposition_function "predicate" 0)) (body_sites (snd fn))))
    kernel_functions.

Example predicate_callers :
  (length predicate_sites,
   occurrence_counts [check_function "check_under" 0; natural_id;
     goal_function "induction_step" 0] predicate_sites) = (4, [2;1;1]).
Proof. vm_compute. reflexivity. Qed.

(* The five indexed calls in the recursive typing implementation
   are reached from several clients. Count those clients separately
   so a selection in check_under cannot stand for a Builder call. *)
Definition type_query_sites :=
  flat_map (fun fn =>
    map (fun p => (fst fn, p))
      (filter (calling (context_function "type_of" 0)) (body_sites (snd fn))))
    kernel_functions.

Example type_query_callers :
  (length type_query_sites, occurrence_counts
    [check_function "check_under" 0; check_function "validate_proposition" 0;
     builder_id "Builder::define_conversion"; linear_function "admit_arithmetic_equality" 0]
    type_query_sites) = (7, [3;1;1;2]).
Proof. vm_compute. reflexivity. Qed.

Definition with_typing := context_function "type_of_impl" 0 :: branch_bodies.

Lemma partition_with_typing :
  let reached := fun p : positive * site => existsb (Pos.eqb (fst p)) with_typing in
  Permutation standalone_sites
    (filter reached standalone_sites ++ filter (fun p => negb (reached p)) standalone_sites).
Proof. apply classify_occurrences. Qed.

Example sites_with_typing :
  let reached := fun p : positive * site => existsb (Pos.eqb (fst p)) with_typing in
  let rest := filter (fun p => negb (reached p)) standalone_sites in
  (length (filter reached standalone_sites), occurrence_counts with_typing standalone_sites,
   length rest, length (filter from_local_body rest), length (filter from_indexed_body rest)) =
    (14, [5;4;2;3], 25, 20, 5).
Proof. vm_compute. reflexivity. Qed.
