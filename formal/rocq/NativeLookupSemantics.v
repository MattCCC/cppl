(* Syntax-directed operational semantics for the read-only range-for fragment
   of Context::lookup. The parser constructs the condition and return command
   independently. It is not a whole-function source-identity dispatch.

   The semantics uses the existing vector representation, not a model of
   libstdc++/libc++'s binary layout. The iterator is a position in an unchanged
   represented vector, and &definition produces a stamped reference. No
   compiler correctness, arbitrary C++ syntax or allocator theorem is claimed. *)
From Stdlib Require Import List String Bool Arith Lia.
From CppL Require Import EvidenceReplay NativeContextAdmission NativeBoundedContext
  NativeExecution NativeContainers.
Import ListNotations.
Local Open Scope nat_scope.

Inductive lookup_condition := CompareEqual | CompareNotEqual.
Inductive lookup_return := ReturnAddress | ReturnNull.
Record lookup_program := LookupProgram {
  lookup_test : lookup_condition;
  lookup_on_match : lookup_return
}.
Definition native_lookup_program := LookupProgram CompareEqual ReturnAddress.

(* Restricted grammar for a const-reference range-for, a conditional early
   return inside its body, and a final null return. Each command is parsed
   separately. Unknown syntax fails closed; the address of the loop variable
   cannot be returned outside its scope. *)
Local Open Scope string_scope.
Definition parse_lookup_condition (s : string) : option lookup_condition :=
  if String.eqb s "        if (definition.id == id) {" then Some CompareEqual
  else if String.eqb s "        if (definition.id != id) {" then Some CompareNotEqual
  else None.
Definition parse_lookup_return (s : string) : option lookup_return :=
  if String.eqb s "            return &definition;" then Some ReturnAddress
  else if String.eqb s "            return nullptr;" then Some ReturnNull
  else None.
Definition parse_lookup (src : list string) : option lookup_program :=
  match src with
  | [header; loop; condition; result; close_if; close_loop; tail; close_fn] =>
      if String.eqb header "const Definition* Context::lookup(DefId id) const noexcept {" &&
         String.eqb loop "    for (const Definition& definition : definitions_) {" &&
         String.eqb close_if "        }" && String.eqb close_loop "    }" &&
         String.eqb tail "    return nullptr;" && String.eqb close_fn "}" then
        match parse_lookup_condition condition, parse_lookup_return result with
        | Some c, Some r => Some (LookupProgram c r)
        | _, _ => None end
      else None
  | _ => None end.
Close Scope string_scope.

Definition condition_value c (id : nat) (row : replay_definition) : bool :=
  match c with CompareEqual => Nat.eqb id (definition_id row)
  | CompareNotEqual => negb (Nat.eqb id (definition_id row)) end.
Definition return_value cmd (r : vector_reference) : option vector_reference :=
  match cmd with ReturnAddress => Some r | ReturnNull => None end.

(* A finite source execution, expressed without a fuel parameter. These
   rules are independent of replay_lookup, admission_rank and the checker.
   The range is read-only throughout the call. *)
Inductive lookup_returns (p : lookup_program) (v : context_vector) (id : nat)
    : nat -> option vector_reference -> Prop :=
| LookupEnd : forall i,
    i = vector_size v -> lookup_returns p v id i None
| LookupMatch : forall i r row,
    vector_borrow v i = Some r -> vector_read_reference r v = Returned v row ->
    condition_value (lookup_test p) id row = true ->
    lookup_returns p v id i (return_value (lookup_on_match p) r)
| LookupAdvance : forall i r row result,
    vector_borrow v i = Some r -> vector_read_reference r v = Returned v row ->
    condition_value (lookup_test p) id row = false ->
    lookup_returns p v id (S i) result -> lookup_returns p v id i result.

(* The executor includes the end test, dereference, branch, early return and
   increment separately. A broken iterator is UB, not a null return. Fuel
   exhaustion is None and is not an outcome of the C++ fragment. *)
Fixpoint run_lookup (p : lookup_program) (v : context_vector) (id fuel i : nat)
    {struct fuel} : option (outcome context_vector (option vector_reference)) :=
  match fuel with
  | O => None
  | S k =>
      if Nat.eqb i (vector_size v) then Some (Returned v None)
      else match vector_borrow v i with
      | None => Some Undefined
      | Some r => match vector_read_reference r v with
        | Returned after row =>
            if condition_value (lookup_test p) id row then
              Some (Returned after (return_value (lookup_on_match p) r))
            else run_lookup p after id k (S i)
        | Raised _ _ => Some Terminated (* noexcept *)
        | Undefined => Some Undefined
        | Terminated => Some Terminated end
      end
  end.
Definition execute_lookup src v id :=
  match parse_lookup src with
  | Some p => run_lookup p v id (S (vector_size v)) 0
  | None => None end.

Lemma lookup_borrow_in_bounds : forall (v : context_vector) i r,
  vector_borrow v i = Some r -> i < vector_size v.
Proof.
  intros v i r E. unfold vector_borrow in E.
  destruct (nth_error (vector_entries v) i) as [[stamp row]|] eqn:N; [|discriminate].
  unfold vector_size. apply nth_error_Some. rewrite N. discriminate.
Qed.
Lemma lookup_borrow_reads : forall (v : context_vector) i r,
  vector_borrow v i = Some r -> exists row, vector_read_reference r v = Returned v row.
Proof.
  intros v i r B. unfold vector_borrow in B.
  destruct (nth_error (vector_entries v) i) as [[stamp row]|] eqn:N; [|discriminate].
  exists row. eapply borrowed_vector_reference_reads; [|exact N].
  unfold vector_borrow. rewrite N. exact B.
Qed.
Lemma lookup_in_bounds_borrows : forall (v : context_vector) i,
  i < vector_size v -> exists r row,
  vector_borrow v i = Some r /\ vector_read_reference r v = Returned v row.
Proof.
  intros v i B. unfold vector_size in B.
  assert (N : nth_error (vector_entries v) i <> None) by (apply nth_error_Some; exact B).
  destruct (nth_error (vector_entries v) i) as [[stamp row]|] eqn:E; [|contradiction].
  unfold vector_borrow. rewrite E. eexists. exists row. split; [reflexivity|].
  eapply borrowed_vector_reference_reads; [|exact E]. unfold vector_borrow. rewrite E. reflexivity.
Qed.

(* Every finite derivation is executable when the fuel covers the remaining
   iterator range. Conversely a normal execution derives the source rules.
   These facts quantify over all vectors, not just admitted definition IDs. *)
Theorem lookup_returns_run : forall p v id i result,
  lookup_returns p v id i result -> forall fuel,
  vector_size v - i < fuel ->
  run_lookup p v id fuel i = Some (Returned v result).
Proof.
  intros p v id i result H. induction H as
    [i End|i r row B R C|i r row result B R C Step IH]; intros [|k] F; try lia.
  - cbn [run_lookup]. rewrite End, Nat.eqb_refl. reflexivity.
  - pose proof (lookup_borrow_in_bounds v i r B) as I.
    assert (E : Nat.eqb i (vector_size v) = false) by (apply Nat.eqb_neq; lia).
    cbn [run_lookup]. rewrite E, B, R, C. reflexivity.
  - pose proof (lookup_borrow_in_bounds v i r B) as I.
    assert (E : Nat.eqb i (vector_size v) = false) by (apply Nat.eqb_neq; lia).
    cbn [run_lookup]. rewrite E, B, R, C. apply IH. lia.
Qed.
Theorem run_lookup_returns : forall fuel p v id i after result,
  run_lookup p v id fuel i = Some (Returned after result) ->
  after = v /\ lookup_returns p v id i result.
Proof.
  induction fuel as [|k IH]; intros p v id i after result E; cbn [run_lookup] in E; [discriminate|].
  destruct (Nat.eqb i (vector_size v)) eqn:B.
  - apply Nat.eqb_eq in B. inversion E; subst. split; [reflexivity|now constructor].
  - destruct (vector_borrow v i) as [r|] eqn:D; [|discriminate].
    destruct (lookup_borrow_reads v i r D) as [row R]. rewrite R in E.
    destruct (condition_value (lookup_test p) id row) eqn:C.
    + inversion E; subst. split; [reflexivity|eapply LookupMatch; eauto].
    + destruct (IH p v id (S i) after result E) as [A H]. split; [exact A|eapply LookupAdvance; eauto].
Qed.
Theorem lookup_total_from : forall fuel p v id i,
  i <= vector_size v -> vector_size v - i < fuel ->
  exists result, run_lookup p v id fuel i = Some (Returned v result) /\
                 lookup_returns p v id i result.
Proof.
  induction fuel as [|k IH]; intros p v id i B F; [lia|].
  cbn [run_lookup]. destruct (Nat.eqb i (vector_size v)) eqn:E.
  - apply Nat.eqb_eq in E. exists None. split; [reflexivity|now constructor].
  - apply Nat.eqb_neq in E. assert (L : i < vector_size v) by lia.
    destruct (lookup_in_bounds_borrows v i L) as [r [row [D R]]]. rewrite D, R.
    destruct (condition_value (lookup_test p) id row) eqn:C.
    + eexists. split; [reflexivity|eapply LookupMatch; eauto].
    + destruct (IH p v id (S i) ltac:(lia) ltac:(lia)) as [result [Run Trace]].
      exists result. split; [exact Run|eapply LookupAdvance; eauto].
Qed.
Theorem lookup_returns_deterministic : forall p v id i a b,
  lookup_returns p v id i a -> lookup_returns p v id i b -> a = b.
Proof.
  intros p v id i a b A B.
  pose proof (lookup_returns_run p v id i a A (S (vector_size v)) ltac:(lia)) as X.
  pose proof (lookup_returns_run p v id i b B (S (vector_size v)) ltac:(lia)) as Y.
  rewrite X in Y. congruence.
Qed.
Theorem parsed_lookup_total : forall src p v id,
  parse_lookup src = Some p ->
  exists result, execute_lookup src v id = Some (Returned v result) /\
                 lookup_returns p v id 0 result.
Proof.
  intros src p v id E. unfold execute_lookup. rewrite E.
  apply lookup_total_from; lia.
Qed.

(* Connect the operational iterator to the reference list lookup. The rank
   of a matching entry is its first position; a miss has rank equal to the
   length of the range. No uniqueness or numeric ID ordering is needed. *)
Lemma borrow_entry_value : forall (v : context_vector) i r row,
  vector_borrow v i = Some r -> vector_read_reference r v = Returned v row ->
  nth_error (vector_values v) i = Some row.
Proof.
  intros v i r row B R. unfold vector_borrow in B.
  destruct (nth_error (vector_entries v) i) as [[stamp x]|] eqn:N; [|discriminate].
  assert (K : vector_borrow v i = Some r) by (unfold vector_borrow; rewrite N; exact B).
  pose proof (borrowed_vector_reference_reads _ v i r stamp x K N) as V.
  rewrite V in R. inversion R; subst x. unfold vector_values. rewrite nth_error_map, N. reflexivity.
Qed.
Lemma suffix_at_entry : forall (A : Type) (xs : list A) i x,
  nth_error xs i = Some x -> skipn i xs = x :: skipn (S i) xs.
Proof.
  intros A xs. induction xs as [|a xs IH]; intros [|i] x N; simpl in N; try discriminate.
  - inversion N; reflexivity.
  - simpl. now apply IH.
Qed.
Lemma skipn_at_end : forall (A : Type) (xs : list A), skipn (List.length xs) xs = [].
Proof. intros A xs; induction xs; simpl; auto. Qed.
Lemma context_value_count : forall (v : context_vector), List.length (vector_values v) = vector_size v.
Proof. intros v. unfold vector_values, vector_size. apply length_map. Qed.
Lemma rank_from_matching : forall v id i row,
  nth_error (vector_values v) i = Some row -> Nat.eqb id (definition_id row) = true ->
  admission_rank (skipn i (vector_values v)) id = 0.
Proof.
  intros v id i row N C. rewrite (suffix_at_entry _ _ _ _ N).
  cbn [admission_rank]. now rewrite C.
Qed.
Lemma rank_from_advance : forall v id i row,
  nth_error (vector_values v) i = Some row -> Nat.eqb id (definition_id row) = false ->
  admission_rank (skipn i (vector_values v)) id = S (admission_rank (skipn (S i) (vector_values v)) id).
Proof.
  intros v id i row N C. rewrite (suffix_at_entry _ _ _ _ N).
  cbn [admission_rank]. now rewrite C.
Qed.
Lemma borrow_at_end : forall (v : context_vector), vector_borrow v (vector_size v) = None.
Proof. intros v. unfold vector_borrow, vector_size.
  assert (N : nth_error (vector_entries v) (List.length (vector_entries v)) = None)
    by (apply nth_error_None; lia). now rewrite N. Qed.

Theorem native_lookup_trace_refines : forall v id i result,
  lookup_returns native_lookup_program v id i result ->
  result = vector_borrow v (i + admission_rank (skipn i (vector_values v)) id).
Proof.
  intros v id i result H. induction H as
    [i End|i r row B R C|i r row result B R C Step IH].
  - subst i. assert (E : skipn (vector_size v) (vector_values v) = [])
      by (rewrite <- context_value_count; apply skipn_at_end).
    rewrite E. cbn [admission_rank]. rewrite Nat.add_0_r.
    symmetry. apply borrow_at_end.
  - cbn [native_lookup_program lookup_test condition_value lookup_on_match return_value] in C |- *.
    rewrite (rank_from_matching v id i row (borrow_entry_value v i r row B R) C), Nat.add_0_r. symmetry. exact B.
  - cbn [native_lookup_program lookup_test condition_value] in C.
    rewrite (rank_from_advance v id i row (borrow_entry_value v i r row B R) C).
    replace (i + S (admission_rank (skipn (S i) (vector_values v)) id)) with
      (S i + admission_rank (skipn (S i) (vector_values v)) id) by lia.
    exact IH.
Qed.
Theorem parsed_native_lookup_refines : forall src v id result,
  parse_lookup src = Some native_lookup_program ->
  lookup_returns native_lookup_program v id 0 result ->
  result = vector_context_lookup v id.
Proof.
  intros src v id result _ T. apply native_lookup_trace_refines in T. exact T.
Qed.
Theorem parsed_native_lookup_exact : forall src v id,
  parse_lookup src = Some native_lookup_program ->
  execute_lookup src v id = Some (Returned v (vector_context_lookup v id)).
Proof.
  intros src v id E. destruct (parsed_lookup_total src _ v id E) as [result [Run T]].
  rewrite (parsed_native_lookup_refines src v id result E T) in Run. exact Run.
Qed.
Theorem parsed_native_lookup_hit : forall src v id row,
  parse_lookup src = Some native_lookup_program -> replay_lookup (vector_values v) id = Some row ->
  exists r, execute_lookup src v id = Some (Returned v (Some r)) /\
            vector_read_reference r v = Returned v row.
Proof.
  intros src v id row Parse E. destruct (vector_context_lookup_exact v id row E) as [r [B R]].
  exists r. split; [rewrite (parsed_native_lookup_exact src v id Parse), B; reflexivity|exact R].
Qed.
Theorem parsed_native_lookup_miss : forall src v id,
  parse_lookup src = Some native_lookup_program -> replay_lookup (vector_values v) id = None ->
  execute_lookup src v id = Some (Returned v None).
Proof.
  intros src v id Parse E. rewrite (parsed_native_lookup_exact src v id Parse).
  now rewrite (vector_context_lookup_absent v id E).
Qed.
Theorem parsed_native_lookup_no_ub : forall src v id,
  parse_lookup src = Some native_lookup_program ->
  execute_lookup src v id <> Some Undefined /\ execute_lookup src v id <> Some Terminated /\
  (forall after ex, execute_lookup src v id <> Some (Raised after ex)) /\ execute_lookup src v id <> None.
Proof. intros src v id P. rewrite (parsed_native_lookup_exact src v id P). repeat split; intros; discriminate. Qed.
