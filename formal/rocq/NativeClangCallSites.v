(* Direct free-function calls in the scalar source candidate. Resolve canonical
   declaration identities across complete function snapshots, check every
   argument and reuse the structured CFG lowerer and scalar call machine.
   Function identities are opaque strings from the frontend; equivalence of
   these identities to C++ declarations is a source-interface obligation. *)
From Stdlib Require Import List String Bool Arith Lia.
From CppL Require Import NativeClangFragment NativeClangInventory NativeClangExpressions
  NativeArithmeticExecution NativeScalarCallExecution NativeScalarControlLowering
  NativeClangFunction NativeClangEffects NativeExecution.
Import ListNotations ClangFragmentRefinement ClangExpressionLowering ArithmeticExecution
  ScalarCallExecution ScalarControlLowering.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Module ClangCallSites.
Record direct_call := DirectCall {
  callee_symbol : string;
  designator : nat;
  argument_nodes : list nat
}.
Definition calls := list (option direct_call).
Definition call_at (cs : calls) id :=
  match nth_error cs id with Some c => c | None => None end.
Record function_source := FunctionSource {
  source_symbol : string;
  source_nodes : snapshot;
  source_annotations : annotations;
  source_calls : calls;
  source_root : nat;
  source_signature : ClangFunction.function_signature;
  source_noexcept : bool
}.
Fixpoint resolve_from (symbols : list string) (symbol : string) (base : nat) : option nat :=
  match symbols with
  | [] => None
  | head::tail => if String.eqb symbol head then Some base else resolve_from tail symbol (S base)
  end.
Definition resolve symbols symbol := resolve_from symbols symbol 0.
Fixpoint distinct_symbols (symbols : list string) : bool :=
  match symbols with
  | [] => true
  | x::xs => negb (String.eqb x EmptyString) &&
      negb (existsb (String.eqb x) xs) && distinct_symbols xs
  end.
Lemma resolve_from_exact : forall symbols symbol base fid,
  resolve_from symbols symbol base = Some fid ->
  exists i, fid = base + i /\ nth_error symbols i = Some symbol.
Proof.
  induction symbols as [|h xs IH]; intros symbol base fid E; cbn [resolve_from] in E; [discriminate|].
  destruct (String.eqb symbol h) eqn:S0.
  - apply String.eqb_eq in S0. inversion E; subst. exists 0. simpl. split; [lia|reflexivity].
  - destruct (IH symbol (S base) fid E) as [i [F N]]. exists (S i). simpl. split; [lia|exact N].
Qed.
Theorem resolve_exact : forall symbols symbol fid,
  resolve symbols symbol = Some fid -> nth_error symbols fid = Some symbol.
Proof.
  intros symbols symbol fid E. unfold resolve in E.
  destruct (resolve_from_exact _ _ _ _ E) as [i [F N]]. simpl in F. now subst fid.
Qed.
Theorem distinct_symbols_nodup : forall symbols, distinct_symbols symbols = true -> NoDup symbols.
Proof.
  induction symbols as [|x xs IH]; intro E; [constructor|].
  cbn [distinct_symbols] in E. apply andb_true_iff in E as [E T].
  apply andb_true_iff in E as [_ N]. apply negb_true_iff in N.
  constructor; [|now apply IH]. intro I.
  assert (B : existsb (String.eqb x) xs = true).
  { apply existsb_exists. exists x. split; [exact I|apply String.eqb_refl]. }
  congruence.
Qed.
Theorem resolve_unique : forall symbols symbol fid other,
  distinct_symbols symbols = true -> resolve symbols symbol = Some fid ->
  nth_error symbols other = Some symbol -> fid = other.
Proof.
  intros symbols symbol fid other D R N. apply resolve_exact in R.
  apply distinct_symbols_nodup in D.
  assert (U : forall (xs : list string) x i j,
    NoDup xs -> nth_error xs i = Some x -> nth_error xs j = Some x -> i = j).
  { induction xs as [|h xs IH]; intros x [|i] [|j] ND I J; simpl in *; try discriminate; try reflexivity.
    - inversion ND as [|? ? NotIn Tail]; subst. inversion I; subst. exfalso. apply NotIn. eapply nth_error_In; eauto.
    - inversion ND as [|? ? NotIn Tail]; subst. inversion J; subst. exfalso. apply NotIn. eapply nth_error_In; eauto.
    - f_equal. eapply IH; [inversion ND; eauto|exact I|exact J]. }
  eapply U; eauto.
Qed.
Fixpoint lower_arguments (expr : nat -> option expression) (ids : list nat) : option (list expression) :=
  match ids with
  | [] => Some []
  | i::rest => match expr i, lower_arguments expr rest with
      | Some e, Some es => Some (e::es) | _,_ => None end
  end.
Theorem lower_arguments_exact : forall expr ids es,
  lower_arguments expr ids = Some es -> Forall2 (fun id e => expr id = Some e) ids es.
Proof.
  intros expr ids. induction ids as [|i ids IH]; intros es E; cbn [lower_arguments] in E.
  - inversion E; constructor.
  - destruct (expr i) as [e|] eqn:F; [|discriminate].
    destruct (lower_arguments expr ids) as [rest|] eqn:R; [|discriminate].
    inversion E; subst. constructor; [exact F|now apply IH].
Qed.
Definition call_shape (nodes : snapshot) id (site : direct_call) : bool :=
  match get_node nodes id with
  | Some (mk_node CExpression cs) =>
      if list_eq_dec Nat.eq_dec cs (designator site :: argument_nodes site)
      then expression_at nodes (designator site) else false
  | _ => false end.
Theorem call_shape_exact : forall nodes id site,
  call_shape nodes id site = true ->
  get_node nodes id = Some (mk_node CExpression (designator site :: argument_nodes site)) /\
  expression_at nodes (designator site) = true.
Proof.
  intros nodes id site E. unfold call_shape in E.
  destruct (get_node nodes id) as [[tag cs]|] eqn:N; [|discriminate].
  destruct tag; try discriminate.
  destruct (list_eq_dec Nat.eq_dec cs (designator site :: argument_nodes site)) as [S0|S0]; [|discriminate].
  subst cs. auto.
Qed.
Definition source_parameters src := map ClangFunction.parameter_type
  (ClangFunction.parameters (source_signature src)).
Definition source_result src := ClangFunction.result_type (source_signature src).
(* Keep declaration identities in the extracted AST. The same checked
   signature binds them to dense call-machine slots; no second extraction
   of local identities is needed. *)
Fixpoint parameter_slot_from (ps : list ClangFunction.parameter_decl) (id : nat)
    (t : integer_type) (base : nat) : option nat :=
  match ps with
  | [] => None
  | p::rest => if Nat.eqb id (ClangFunction.parameter_id p) then
      if same_type t (ClangFunction.parameter_type p) then Some base else None
    else parameter_slot_from rest id t (S base)
  end.
Lemma parameter_slot_from_exact : forall ps id t base slot,
  parameter_slot_from ps id t base = Some slot ->
  exists i p, slot = base + i /\ nth_error ps i = Some p /\
    ClangFunction.parameter_id p = id /\ ClangFunction.parameter_type p = t.
Proof.
  induction ps as [|p ps IH]; intros id t base slot E; cbn [parameter_slot_from] in E; [discriminate|].
  destruct (Nat.eqb id (ClangFunction.parameter_id p)) eqn:Id.
  - destruct (same_type t (ClangFunction.parameter_type p)) eqn:Ty; [|discriminate].
    apply Nat.eqb_eq in Id. apply same_type_exact in Ty. inversion E; subst slot.
    exists 0,p. simpl. repeat split; try lia; try reflexivity; congruence.
  - destruct (IH id t (S base) slot E) as [i [q [S0 [N [I T]]]]].
    exists (S i),q. simpl. repeat split; try assumption; lia.
Qed.
Definition dense_annotation (sig : ClangFunction.function_signature) (a : option annotation) :=
  match a with
  | Some (ALocal t id) => option_map (ALocal t) (parameter_slot_from (ClangFunction.parameters sig) id t 0)
  | _ => a end.
Definition dense_annotations sig ann := map (dense_annotation sig) ann.
Theorem dense_annotations_length : forall sig ann,
  List.length (dense_annotations sig ann) = List.length ann.
Proof. intros. apply length_map. Qed.
Theorem dense_local_exact : forall sig t id slot,
  dense_annotation sig (Some (ALocal t id)) = Some (ALocal t slot) ->
  exists p, nth_error (ClangFunction.parameters sig) slot = Some p /\
    ClangFunction.parameter_id p = id /\ ClangFunction.parameter_type p = t.
Proof.
  intros sig t id slot E. cbn [dense_annotation] in E.
  destruct (parameter_slot_from (ClangFunction.parameters sig) id t 0) as [i|] eqn:N; [|discriminate].
  inversion E; subst i. destruct (parameter_slot_from_exact _ _ _ _ _ N) as [j [p [S0 H]]].
  simpl in S0. subst slot. exists p. exact H.
Qed.
Definition scalar_annotations src := dense_annotations (source_signature src) (source_annotations src).
Definition expression_of src := candidate (source_nodes src) (scalar_annotations src).
Definition temp_slot src := List.length (source_parameters src).
Definition invoke_candidate symbols src id site next : option instruction :=
  if call_shape (source_nodes src) id site then
    (* An expression cannot be accepted under both an effectful and a pure
       annotation. Only pure, separately validated call arguments enter here. *)
    match annotation_at (source_annotations src) id with
    | Some _ => None
    | None => match resolve symbols (callee_symbol site), lower_arguments (expression_of src) (argument_nodes site) with
        | Some fid, Some args => Some (Invoke fid args (temp_slot src) next None)
        | _,_ => None end end
  else None.
Theorem invoke_candidate_exact : forall symbols src id site next ins,
  invoke_candidate symbols src id site next = Some ins ->
  exists fid args, ins = Invoke fid args (temp_slot src) next None /\
    nth_error symbols fid = Some (callee_symbol site) /\
    annotation_at (source_annotations src) id = None /\
    call_shape (source_nodes src) id site = true /\
    Forall2 (fun i e => expression_of src i = Some e) (argument_nodes site) args.
Proof.
  intros symbols src id site next ins E. unfold invoke_candidate in E.
  destruct (call_shape (source_nodes src) id site) eqn:Shape; [|discriminate].
  destruct (annotation_at (source_annotations src) id) eqn:A; [discriminate|].
  destruct (resolve symbols (callee_symbol site)) as [fid|] eqn:F; [|discriminate].
  destruct (lower_arguments (expression_of src) (argument_nodes site)) as [args|] eqn:L; [|discriminate].
  inversion E; subst. exists fid,args. repeat split; try reflexivity; try assumption.
  - now apply resolve_exact in F.
  - now apply lower_arguments_exact in L.
Qed.
Definition lower_action symbols src id next :=
  match call_at (source_calls src) id with
  | Some site => invoke_candidate symbols src id site next
  | None => match ClangEffects.lower_action (source_nodes src) (scalar_annotations src) id with
      | Some (ClangEffects.Discard e) => Some (Evaluate e next)
      | Some (ClangEffects.Assign _ slot e) => Some (Assign slot e next)
      | None => None end end.
Definition lower_return symbols src return_pc id :=
  match call_at (source_calls src) id with
  | Some site => invoke_candidate symbols src id site return_pc
  | None => option_map Return (expression_of src id) end.
Definition source_inventory_valid src :=
  ClangInventoryRefinement.tree_inventory (source_nodes src) &&
  Nat.eqb (List.length (source_nodes src)) (List.length (source_annotations src)) &&
  Nat.eqb (List.length (source_nodes src)) (List.length (source_calls src)) &&
  ClangFunction.signature_shape (source_nodes src) (source_root src) (source_signature src) &&
  ClangFunction.signature_annotations (source_signature src) (source_annotations src).
Definition call_inventory_valid symbols src :=
  forallb (fun id => match call_at (source_calls src) id with
    | Some site => match invoke_candidate symbols src id site 0 with
        | Some _ => true | None => false end
    | None => true end) (seq 0 (List.length (source_nodes src))).
Theorem checked_call_inventory_entry : forall symbols src id site,
  call_inventory_valid symbols src = true -> id < List.length (source_nodes src) ->
  call_at (source_calls src) id = Some site ->
  exists ins, invoke_candidate symbols src id site 0 = Some ins.
Proof.
  intros symbols src id site Valid Bounds At. unfold call_inventory_valid in Valid.
  rewrite forallb_forall in Valid. specialize (Valid id ltac:(apply in_seq; lia)).
  rewrite At in Valid. destruct (invoke_candidate symbols src id site 0) as [ins|]; [eauto|discriminate].
Qed.
Definition compile_function symbols src : option function_body :=
  if source_inventory_valid src && call_inventory_valid symbols src then
    match translate_root (source_nodes src) (source_root src) with
    | Some body => let count := instruction_count body in
      match lower_with (expression_of src) (lower_action symbols src)
        (lower_return symbols src (S count)) body 0 count None with
      | Some ins => Some (FunctionBody (source_parameters src) [source_result src]
          (source_result src) (ins ++ [FallOff; Return (Local (source_result src) (temp_slot src))])
          0 (source_noexcept src))
      | None => None end
    | None => None end
  else None.
Fixpoint compile_functions symbols sources : option program :=
  match sources with
  | [] => Some []
  | src::rest => match compile_function symbols src, compile_functions symbols rest with
      | Some f, Some fs => Some (f::fs) | _,_ => None end
  end.
Definition compile_linked sources : option program :=
  let symbols := map source_symbol sources in
  if distinct_symbols symbols then
    match compile_functions symbols sources with
    | Some p => if program_valid p then Some p else None
    | None => None end
  else None.
Theorem compile_functions_exact : forall symbols sources p,
  compile_functions symbols sources = Some p ->
  Forall2 (fun src f => compile_function symbols src = Some f) sources p.
Proof.
  intros symbols sources. induction sources as [|src rest IH]; intros p E; cbn [compile_functions] in E.
  - inversion E; constructor.
  - destruct (compile_function symbols src) as [f|] eqn:F; [|discriminate].
    destruct (compile_functions symbols rest) as [fs|] eqn:R; [|discriminate].
    inversion E; subst. constructor; [exact F|now apply IH].
Qed.
Theorem compile_linked_exact : forall sources p,
  compile_linked sources = Some p ->
  distinct_symbols (map source_symbol sources) = true /\ program_valid p = true /\
  Forall2 (fun src f => compile_function (map source_symbol sources) src = Some f) sources p.
Proof.
  intros sources p E. unfold compile_linked in E.
  destruct (distinct_symbols (map source_symbol sources)) eqn:D; [|discriminate].
  destruct (compile_functions (map source_symbol sources) sources) as [fs|] eqn:F; [|discriminate].
  destruct (program_valid fs) eqn:V; [|discriminate]. inversion E; subst fs.
  repeat split; try reflexivity; try assumption. now apply compile_functions_exact.
Qed.
Theorem linked_source_at : forall sources p fid f,
  compile_linked sources = Some p -> nth_error p fid = Some f ->
  exists src, nth_error sources fid = Some src /\
    compile_function (map source_symbol sources) src = Some f.
Proof.
  intros sources p fid f E N. apply compile_linked_exact in E as [_ [_ All]].
  remember (map source_symbol sources) as symbols in All |- *.
  clear Heqsymbols. revert fid f N. induction All as [|src g rest fs F All IH]; intros [|fid] f N;
    simpl in N; try discriminate.
  - inversion N; subst g. exists src. auto.
  - destruct (IH fid f N) as [s [S0 C]]. exists s. simpl. auto.
Qed.
Theorem linked_call_resolves : forall sources p caller_id f pc callee args dst next handler,
  compile_linked sources = Some p -> nth_error p caller_id = Some f ->
  nth_error (code f) pc = Some (Invoke callee args dst next handler) ->
  exists src g, nth_error sources callee = Some src /\ nth_error p callee = Some g /\
    arguments_valid f (parameter_types g) args = true /\
    slot_matches f dst (result_type g) = true.
Proof.
  intros sources p caller_id f pc callee args dst next handler E F I.
  pose proof (compile_linked_exact _ _ E) as [_ [V _]].
  pose proof (program_instruction_valid p caller_id f pc _ V F I) as OK.
  apply checked_call_resolves in OK as [g [G [Args [Slot _]]]].
  destruct (linked_source_at _ _ _ _ E G) as [src [S0 _]]. exists src,g. auto.
Qed.
Theorem compiled_call_inventory_complete : forall symbols src f id site,
  compile_function symbols src = Some f ->
  call_at (source_calls src) id = Some site ->
  exists ins, invoke_candidate symbols src id site 0 = Some ins.
Proof.
  intros symbols src f id site E At. unfold compile_function in E.
  destruct (source_inventory_valid src && call_inventory_valid symbols src) eqn:OK; [|discriminate].
  apply andb_true_iff in OK as [Inventory Calls].
  unfold source_inventory_valid in Inventory.
  apply andb_true_iff in Inventory as [Inventory _].
  apply andb_true_iff in Inventory as [Inventory _].
  apply andb_true_iff in Inventory as [_ Len].
  apply Nat.eqb_eq in Len.
  assert (Bound : id < List.length (source_nodes src)).
  { unfold call_at in At. destruct (nth_error (source_calls src) id) as [entry|] eqn:N; [|discriminate].
    assert (Present : nth_error (source_calls src) id <> None) by congruence.
    apply nth_error_Some in Present. lia. }
  eapply checked_call_inventory_entry; eauto.
Qed.
Theorem compiled_return_trampoline : forall symbols src f,
  compile_function symbols src = Some f ->
  exists body ins, translate_root (source_nodes src) (source_root src) = Some body /\
    List.length ins = instruction_count body /\
    code f = ins ++ [FallOff; Return (Local (source_result src) (temp_slot src))] /\
    nth_error (code f) (S (instruction_count body)) = Some (Return (Local (source_result src) (temp_slot src))).
Proof.
  intros symbols src f E. unfold compile_function in E.
  destruct (source_inventory_valid src && call_inventory_valid symbols src); [|discriminate].
  destruct (translate_root (source_nodes src) (source_root src)) as [body|] eqn:B; [|discriminate].
  destruct (lower_with (expression_of src) (lower_action symbols src)
    (lower_return symbols src (S (instruction_count body))) body 0 (instruction_count body) None) as [ins|] eqn:L; [|discriminate].
  inversion E; subst. exists body,ins. pose proof (lowering_with_exact_length _ _ _ _ _ _ _ _ L) as Len.
  repeat split; try reflexivity; try assumption. cbn [code].
  rewrite <- Len. rewrite nth_error_app2 by lia. replace (S (List.length ins) - List.length ins) with 1 by lia. reflexivity.
Qed.
(* The dense store and the declaration-facing effect semantics use the
   same arithmetic values. This pointwise relation avoids needing function
   extensionality, and proves assignment preserves every other slot. *)
Theorem write_slot_environment : forall f s i v t,
  write_slot f s i v = Some t -> forall j,
  environment_of t j = ClangEffects.set_slot (environment_of s) i v j.
Proof.
  intros f s i v t E j. apply write_slot_exact in E as [_ [_ [At Other]]].
  destruct (Nat.eq_dec j i) as [Same|Distinct].
  - subst j. rewrite ClangEffects.set_slot_same. unfold environment_of. now rewrite At.
  - rewrite ClangEffects.set_slot_other by exact Distinct.
    unfold environment_of. rewrite Other by congruence. reflexivity.
Qed.
Theorem assignment_refines_effect : forall f s i ty rhs v t old,
  slot_type f i = Some ty -> read_local (environment_of s) ty i = Some old ->
  evaluate (environment_of s) rhs = Some v -> write_slot f s i v = Some t ->
  exists env, ClangEffects.assign ty i rhs (environment_of s) = NativeExecution.Returned env tt /\
    forall j, environment_of t j = env j.
Proof.
  intros f s i ty rhs v t old Slot Read Eval Write.
  pose proof (write_slot_exact _ _ _ _ _ Write) as [[actual [z [Ty V]]] _].
  assert (actual = ty) by congruence. subst actual.
  exists (ClangEffects.set_slot (environment_of s) i v). split.
  - apply ClangEffects.assignment_exact. exists old,v,z. auto.
  - now apply (write_slot_environment _ _ _ _ _ Write).
Qed.
End ClangCallSites.
