(* Callers written in C++ that reach a Context through an element, an optional
   and an owning pointer, run as the machine is and with `lent`.

   The text is a file of a caller, read with the kernel's sources by what reads
   the kernel. As the machine is, no caller that extends such a Context has a
   run; with `lent` each has the one C++ gives it, and the two that read what
   C++ has ended have none either way (`callers_run`). *)
From Stdlib Require Import String List ZArith Bool Arith Lia.
From CppL Require Import Syntax Semantics Checker Certificate EvidenceReplay ContextAdmission NativeExecution NativeTypeAdmission
  NativeCxxSyntax NativeCxxParser NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxOperands
  NativeCxxElaboration NativeCxxRepresentation NativeKernelText NativeKernelProgram NativeKernelObjects NativeKernelEncoding
  KernelEntry NativeObligations NativeKernelDefinitionWitnesses NativeCxxCallPoints NativeKernelReachedTokens NativeKernelCallPoints
  NativeKernelCallPointWitnesses NativeKernelLent NativeKernelLentPlaces NativeKernelLentCalls NativeKernelLentDefine
  NativeKernelLentCallers.
Import ListNotations.
Local Open Scope string_scope.

Definition place_file : string * list string := ("caller.cpp", [
  "#include ""cppl/kernel/check.hpp""";
  "";
  "namespace cppl::kernel {";
  "";
  "std::size_t extend_element(std::vector<Context>& contexts, const Definition& given, const Definition& further) {";
  "    const Context& other = contexts[0];";
  "    const auto first = contexts[1].define(given);";
  "    const std::size_t held = other.definition_count();";
  "    const auto second = contexts[1].define(further);";
  "    if (!first || !second)";
  "        return 0;";
  "    return held + contexts[1].definition_count();";
  "}";
  "";
  "bool extend_optional(std::optional<Context>& current, const Definition& given) {";
  "    if (!current)";
  "        return false;";
  "    const auto outcome = current->define(given);";
  "    return outcome.has_value() && current->lookup(given.id) != nullptr;";
  "}";
  "";
  "bool extend_owned(std::unique_ptr<Context>& owned, const Definition& given) {";
  "    const auto outcome = owned->define(given);";
  "    return outcome.has_value() && owned->lookup(given.id) != nullptr;";
  "}";
  "";
  "std::size_t extend_each(std::vector<Context>& contexts, const Definition& given) {";
  "    std::size_t count = 0;";
  "    for (Context& context : contexts) {";
  "        const auto outcome = context.define(given);";
  "        count = count + context.definition_count();";
  "    }";
  "    return count + contexts.front().definition_count();";
  "}";
  "";
  "std::uint32_t read_beside(std::vector<Context>& contexts, DefId id, const Definition& further) {";
  "    const Definition* kept = contexts[0].lookup(id);";
  "    const auto outcome = contexts[1].define(further);";
  "    return kept->id.value;";
  "}";
  "";
  "std::size_t take_from_neighbour(std::vector<Context>& contexts, DefId id) {";
  "    const Definition* kept = contexts[0].lookup(id);";
  "    const auto outcome = contexts[1].define(*kept);";
  "    return contexts[1].definition_count() + kept->parameters.size();";
  "}";
  "";
  "std::size_t assign_element(std::vector<Context>& contexts) {";
  "    const Context& other = contexts[0];";
  "    Context& target = contexts[1];";
  "    target = other;";
  "    return other.definition_count() + target.definition_count();";
  "}";
  "";
  "bool extend_and_check(std::vector<Context>& contexts, const Definition& given, const Proposition& goal,";
  "                      const ProofTerm& evidence) {";
  "    const CoreLimits limits{};";
  "    const auto outcome = contexts[1].define(given);";
  "    const auto verdict = check(contexts[1], goal, evidence, limits);";
  "    return outcome.has_value() && verdict.has_value();";
  "}";
  "";
  "std::size_t define_own(std::vector<Context>& contexts, DefId id) {";
  "    const auto outcome = contexts[0].define(*contexts[0].lookup(id));";
  "    if (outcome)";
  "        return 0;";
  "    return contexts[0].definition_count();";
  "}";
  "";
  "bool normalize_own(std::vector<Context>& contexts, DefId id) {";
  "    const CoreLimits limits{};";
  "    const Definition* kept = contexts[0].lookup(id);";
  "    const auto normal = normalize(contexts[0], kept->body, limits);";
  "    return normal.has_value() && kept->id == id;";
  "}";
  "";
  "std::uint32_t read_ended(std::vector<Context>& contexts, DefId id, const Definition& further) {";
  "    const Definition* kept = contexts[0].lookup(id);";
  "    const auto outcome = contexts[0].define(further);";
  "    return kept->id.value;";
  "}";
  "";
  "bool keep_iterator(std::vector<Context>& contexts, const Definition& further) {";
  "    const auto first = contexts[0].definitions().begin();";
  "    const auto outcome = contexts[0].define(further);";
  "    return first == contexts[0].definitions().begin();";
  "}";
  "";
  "}  // namespace cppl::kernel"]).

(* The program of the kernel's sources and this file: the kernel's program and
   these functions more. The names and with them the number past them all, the
   constants and the layouts are the kernel's. *)
Definition place_program := Eval vm_compute in
  match source_program (kernel_sources ++ [place_file]) with
  | Fine p => Program (skipn (List.length kernel_functions) (prg_functions p)) [] [] [] []
  | Refused _ => empty_program
  end.
Definition place_whole : program := append_program kernel_program place_program.
Theorem place_whole_is_source : source_program (kernel_sources ++ [place_file]) = Fine place_whole.
Proof. vm_cast_no_check (eq_refl (Fine place_whole)). Qed.
Lemma place_names : names_of place_whole = kernel_names.
Proof. vm_cast_no_check (eq_refl kernel_names). Qed.
Theorem place_beyond : past_names (names_of place_whole) kernel_beyond.
Proof. rewrite place_names. exact kernel_beyond_past. Qed.
Lemma place_globals :
  global_table place_whole kernel_names kernel_tables (fun c => table_lookup c first_layout) = kernel_globals.
Proof. vm_cast_no_check (eq_refl kernel_globals). Qed.
Lemma place_layouts :
  layout_table place_whole kernel_names kernel_tables (fun n => assoc n kernel_globals)
    (fun c => table_lookup c first_layout) = kernel_layouts.
Proof. vm_cast_no_check (eq_refl kernel_layouts). Qed.
Definition place_functions : list (positive * func) := Eval vm_compute in
  skipn (List.length kernel_functions) (function_table place_whole).
Lemma place_whole_functions : function_table place_whole = (kernel_functions ++ place_functions)%list.
Proof. vm_cast_no_check (eq_refl (kernel_functions ++ place_functions)%list). Qed.
Definition place_tables : tables := Eval vm_compute in program_tables place_whole kernel_names.
Definition place_function (i : positive) : option func := table_lookup i place_functions.
Definition place_named (name : string) : positive :=
  match find (fun f => String.eqb (fn_name (snd f)) name) place_functions with Some f => fst f | None => missing_function end.

(* ------------------------------------------------------------------------ *)
(* The objects of the callers, and the runs.                                 *)

(* On the store that a witnessed run of define left: two Contexts in a vector,
   the first a copy of the one define extended and the second a new one, two
   Definitions, a Context in an optional and an owned one. *)
Definition seven : definition := Def 2 "seven" [] byte (Lit 8 false 7).
Definition seven_object : value := definition_object 2 "seven" [] (encode_native_type byte) (native_of_term (Lit 8 false 7)).
Definition two_contexts : value := VVec (RClass C_Context) [enc_context [five] (Some five_revision); enc_context [] None].
Definition contexts_cell : nat := next appended.
Definition cell_after (n : nat) : nat := (n + contexts_cell)%nat.
Definition opened : state := State
  ((cell_after 4, Cell 0 (VUniq (Some (enc_context [] None)))) ::
   (cell_after 3, Cell 0 (VOpt (RClass C_Context) (Some (enc_context [] None)))) ::
   (cell_after 2, Cell 0 seven_object) :: (cell_after 1, Cell 0 six_object) :: (contexts_cell, Cell 0 two_contexts) :: memory appended)
  (cell_after 5).
Lemma reached_beside : forall M n v, reached (State M n) -> (forall k, carries k v = false) -> reached (State ((n, Cell 0 v) :: M) (S n)).
Proof. intros M n v R C. apply (reached_keep (State M n) v R). intros k H. rewrite C in H. discriminate H. Qed.
Theorem opened_reached : reached opened.
Proof.
  assert (R : reached (State ((contexts_cell, Cell 0 two_contexts) :: memory appended) (S contexts_cell))).
  { apply (reached_keep appended two_contexts appended_reached). intros k C. cbv -[Nat.eqb five_revision] in C.
    destruct (Nat.eqb_spec five_revision k) as [E|_]; [rewrite <- E; vm_compute; repeat constructor | discriminate C]. }
  pose proof (reached_beside _ (cell_after 1) six_object R (fun k => eq_refl)) as R1.
  pose proof (reached_beside _ (cell_after 2) seven_object R1 (fun k => eq_refl)) as R2.
  pose proof (reached_beside _ (cell_after 3) (VOpt (RClass C_Context) (Some (enc_context [] None))) R2 (fun k => eq_refl)) as R3.
  exact (reached_beside _ (cell_after 4) (VUniq (Some (enc_context [] None))) R3 (fun k => eq_refl)).
Qed.

Definition level : nat := 57.
Definition deep : nat := S (S level).
Definition place_caller (outside : nat -> positive -> list rv -> exec rv) :=
  caller_at plain_platform kernel_names kernel_global kernel_layout place_tables place_function outside deep.
Definition as_it_is (name : string) (args : list rv) : option (outcome state rv) :=
  place_caller (kernel_at plain_platform) (place_named name) args deep opened.
Definition with_lent (name : string) (args : list rv) : option (outcome state rv) :=
  place_caller (lent_kernel kernel_beyond plain_platform) (place_named name) args deep opened.

Inductive answer := Gives (v : value) | No_run | Other.
Definition answer_of (o : option (outcome state rv)) : answer :=
  match o with Some (Returned _ (RVal v)) => Gives v | Some Undefined => No_run | _ => Other end.
Definition at_cell_after (n : nat) : rv := RLoc (Place (cell_after n) None []).
Definition id_of (n : nat) : rv := RVal (VObj C_DefId [(F_value, V_index n)]).
Definition uses (d : nat) (z : Z) : rv := RVal (enc_of_prop (PEq byte (Syntax.Call d []) (Lit 8 false z))).
Definition by_reflexivity : rv := RVal (enc_evid (native_of_evid ERefl)).
(* A caller, its arguments, the answer as the machine is and with `lent`. *)
Definition answers : list (string * list rv * answer * answer) :=
  let contexts := at_cell_after 0 in let given := at_cell_after 1 in let further := at_cell_after 2 in
  let yes := VInt KBool 1 in let no := VInt KBool 0 in let size := VInt (KU 64) in
  [("extend_element", [contexts; given; further], No_run, Gives (size 3));
   ("extend_optional", [at_cell_after 3; given], No_run, Gives yes);
   ("extend_owned", [at_cell_after 4; given], No_run, Gives yes);
   ("extend_each", [contexts; given], No_run, Gives (size 5));
   ("read_beside", [contexts; id_of 0; given], No_run, Gives (VInt (KU 32) 0));
   ("take_from_neighbour", [contexts; id_of 0], No_run, Gives (size 1));
   ("assign_element", [contexts], No_run, Gives (size 2));
   ("extend_and_check", [contexts; given; uses 1 6; by_reflexivity], No_run, Gives yes);
   ("extend_and_check", [contexts; given; uses 0 5; by_reflexivity], No_run, Gives no);
   ("define_own", [contexts; id_of 0], Gives (size 1), Gives (size 1));
   ("normalize_own", [contexts; id_of 0], Gives yes, Gives yes);
   ("read_ended", [contexts; id_of 0; given], No_run, No_run);
   ("keep_iterator", [contexts; given], No_run, No_run)].
Theorem callers_run :
  map (fun q => match q with (name, args, _, _) => (answer_of (as_it_is name args), answer_of (with_lent name args)) end) answers =
  map (fun q => match q with (_, _, was, now) => (was, now) end) answers.
Proof. vm_compute. reflexivity. Qed.
