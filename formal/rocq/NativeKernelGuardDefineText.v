(* The guarded text of `Context::define`, and the whole of part A of the
   candidate of RFC 0069 (docs/rfcs/0069-incomplete-kernel-values.md) as one
   program.

   NativeKernelGuardText has the guarded check.cpp. Part A changes one file
   more, context.cpp: `define_guard` is the block it adds there, line for line,
   between line 416 and line 417 of the pinned file, after the refusal of an
   identifier that is defined already and before the first parameter type is
   validated. It defines the two walks a Definition needs, `whole_type` and
   `whole_term`, with the text they have in `check`, and refuses a Definition in
   which a parameter type, the result type or the body holds a valueless
   variant. A Definition holds no Box.

   `candidate_sources` are the pinned sources with both files replaced, and
   `candidate` runs a function of that program. `candidate_program_is_source`
   asks the parser and the elaboration for the whole text, by computation. Like
   the guarded check.cpp this is not the pinned kernel, and no statement about
   the pinned source reads it.

   Not here: part B of the RFC, the handlers of `type_of` and `normalize`, which
   can be approved apart. Neither `check` nor `define` needs it once a gap is
   refused before anything is validated. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxLexer NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxElaboration NativeKernelText
  NativeKernelProgram NativeKernelGuardText.
Import ListNotations.
Local Open Scope string_scope.

Definition define_guard : list string := [
  "    // A caller's object can be incomplete: an exception thrown while a variant";
  "    // is assigned leaves the variant valueless. Such an object is no type and";
  "    // no term, and reading it throws. The types and the body are therefore";
  "    // walked once before anything is checked. A walk returns whether every";
  "    // variant below holds one of its alternatives. It reads nothing it has";
  "    // not found present, allocates nothing and cannot throw.";
  "    const auto whole_type = [](auto&& self, const Type& current) -> bool {";
  "        if (std::holds_alternative<IntType>(current.node) || std::holds_alternative<FloatType>(current.node)) {";
  "            return true;";
  "        }";
  "        if (const auto* indexed = std::get_if<IndexedType>(&current.node)) {";
  "            for (const Type& element : indexed->element) {";
  "                if (!self(self, element)) {";
  "                    return false;";
  "                }";
  "            }";
  "            return true;";
  "        }";
  "        if (const auto* value = std::get_if<ValueType>(&current.node)) {";
  "            for (const Type& projection : value->projections) {";
  "                if (!self(self, projection)) {";
  "                    return false;";
  "                }";
  "            }";
  "            return true;";
  "        }";
  "        return false;";
  "    };";
  "    const auto whole_term = [&](auto&& self, const Term& current) -> bool {";
  "        if (std::holds_alternative<Var>(current.node) || std::holds_alternative<Literal>(current.node) ||";
  "            std::holds_alternative<FloatLiteral>(current.node)) {";
  "            return true;";
  "        }";
  "        if (const auto* call = std::get_if<Call>(&current.node)) {";
  "            for (const Term& argument : call->arguments) {";
  "                if (!self(self, argument)) {";
  "                    return false;";
  "                }";
  "            }";
  "            return true;";
  "        }";
  "        if (const auto* primitive = std::get_if<Prim>(&current.node)) {";
  "            for (const Term& argument : primitive->arguments) {";
  "                if (!self(self, argument)) {";
  "                    return false;";
  "                }";
  "            }";
  "            return true;";
  "        }";
  "        if (const auto* projection = std::get_if<Projection>(&current.node)) {";
  "            if (!whole_type(whole_type, projection->domain)) {";
  "                return false;";
  "            }";
  "            for (const Term& argument : projection->arguments) {";
  "                if (!self(self, argument)) {";
  "                    return false;";
  "                }";
  "            }";
  "            return true;";
  "        }";
  "        if (const auto* element = std::get_if<Element>(&current.node)) {";
  "            if (!whole_type(whole_type, element->domain)) {";
  "                return false;";
  "            }";
  "            for (const Term& argument : element->arguments) {";
  "                if (!self(self, argument)) {";
  "                    return false;";
  "                }";
  "            }";
  "            return true;";
  "        }";
  "        if (const auto* operation = std::get_if<FloatPrim>(&current.node)) {";
  "            if (!whole_type(whole_type, operation->type)) {";
  "                return false;";
  "            }";
  "            for (const Term& argument : operation->arguments) {";
  "                if (!self(self, argument)) {";
  "                    return false;";
  "                }";
  "            }";
  "            return true;";
  "        }";
  "        return false;";
  "    };";
  "    for (const Type& parameter : definition.parameters) {";
  "        if (!whole_type(whole_type, parameter)) {";
  "            return fail(CoreErrorKind::MalformedType, ""definition holds a valueless type"");";
  "        }";
  "    }";
  "    if (!whole_type(whole_type, definition.result)) {";
  "        return fail(CoreErrorKind::MalformedType, ""definition holds a valueless type"");";
  "    }";
  "    if (!whole_term(whole_term, definition.body)) {";
  "        return fail(CoreErrorKind::MalformedPrimitive, ""definition body holds a valueless term or type"");";
  "    }";
  ""
].

(* context.cpp of the candidate: source_20 is the pinned context.cpp. *)
Definition guarded_context : list string := spliced 416 define_guard source_20.

(* The block stands where the header says, and its walks have the text of those
   of `check` (lines 9 to 86 of its block). *)
Lemma define_guard_position :
  nth_error source_20 414 = Some "    }" /\ nth_error source_20 415 = Some "" /\
  nth_error source_20 416 = Some "    for (const Type& parameter : definition.parameters) {".
Proof. vm_compute. repeat split; reflexivity. Qed.
Theorem same_walks : firstn 78 (skipn 6 define_guard) = firstn 78 (skipn 8 check_guard).
Proof. vm_compute. reflexivity. Qed.

(* The sources with both files of part A replaced. *)
Definition candidate_sources : list (string * list string) :=
  map (fun file => if String.eqb (fst file) "kernel/src/context.cpp" then (fst file, guarded_context) else file)
    guarded_sources.
Theorem candidate_changes_two_files :
  map fst candidate_sources = map fst kernel_sources /\
  filter (fun file => negb (existsb (String.eqb (fst file)) ["kernel/src/check.cpp"; "kernel/src/context.cpp"])) candidate_sources
  = filter (fun file => negb (existsb (String.eqb (fst file)) ["kernel/src/check.cpp"; "kernel/src/context.cpp"])) kernel_sources.
Proof. vm_compute. split; reflexivity. Qed.

(* The same construction as NativeKernelProgram, for the text of the candidate. *)
Definition candidate_source : checked program := Eval vm_compute in source_program candidate_sources.
Definition candidate_program : program := Eval vm_compute in
  match candidate_source with Fine p => p | Refused _ => empty_program end.
Theorem candidate_program_is_source : source_program candidate_sources = Fine candidate_program.
Proof. vm_cast_no_check (eq_refl (Fine candidate_program)). Qed.

Definition candidate_names : names := Eval vm_compute in names_of candidate_program.
Definition candidate_tables : tables := Eval vm_compute in program_tables candidate_program candidate_names.
Definition candidate_bare_layout := Eval vm_compute in
  layout_table candidate_program candidate_names candidate_tables (fun _ => None) (fun _ => None).
Definition candidate_bare_globals : list (string * value) := Eval vm_compute in
  global_table candidate_program candidate_names candidate_tables (fun c => table_lookup c candidate_bare_layout).
Definition candidate_first_layout := Eval vm_compute in
  layout_table candidate_program candidate_names candidate_tables (fun n => assoc n candidate_bare_globals)
    (fun c => table_lookup c candidate_bare_layout).
Definition candidate_globals : list (string * value) := Eval vm_compute in
  global_table candidate_program candidate_names candidate_tables (fun c => table_lookup c candidate_first_layout).
Definition candidate_layouts := Eval vm_compute in
  layout_table candidate_program candidate_names candidate_tables (fun n => assoc n candidate_globals)
    (fun c => table_lookup c candidate_first_layout).
Definition candidate_layout : layout := fun c => table_lookup c candidate_layouts.
Definition candidate_constants : dictionary value := Eval vm_compute in dictionary_of candidate_globals.
Definition candidate_global (n : string) : option value := look candidate_constants n.

Definition candidate_functions : list (positive * func) := Eval vm_compute in function_table candidate_program.
Definition candidate_function (i : positive) : option func :=
  match table_lookup i candidate_functions with
  | Some f => if at_heap_level f then None else Some f
  | None => None
  end.

Definition candidate_body (refuse : platform) (call : positive -> list rv -> exec rv) (i : positive) (args : list rv)
    : exec rv :=
  match candidate_function i with
  | Some f => run_function candidate_names candidate_global candidate_layout refuse candidate_tables call f args
  | None => undefined
  end.
Fixpoint candidate_at (refuse : platform) (depth : nat) (i : positive) (args : list rv) : exec rv :=
  match depth with
  | O => diverge
  | S depth => candidate_body refuse (candidate_at refuse depth) i args
  end.
(* The kernel of the candidate: one of its functions, run from its text. *)
Definition candidate (refuse : platform) (i : positive) (args : list rv) : exec rv :=
  fun d => candidate_at refuse d i args d.

(* `Context::define` of the candidate. A failed lookup names no function. *)
Definition candidate_define_point : positive := Eval vm_compute in
  match nth_error (filter (fun f => String.eqb (fn_name (snd f)) "Context::define" && defined (snd f)
                                    && String.eqb (fn_file (snd f)) "kernel/src/context.cpp")
                     candidate_functions) 0 with
  | Some (i, _) => i
  | None => Pos.succ (fold_right (fun entry n => Pos.max (fst entry) n) 1%positive candidate_functions)
  end.
