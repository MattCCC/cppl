(* The guarded text of `check`: the candidate of RFC 0069
   (docs/rfcs/0069-incomplete-kernel-values.md), as a program of
   NativeCxxSemantics beside the pinned one.

   The candidate is not the pinned kernel. Nothing in NativeKernelText,
   NativeKernelProgram or the modules that speak of them is changed, and no
   statement about the pinned source reads this module. If the owner approves
   the candidate, kernel/src/check.cpp becomes the text below,
   tools/formal/capture_native_sources.sh regenerates NativeKernelText from
   it, and this module has done its work.

   The candidate adds one block to check.cpp and changes no line of it: the
   block stands between line 672 and line 673 of the pinned file, after the
   refusal of a depth limit without a successor and before the first
   FrameBuffer. `check_guard` is that block, line for line (lines 673 to 896
   of the candidate). It defines the five walks, `whole_type`, `whole_term`,
   `whole_proposition`, `whole_certificate` and `whole_proof`, as recursive
   generic lambdas, and refuses a proposition or a proof term in which a walk
   finds a valueless variant or an empty Box. The loops over arguments and
   types are written out in each alternative: a shared helper would take
   `const auto&`, and the elaboration refuses a named lambda whose parameter
   states no type (NativeCxxElaboration.parameter).

   `guarded_program_is_source` asks the parser and the elaboration for the
   whole guarded text, by computation.

   This is the change of check.cpp alone. NativeKernelGuardDefineText has the
   guard of Context::define in context.cpp and the program with both files
   changed; `check` runs there as it does here
   (NativeKernelGuardDefineRun.candidate_check_runs). The handlers of type_of
   and normalize (part B of the RFC) are in the RFC only. *)
From Stdlib Require Import String List ZArith Bool.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxLexer NativeCxxParser NativeCxxValue
  NativeCxxInteger NativeCxxPlatform NativeCxxMachine NativeCxxSemantics NativeCxxElaboration NativeKernelText
  NativeKernelProgram.
Import ListNotations.
Local Open Scope string_scope.

Definition check_guard : list string := [
  "";
  "    // A caller's object can be incomplete: an exception thrown while a variant";
  "    // is assigned leaves the variant valueless, and a Box that was moved from";
  "    // is empty. Such an object is no proposition and no proof, and reading it";
  "    // throws. Both arguments are therefore walked once before anything is";
  "    // checked. A walk returns whether every variant below holds one of its";
  "    // alternatives and every Box an object. It reads nothing it has not found";
  "    // present, allocates nothing and cannot throw.";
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
  "    const auto whole_proposition = [&](auto&& self, const Proposition& current) -> bool {";
  "        const auto boxed = [&](const Box<Proposition>& box) -> bool {";
  "            const Proposition* held = box.get_if();";
  "            return held != nullptr && self(self, *held);";
  "        };";
  "        if (std::holds_alternative<Falsity>(current.node)) {";
  "            return true;";
  "        }";
  "        if (const auto* equality = std::get_if<Eq>(&current.node)) {";
  "            return whole_type(whole_type, equality->type) && whole_term(whole_term, equality->lhs) &&";
  "                   whole_term(whole_term, equality->rhs);";
  "        }";
  "        if (const auto* quantified = std::get_if<Forall>(&current.node)) {";
  "            return whole_type(whole_type, quantified->binder) && boxed(quantified->body);";
  "        }";
  "        if (const auto* existential = std::get_if<Exists>(&current.node)) {";
  "            return whole_type(whole_type, existential->binder) && boxed(existential->body);";
  "        }";
  "        if (const auto* implication = std::get_if<Implies>(&current.node)) {";
  "            return boxed(implication->premise) && boxed(implication->conclusion);";
  "        }";
  "        if (const auto* conjunction = std::get_if<And>(&current.node)) {";
  "            return boxed(conjunction->left) && boxed(conjunction->right);";
  "        }";
  "        if (const auto* disjunction = std::get_if<Or>(&current.node)) {";
  "            return boxed(disjunction->left) && boxed(disjunction->right);";
  "        }";
  "        return false;";
  "    };";
  "    const auto whole_certificate = [](auto&& self, const ArithmeticCertificate& current) -> bool {";
  "        const auto boxed = [&](const Box<ArithmeticCertificate>& box) -> bool {";
  "            const ArithmeticCertificate* held = box.get_if();";
  "            return held != nullptr && self(self, *held);";
  "        };";
  "        if (std::holds_alternative<FarkasSum>(current.node)) {";
  "            return true;";
  "        }";
  "        if (const auto* split = std::get_if<IntegerSplit>(&current.node)) {";
  "            return boxed(split->at_most_zero) && boxed(split->at_least_one);";
  "        }";
  "        if (const auto* cases = std::get_if<DisjunctionCases>(&current.node)) {";
  "            return boxed(cases->first) && boxed(cases->second);";
  "        }";
  "        return false;";
  "    };";
  "    const auto whole_proof = [&](auto&& self, const ProofTerm& current) -> bool {";
  "        const auto stated = [&](const Box<Proposition>& box) -> bool {";
  "            const Proposition* held = box.get_if();";
  "            return held != nullptr && whole_proposition(whole_proposition, *held);";
  "        };";
  "        const auto boxed = [&](const Box<ProofTerm>& box) -> bool {";
  "            const ProofTerm* held = box.get_if();";
  "            return held != nullptr && self(self, *held);";
  "        };";
  "        if (std::holds_alternative<Reflexivity>(current.node) || std::holds_alternative<Hypothesis>(current.node)) {";
  "            return true;";
  "        }";
  "        if (const auto* rule = std::get_if<ForallIntroduction>(&current.node)) {";
  "            return whole_type(whole_type, rule->binder) && boxed(rule->body);";
  "        }";
  "        if (const auto* rule = std::get_if<ForallElimination>(&current.node)) {";
  "            return stated(rule->quantified) && boxed(rule->evidence) && whole_term(whole_term, rule->argument);";
  "        }";
  "        if (const auto* rule = std::get_if<ImplicationIntroduction>(&current.node)) {";
  "            return stated(rule->premise) && boxed(rule->body);";
  "        }";
  "        if (const auto* rule = std::get_if<ImplicationElimination>(&current.node)) {";
  "            return stated(rule->implication) && boxed(rule->evidence) && boxed(rule->premise);";
  "        }";
  "        if (const auto* rule = std::get_if<ConjunctionIntroduction>(&current.node)) {";
  "            return boxed(rule->left) && boxed(rule->right);";
  "        }";
  "        if (const auto* rule = std::get_if<ConjunctionElimination>(&current.node)) {";
  "            return stated(rule->conjunction) && boxed(rule->evidence);";
  "        }";
  "        if (const auto* rule = std::get_if<DisjunctionIntroduction>(&current.node)) {";
  "            return boxed(rule->evidence);";
  "        }";
  "        if (const auto* rule = std::get_if<DisjunctionElimination>(&current.node)) {";
  "            return stated(rule->disjunction) && boxed(rule->evidence) && boxed(rule->left_case) &&";
  "                   boxed(rule->right_case);";
  "        }";
  "        if (const auto* rule = std::get_if<FalsityElimination>(&current.node)) {";
  "            return boxed(rule->evidence);";
  "        }";
  "        if (const auto* rule = std::get_if<UnsignedInduction>(&current.node)) {";
  "            return whole_type(whole_type, rule->binder) && boxed(rule->base) && boxed(rule->step);";
  "        }";
  "        if (const auto* rule = std::get_if<ExistentialIntroduction>(&current.node)) {";
  "            return whole_type(whole_type, rule->binder) && whole_term(whole_term, rule->witness) &&";
  "                   stated(rule->body) && boxed(rule->evidence);";
  "        }";
  "        if (const auto* rule = std::get_if<ExistentialElimination>(&current.node)) {";
  "            return stated(rule->existential) && boxed(rule->evidence) && boxed(rule->consequence);";
  "        }";
  "        if (const auto* rule = std::get_if<EqualityElimination>(&current.node)) {";
  "            return whole_type(whole_type, rule->type) && whole_term(whole_term, rule->lhs) &&";
  "                   whole_term(whole_term, rule->rhs) && stated(rule->motive) && boxed(rule->equality) &&";
  "                   boxed(rule->evidence);";
  "        }";
  "        if (const auto* rule = std::get_if<ConditionalElimination>(&current.node)) {";
  "            return whole_type(whole_type, rule->type) && whole_term(whole_term, rule->condition) &&";
  "                   whole_term(whole_term, rule->when_true) && whole_term(whole_term, rule->when_false) &&";
  "                   stated(rule->motive) && boxed(rule->true_case) && boxed(rule->false_case);";
  "        }";
  "        if (const auto* rule = std::get_if<LinearArithmetic>(&current.node)) {";
  "            for (const ArithmeticFact& fact : rule->facts) {";
  "                if (!whole_proposition(whole_proposition, fact.proposition) || !boxed(fact.evidence)) {";
  "                    return false;";
  "                }";
  "            }";
  "            return whole_certificate(whole_certificate, rule->certificate);";
  "        }";
  "        if (const auto* rule = std::get_if<FloatFact>(&current.node)) {";
  "            for (const Type& type : rule->types) {";
  "                if (!whole_type(whole_type, type)) {";
  "                    return false;";
  "                }";
  "            }";
  "            return true;";
  "        }";
  "        if (const auto* rule = std::get_if<IntFact>(&current.node)) {";
  "            for (const Type& type : rule->types) {";
  "                if (!whole_type(whole_type, type)) {";
  "                    return false;";
  "                }";
  "            }";
  "            return true;";
  "        }";
  "        return false;";
  "    };";
  "    if (!whole_proposition(whole_proposition, proposition)) {";
  "        return reject(RejectionKind::MalformedProposition, ""proposition holds a valueless variant or an empty Box"");";
  "    }";
  "    if (!whole_proof(whole_proof, proof)) {";
  "        return reject(RejectionKind::MalformedProofTerm, ""proof term holds a valueless variant or an empty Box"");";
  "    }";
  ""
].

(* A block between two lines of a text. *)
Definition spliced (after : nat) (block text : list string) : list string :=
  firstn after text ++ block ++ skipn after text.

(* check.cpp of the candidate: source_19 is the pinned check.cpp. *)
Definition guarded_check : list string := spliced 672 check_guard source_19.

(* The block stands where the header says. *)
Lemma guard_position :
  nth_error source_19 671 = Some "    }" /\ nth_error source_19 672 = Some "    FrameBuffer<Type> locals;".
Proof. vm_compute. split; reflexivity. Qed.

(* The pinned sources with check.cpp replaced. *)
Definition guarded_sources : list (string * list string) :=
  map (fun file => if String.eqb (fst file) "kernel/src/check.cpp" then (fst file, guarded_check) else file)
    kernel_sources.

(* The same construction as NativeKernelProgram, for the guarded text. *)
Definition guarded_source : checked program := Eval vm_compute in source_program guarded_sources.
Definition guarded_program : program := Eval vm_compute in
  match guarded_source with Fine p => p | Refused _ => empty_program end.
(* The guarded text is a program of the semantics: every construct of the
   block is read, and every call in it resolves. *)
Theorem guarded_program_is_source : source_program guarded_sources = Fine guarded_program.
Proof. vm_cast_no_check (eq_refl (Fine guarded_program)). Qed.

Definition guarded_names : names := Eval vm_compute in names_of guarded_program.
Definition guarded_tables : tables := Eval vm_compute in program_tables guarded_program guarded_names.
Definition guarded_bare_layout := Eval vm_compute in
  layout_table guarded_program guarded_names guarded_tables (fun _ => None) (fun _ => None).
Definition guarded_bare_globals : list (string * value) := Eval vm_compute in
  global_table guarded_program guarded_names guarded_tables (fun c => table_lookup c guarded_bare_layout).
Definition guarded_first_layout := Eval vm_compute in
  layout_table guarded_program guarded_names guarded_tables (fun n => assoc n guarded_bare_globals)
    (fun c => table_lookup c guarded_bare_layout).
Definition guarded_globals : list (string * value) := Eval vm_compute in
  global_table guarded_program guarded_names guarded_tables (fun c => table_lookup c guarded_first_layout).
Definition guarded_layouts := Eval vm_compute in
  layout_table guarded_program guarded_names guarded_tables (fun n => assoc n guarded_globals)
    (fun c => table_lookup c guarded_first_layout).
Definition guarded_layout : layout := fun c => table_lookup c guarded_layouts.
Definition guarded_constants : dictionary value := Eval vm_compute in dictionary_of guarded_globals.
Definition guarded_global (n : string) : option value := look guarded_constants n.

Definition guarded_functions : list (positive * func) := Eval vm_compute in function_table guarded_program.
Definition guarded_function (i : positive) : option func :=
  match table_lookup i guarded_functions with
  | Some f => if at_heap_level f then None else Some f
  | None => None
  end.

Definition guarded_body (refuse : platform) (call : positive -> list rv -> exec rv) (i : positive) (args : list rv)
    : exec rv :=
  match guarded_function i with
  | Some f => run_function guarded_names guarded_global guarded_layout refuse guarded_tables call f args
  | None => undefined
  end.
Fixpoint guarded_at (refuse : platform) (depth : nat) (i : positive) (args : list rv) : exec rv :=
  match depth with
  | O => diverge
  | S depth => guarded_body refuse (guarded_at refuse depth) i args
  end.
(* The guarded kernel: one of its functions, run from the guarded text. *)
Definition guarded (refuse : platform) (i : positive) (args : list rv) : exec rv :=
  fun d => guarded_at refuse d i args d.

(* `check` of the guarded text. A failed lookup names no function. *)
Definition guarded_check_point : positive := Eval vm_compute in
  match nth_error (filter (fun f => String.eqb (fn_name (snd f)) "check" && defined (snd f)
                                    && String.eqb (fn_file (snd f)) "kernel/src/check.cpp")
                     guarded_functions) 0 with
  | Some (i, _) => i
  | None => Pos.succ (fold_right (fun entry n => Pos.max (fst entry) n) 1%positive guarded_functions)
  end.
