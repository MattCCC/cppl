(* Admission at the public linear.cpp boundary. This module reuses native
   typing and the existing Builder, rather than inventing a second translator.
   Source recognition identifies the admitted entry text; it is not an ISO C++
   execution or standard library theorem. *)
From Stdlib Require Import List Bool Arith ZArith Lia String.
From CppL Require Import Syntax Typing Linear Certificate NativeBudget
  NativeTypingExecution NativeSystemTransport NativeBoxSource.
Import ListNotations.
Local Open Scope nat_scope.

Definition native_arithmetic_eq sig G depth (P : prop) : bool :=
  match P with
  | PEq (TInt w s) l r =>
      native_type_supported (TInt w s) &&
      (teq (infer_native_public sig (rev G) depth l) (TInt w s) &&
       teq (infer_native_public sig (rev G) depth r) (TInt w s))
  | _ => false
  end.
Definition native_arithmetic_goal sig G depth (P : prop) : bool :=
  match P with PFalse => true | _ => native_arithmetic_eq sig G depth P end.
Definition builder_inputs_admitted sig G depth Fs P : bool :=
  (Z.of_nat depth <? uint32_max)%Z &&
  (forallb (native_arithmetic_eq sig G depth) Fs &&
   native_arithmetic_goal sig G depth P).

Theorem native_arithmetic_eq_sound : forall sig G depth P,
  native_arithmetic_eq sig G depth P = true ->
  exists w s l r, P = PEq (TInt w s) l r /\
    ty_ok (TInt w s) = true /\ Typing.type_of sig G l = Some (TInt w s) /\
    Typing.type_of sig G r = Some (TInt w s).
Proof.
  intros sig G depth P E. destruct P as [T l r|T Q|T Q|A B|A B|A B|];
    cbn [native_arithmetic_eq] in E; try discriminate.
  destruct T as [w s|id obs|U n|F]; cbn [native_arithmetic_eq] in E; try discriminate.
  apply andb_true_iff in E as [T E]. apply andb_true_iff in E as [L R].
  apply native_type_supported_sound in T. apply teq_true in L,R.
  apply infer_native_public_refines in L as [_ L].
  apply infer_native_public_refines in R as [_ R].
  rewrite rev_involutive in L,R. exists w,s,l,r. repeat split; assumption || reflexivity.
Qed.
Lemma native_arithmetic_eq_valid : forall sig G depth P,
  native_arithmetic_eq sig G depth P = true -> Typing.valid sig G P = true.
Proof.
  intros sig G depth P E. apply native_arithmetic_eq_sound in E as [w [s [l [r [-> [_ [L R]]]]]]].
  cbn [Typing.valid]. rewrite L,R,!teq_some. reflexivity.
Qed.
Lemma native_arithmetic_goal_valid : forall sig G depth P,
  native_arithmetic_goal sig G depth P = true -> Typing.valid sig G P = true.
Proof.
  intros sig G depth P E. destruct P; cbn [native_arithmetic_goal] in E;
    try (eapply native_arithmetic_eq_valid; exact E); reflexivity.
Qed.
Theorem builder_admission_sound : forall sig G depth Fs P,
  builder_inputs_admitted sig G depth Fs P = true ->
  (Z.of_nat depth < uint32_max)%Z /\
  Forall (fun F => Typing.valid sig G F = true) Fs /\ Typing.valid sig G P = true.
Proof.
  intros sig G depth Fs P E. unfold builder_inputs_admitted in E.
  apply andb_true_iff in E as [D E]. apply andb_true_iff in E as [F G0].
  split; [now apply Z.ltb_lt in D|]. split.
  - apply Forall_forall. intros x I. rewrite forallb_forall in F.
    eapply native_arithmetic_eq_valid. now apply F.
  - eapply native_arithmetic_goal_valid; exact G0.
Qed.

(* The gate executes before any Builder state is created. Refused inputs
   cannot produce a partial arithmetic system, including an empty one. *)
Definition admitted_builder (C : context) depth cap (build : builder_procedure) : builder_procedure :=
  fun G Fs P => if List.length Fs <=? cap then
    if builder_inputs_admitted (c_sig C) G depth Fs P then build G Fs P else None
  else None.
Theorem admitted_builder_success : forall C depth cap build G Fs P s,
  admitted_builder C depth cap build G Fs P = Some s ->
  List.length Fs <= cap /\ builder_inputs_admitted (c_sig C) G depth Fs P = true /\
  build G Fs P = Some s.
Proof.
  intros C depth cap build G Fs P s E. unfold admitted_builder in E.
  destruct (List.length Fs <=? cap) eqn:B; [|discriminate].
  destruct (builder_inputs_admitted (c_sig C) G depth Fs P) eqn:A; [|discriminate].
  apply Nat.leb_le in B. auto.
Qed.
Theorem admitted_builder_invalid_refused : forall C depth cap build G Fs P,
  builder_inputs_admitted (c_sig C) G depth Fs P = false ->
  admitted_builder C depth cap build G Fs P = None.
Proof. intros. unfold admitted_builder. destruct (List.length Fs <=? cap); [now rewrite H|reflexivity]. Qed.
Theorem admitted_builder_budget_refused : forall C depth cap build G Fs P,
  cap < List.length Fs -> admitted_builder C depth cap build G Fs P = None.
Proof.
  intros. unfold admitted_builder. rewrite (proj2 (Nat.leb_gt _ _) H). reflexivity.
Qed.
Theorem admitted_builder_refines : forall C depth cap normal_fuel fuel build,
  builder_correspondence_at C normal_fuel fuel build ->
  builder_correspondence_at C normal_fuel fuel (admitted_builder C depth cap build).
Proof.
  intros C depth cap normal_fuel fuel build R G Fs P s E.
  apply admitted_builder_success in E as [_ [_ E]]. now apply R in E.
Qed.
Theorem admitted_builder_valid_result : forall C depth cap build G Fs P s,
  admitted_builder C depth cap build G Fs P = Some s ->
  Forall (fun F => Typing.valid (c_sig C) G F = true) Fs /\ Typing.valid (c_sig C) G P = true.
Proof.
  intros C depth cap build G Fs P s E. apply admitted_builder_success in E as [_ [A _]].
  apply builder_admission_sound in A as [_ A]. exact A.
Qed.

(* A successful admission requires every fact, not merely a valid prefix. *)
Lemma admitted_facts_member : forall sig G depth Fs P F,
  builder_inputs_admitted sig G depth Fs P = true -> In F Fs ->
  native_arithmetic_eq sig G depth F = true.
Proof.
  intros sig G depth Fs P F E I. unfold builder_inputs_admitted in E.
  apply andb_true_iff in E as [_ E]. apply andb_true_iff in E as [E _].
  rewrite forallb_forall in E. now apply E.
Qed.

Definition builder_admission_sig : nat -> option (list ty * ty) := fun _ => None.
Definition builder_admission_i8 := TInt 8 true.
Definition builder_admission_bool := TInt 1 false.
Definition builder_admission_open := PEq builder_admission_i8 (Var 0) (Lit 8 true 0%Z).
Definition builder_admission_bad_bool := PEq builder_admission_bool (Lit 1 false 2%Z) (Lit 1 false 0%Z).
Example builder_admission_free_refused :
  builder_inputs_admitted builder_admission_sig [] 10 [] builder_admission_open = false.
Proof. vm_compute. reflexivity. Qed.
Example builder_admission_bound_accepted :
  builder_inputs_admitted builder_admission_sig [builder_admission_i8] 10 [] builder_admission_open = true.
Proof. vm_compute. reflexivity. Qed.
Example builder_admission_wrong_binder_refused :
  builder_inputs_admitted builder_admission_sig [builder_admission_bool] 10 [] builder_admission_open = false.
Proof. vm_compute. reflexivity. Qed.
Example builder_admission_bad_literal_refused :
  builder_inputs_admitted builder_admission_sig [] 10 [builder_admission_bad_bool] PFalse = false.
Proof. vm_compute. reflexivity. Qed.
Example builder_admission_false_goal_allowed :
  builder_inputs_admitted builder_admission_sig [] 0 [] PFalse = true.
Proof. vm_compute. reflexivity. Qed.
Example builder_admission_false_fact_refused :
  builder_inputs_admitted builder_admission_sig [] 0 [PFalse] PFalse = false.
Proof. vm_compute. reflexivity. Qed.

Local Open Scope string_scope.
Definition builder_entry_source : list string := [
  "// The public Builder boundary is also used by proof producers. Do not rely";
  "// on a previous call to the proof checker to establish the typing contract.";
  "std::expected<void, CoreError> admit_arithmetic_equality(const Context& context, std::span<const Type> locals,";
  "                                                         const Proposition& proposition, const CoreLimits& limits) {";
  "    const auto* equality = std::get_if<Eq>(&proposition.node);";
  "    if (equality == nullptr || !equality->type.is_integer() || !is_supported(equality->type.integer_type())) {";
  "        return fail(""linear arithmetic requires a supported integer equality"");";
  "    }";
  "    auto lhs = type_of(context, locals, equality->lhs, limits);";
  "    if (!lhs) {";
  "        return std::unexpected(lhs.error());";
  "    }";
  "    if (!(*lhs == equality->type)) {";
  "        return fail(""the left arithmetic operand has the wrong type"");";
  "    }";
  "    auto rhs = type_of(context, locals, equality->rhs, limits);";
  "    if (!rhs) {";
  "        return std::unexpected(rhs.error());";
  "    }";
  "    if (!(*rhs == equality->type)) {";
  "        return fail(""the right arithmetic operand has the wrong type"");";
  "    }";
  "    return {};";
  "}";
  "";
  "} // namespace";
  "";
  "std::expected<ArithmeticSystem, CoreError> arithmetic_system(const Context& context, std::span<const Proposition> facts,";
  "                                                             const Proposition& goal, const CoreLimits& limits,";
  "                                                             std::span<const Type> locals) try {";
  "    if (facts.size() > limits.max_arithmetic_facts) {";
  "        return fail(""an arithmetic step uses more than "" + std::to_string(limits.max_arithmetic_facts) + "" facts"");";
  "    }";
  "    if (limits.max_term_depth == std::numeric_limits<std::uint32_t>::max()) {";
  "        return fail(""depth limit leaves no room for a checked successor"");";
  "    }";
  "    for (const Proposition& fact : facts) {";
  "        if (auto admitted = admit_arithmetic_equality(context, locals, fact, limits); !admitted) {";
  "            return std::unexpected(admitted.error());";
  "        }";
  "    }";
  "    if (!std::holds_alternative<Falsity>(goal.node)) {";
  "        if (auto admitted = admit_arithmetic_equality(context, locals, goal, limits); !admitted) {";
  "            return std::unexpected(admitted.error());";
  "        }";
  "    }";
  "    Builder builder(context, locals, limits);";
  "    for (const Proposition& fact : facts) {";
  "        if (auto added = builder.fact(fact); !added) {";
  "            return std::unexpected(added.error());";
  "        }";
  "    }";
  "    if (auto negated = builder.refuted(goal); !negated) {";
  "        return std::unexpected(negated.error());";
  "    }";
  "    return builder.take();";
  "} catch (const std::bad_variant_access&) {";
  "    return fail(""invalid variant in arithmetic input"");";
  "}";
  "";
  "} // namespace cppl::kernel"
].
Definition recognize_builder_entry src := lines_eqb src builder_entry_source.
Theorem builder_entry_source_exact : forall src,
  recognize_builder_entry src = true -> src = builder_entry_source.
Proof. intros src E. unfold recognize_builder_entry in E. now apply lines_eqb_exact in E. Qed.
Definition execute_builder_entry src C depth cap build : builder_procedure :=
  if recognize_builder_entry src then admitted_builder C depth cap build else fun _ _ _ => None.
Theorem execute_builder_entry_refines : forall src C depth cap normal_fuel fuel build G Fs P s,
  builder_correspondence_at C normal_fuel fuel build ->
  execute_builder_entry src C depth cap build G Fs P = Some s ->
  src = builder_entry_source /\
  Forall (fun F => Typing.valid (c_sig C) G F = true) Fs /\ Typing.valid (c_sig C) G P = true /\
  exists t, arithmetic_system_at (c_sig C) (c_body C) G normal_fuel fuel Fs P = Some t /\ system_equiv s t.
Proof.
  intros src C depth cap normal_fuel fuel build G Fs P s R E.
  unfold execute_builder_entry in E. destruct (recognize_builder_entry src) eqn:S; [|discriminate].
  split; [now apply builder_entry_source_exact|].
  pose proof (admitted_builder_valid_result C depth cap build G Fs P s E) as [F P0].
  split; [exact F|]. split; [exact P0|].
  apply admitted_builder_success in E as [_ [_ E]]. now apply R in E.
Qed.
