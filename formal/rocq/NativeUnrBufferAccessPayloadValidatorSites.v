(* The declarations supplying the third argument of validate_proposition
   are fixed by the captured call sites. Projected arguments transfer
   the source of their selector. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrMarks
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferStack NativeUnrBufferReview NativeUnrBufferDirect NativeUnrBufferPermissions
  NativeUnrBufferDistance NativeUnrBufferAccessPrograms NativeUnrBufferBindings NativeUnrBufferAccessBinding
  NativeUnrBufferAccessDispatch NativeUnrBufferAccessPlans NativeUnrBufferAccessContext
  NativeUnrBufferAccessRoles NativeUnrBufferAccessSyntax NativeUnrBufferAccessSelfReturn
  NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferCountOrigin
  NativeUnrBufferAccessPayloadAssembly NativeUnrBufferAccessPayloadSites NativeUnrBufferAccessPayloadParent
  NativeUnrBufferAccessPayloadPush NativeUnrBufferAccessPayloadValidator
  NativeUnrBufferAccessPayloadData NativeUnrBufferAccessPayloadValidation
  NativeUnrBufferAccessNamed NativeUnrBufferAccessApplications NativeUnrBufferAccessTargets.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses NativeUnrArgumentPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
#[local] Instance policy : reference_policy := SeparateMembers.


Definition validator_field e :=
  match e with
  | EUn UDeref (EArrow (EId x []) f) =>
      negb (W.named check_scope x) && negb (String.eqb x "std::is_same_v") &&
      negb (iterator_here marks check_scope (EId x [])) &&
      match intern kernel_names f with
      | Some _ => negb (member_of f (reference_fields kernel_tables))
      | None => false
      end
  | _ => true
  end.

Definition validator_call (j : positive) e :=
  match e with
  | ECall (EFunction k) es =>
    negb (Pos.eqb k 320) ||
    ((Pos.eqb j 320 || Pos.eqb j 321 || Pos.eqb j 323) &&
      match nth_error es 2 with Some x => validator_field x | None => false end)
  | _ => true
  end.

Lemma validator_sites : forall j f es e, kernel_function j = Some f ->
  In (ECall (EFunction 320) es) (function_expressions f) -> nth_error es 2 = Some e ->
  scope_of f = check_scope /\ validator_field e = true.
Proof.
  assert (All : forallb (fun jf => forallb (validator_call (fst jf))
    (function_expressions (snd jf))) kernel_functions = true) by (vm_compute; reflexivity).
  intros * Found Here At.
  pose proof (proj1 (forallb_forall _ _) All _ (proj1 (W.function_uses _ _ Found))) as Calls.
  pose proof (proj1 (forallb_forall _ _) Calls _ Here) as Test.
  unfold validator_call in Test. rewrite Pos.eqb_refl in Test. cbn [negb orb fst] in Test.
  rewrite At in Test.
  apply andb_prop in Test as [Caller Field]. split; [|exact Field].
  repeat rewrite orb_true_iff in Caller. repeat rewrite Pos.eqb_eq in Caller.
  assert (Scope : option_map scope_of (kernel_function j) = Some check_scope).
  { destruct Caller as [[-> | ->] | ->]; vm_compute; reflexivity. }
  rewrite Found in Scope.
  exact (f_equal (fun z => match z with Some sc => sc | None => check_scope end) Scope).
Qed.

Lemma selected_field : forall x f,
  validator_field (EUn UDeref (EArrow (EId x []) f)) = true ->
  W.named check_scope x = false /\ exists g, arrow_site x f g.
Proof.
  intros * Test. unfold validator_field in Test.
  apply andb_prop in Test as [Names Field].
  apply andb_prop in Names as [Names Plain]. apply andb_prop in Names as [Ordinary Special].
  destruct (intern kernel_names f) as [g|] eqn:Found; [|discriminate].
  split; [now apply negb_true_iff|]. exists g.
  exact (conj (proj1 (negb_true_iff _) Special) (conj (proj1 (negb_true_iff _) Plain)
    (conj Found (proj1 (negb_true_iff _) Field)))).
Qed.

Inductive validation_source (i : invocation) (a : nat) (path : path_edge) (env : links) (es : list expr) : Prop :=
| PublicGoal : nth_error es 2 = Some (EId "proposition" []) ->
    input_reference i env "proposition" -> validation_source i a path env es
| ArithmeticFact : nth_error es 2 = Some fact_term ->
    input_reference i env "fact" -> validation_source i a path env es
| ProjectedGoal : forall p x f,
    nth_error es 2 = Some (EUn UDeref (EArrow (EId x []) f)) ->
    validation_pointer i a path p env x ->
    validation_source i a path env es.

Section Sites.
Variable z : O.ghost * drawing.
Variable path : path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation actual := (observed z path i a n).

Theorem invoke_validator : forall ns j f env es,
  linear i z path -> validation_body z path i a n -> validation_source i a path env es ->
  kernel_function j = Some f -> In (ECall (EFunction 320) es) (function_expressions f) ->
  matches z path i a ns env -> locals z i a (scope_of f) env ->
  W.expression (scope_of f) (ECall (EFunction 320) es) = true ->
  passing_at (scope_of f) ns 320 es = true ->
  (forall e, In e es -> W.expression (scope_of f) e = true -> actual ns (scope_of f) env e) ->
  runs (evaluated (scope_of f) env (ECall (EFunction 320) es))
    (call_result i a (ECall (EFunction 320) es)).
Proof.
  intros * Whole Resume Source Found Here State Env Check Pass Each.
  assert (Transfer : W.transfers (scope_of f) 320 es = true) by reflexivity.
  unfold passing_at in Pass. rewrite Transfer in Pass.
  eapply transfer_validator; [exact Found|exact Here|exact Env|exact (shared_rights z path i a _ _ State Pass)|
    exact Check| | |exact Resume].
  - intros e InE Plain. exact (observed_result z path i a n _ _ _ _ (Each e InE Plain)).
  - intros e At. destruct (validator_sites _ _ _ _ Found Here At) as [Scope Field].
    rewrite Scope in Env |- *. destruct Source as [Goal Proof|Fact Proof|p x g Arg Pointer].
    + rewrite Goal in At. injection At as <-. exact (public_operand z path i a n env Proof Env).
    + rewrite Fact in At. injection At as <-. split; [reflexivity|].
      eapply widen_result; [exact (fact_operand z path i a n env Proof)|].
      intros [v|q|q] Arg; try contradiction. exact (conj (proj1 Arg) (or_introl (proj2 Arg))).
    + rewrite Arg in At. injection At as <-. destruct (selected_field _ _ Field) as [Name [h Site]].
      exact (recursive_operand z path i a n env p x g h Whole Env Pointer Name Site).
Qed.

(* The same captured projections feed the two validator binder pushes
   and the type arguments in the branch and transport checks. *)
Theorem push_validation_field : forall env p x f obj,
  In [EArrow (EId x []) f] (flat_map pushed kernel_functions) ->
  W.direct check_scope obj = true -> linear i z path -> locals z i a check_scope env ->
  validation_pointer i a path p env x ->
  runs (evaluated check_scope env (ECall (EMember obj "push_back") [EArrow (EId x []) f]))
    (permitted_result i a).
Proof.
  intros * Site Direct Whole Known Pointer.
  apply validation_push; [exact Whole|exact Known|exact Direct|reflexivity|].
  rewrite pushed_terms in Site.
  destruct Site as [H|[H|[H|[H|[H|[H|[H|[]]]]]]]]; try discriminate H; injection H as <- <-.
  3-4: apply (validation_arrow _ _ _ _ _ env p _ _ F_type Whole Known Pointer);
    [reflexivity|repeat split; reflexivity].
  all: apply (validation_arrow _ _ _ _ _ env p _ _ F_binder Whole Known Pointer);
    [reflexivity|repeat split; reflexivity].
Qed.

Theorem push_input_field : forall env p x f obj,
  In [EArrow (EId x []) f] (flat_map pushed kernel_functions) ->
  W.direct check_scope obj = true -> linear i z path -> locals z i a check_scope env ->
  argument_slot i p -> pointer_local (on_path path) p env x ->
  runs (evaluated check_scope env (ECall (EMember obj "push_back") [EArrow (EId x []) f]))
    (permitted_result i a).
Proof.
  intros * Site Direct Whole Known Part Pointer.
  exact (push_validation_field env p x f obj Site Direct Whole Known (input_pointer _ _ _ _ _ _ Part Pointer)).
Qed.
End Sites.
