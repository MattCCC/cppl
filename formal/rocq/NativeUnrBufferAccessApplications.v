(* Static call forms for all captured ordinary expressions, including
   member calls that first obtain the object through operator->. *)
From Stdlib Require Import List Bool Arith ZArith Relations String.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxPlatform
  NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferStack NativeUnrBufferEndpoint
  NativeUnrBufferSteps NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferGuarded NativeUnrBufferUnwind NativeUnrBufferVisible
  NativeUnrBufferOrigins NativeUnrBufferWorld NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessSteps NativeUnrBufferAccessControl
  NativeUnrBufferAccessPrograms NativeUnrBufferAccessGrant
  NativeCxxSyntax NativeCxxParser NativeCxxSemantics NativeCxxTyping NativeKernelEncoding NativeUnrBufferReview NativeUnrBufferProtection NativeUnrMarks NativeUnrBufferInput NativeUnrBufferCalls
  NativeUnrBufferAgreement NativeUnrBufferClosures NativeUnrBufferStructural NativeUnrBufferWholeStore
  NativeUnrBufferDecl NativeUnrBufferAccessMembers NativeUnrBufferAccessHandles
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferStatements NativeUnrBufferAccessBinding
  NativeUnrBufferAccessPlans NativeUnrBufferAccessNames NativeUnrBufferAccessOperands
  NativeUnrBufferControl NativeUnrBufferAccessFlow NativeUnrBufferAccessCleanup
  NativeUnrBufferExpressions NativeUnrBufferAccessLibrary NativeUnrBufferAccessBuiltins NativeUnrBufferAccessFields NativeUnrBufferAccessConstructors NativeUnrBufferAccessGuard NativeCxxOrder
  NativeUnrBufferAccessIndirect NativeUnrBufferAccessSelfReturn NativeUnrBufferAccessRoute
  NativeUnrBufferAccessLocals NativeUnrBufferAccessVisit NativeUnrBufferAccessDispatch
  NativeUnrBufferAccessDefaults NativeUnrBufferAccessEntry NativeUnrBufferAccessFieldCalls.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Local Abbreviation enter := (NativeUnrHost.entered captured).
Local Abbreviation open := (NativeUnrHost.opened captured).
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Module W := NativeUnrBufferWholeUses.
Module A := NativeUnrBufferAccessArithmetic.
Module Survey := NativeUnrMarksSurvey.
Module Args := NativeUnrArgumentPositions.
Module D := NativeUnrBufferUpdateDeclaration.
#[local] Instance policy : reference_policy := SeparateMembers.

Definition ordinary_number j := negb (Pos.eqb j 320 || Pos.eqb j 321).
Definition expected_form e :=
  match e with
  | ECall (EFunction j) _ =>
      match kernel_function j with
      | None => false
      | Some f => no_receiver f || initializing f ||
          match fn_body f with None => true | Some _ => false end
      end
  | ECall (EMethod _ _ _ j) _ =>
      match kernel_function j with
      | None => false
      | Some f => ordinary_number j && negb (no_receiver f || initializing f)
      end
  | _ => true end.
Lemma known_entries : forallb (fun jf => at_heap_level (snd jf) ||
  forallb expected_form (function_expressions (snd jf))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Theorem captured_entry : forall j f e, kernel_function j = Some f ->
  In e (function_expressions f) -> expected_form e = true.
Proof.
  intros * Found Here. destruct (W.function_uses _ _ Found) as [Member _].
  pose proof (proj1 (forallb_forall _ _) known_entries _ Member) as Check.
  cbn [snd] in Check. unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [g|]; [|discriminate].
  destruct (at_heap_level g) eqn:Client; [discriminate|]. injection Found as ->.
  rewrite Client in Check. exact (proj1 (forallb_forall _ _) Check _ Here).
Qed.

Lemma ordinary_indices : forall j, ordinary_number j = true ->
  j <> 320%positive /\ j <> 321%positive.
Proof.
  intros j H. unfold ordinary_number in H. apply negb_true_iff, orb_false_iff in H as [X Y].
  split; now apply Pos.eqb_neq.
Qed.

Section Applications.
Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation safe := (protects i a n).
Local Abbreviation results := (permitted_value i a).
Local Abbreviation gives := (permitted_result i a).
Local Abbreviation writes := (write_place i a).
Local Abbreviation runs := (delivers i a n).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).
Local Abbreviation held := (handle i z).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation regular := (@respects stack_only unobserved _).
Local Abbreviation named := (parameters z i a).
Local Abbreviation mutable := (A.write_target i a).
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation returns := (call_result i a).
Local Abbreviation initial := (Text.init_value kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation known := (locals z i a).
Local Abbreviation actuals := (Survey.call_arguments kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation required := (requested i a).
Local Abbreviation conforms := (function_result i a).
Local Abbreviation claims := (A.write_target i a).
Definition supplied_at needs f d r := gives r /\
  forall p, nth_error (fn_params f) d = Some p -> needs_target i a needs p r.

Lemma supply : forall needs f rs, Args.positions (supplied_at needs f) 0 rs ->
  Forall gives rs /\ required needs f rs.
Proof.
  intros * All. split.
  - apply Forall_forall. intros r H. apply In_nth_error in H as [d At].
    exact (proj1 (Args.at_position _ _ _ _ _ All At)).
  - intros d p r Param At. destruct (Args.at_position _ _ _ _ _ All At) as [Good Target].
    exact (conj Good (Target _ Param)).
Qed.

Definition operands_at needs f sc env es :=
  forall d e, nth_error (call_arguments env es) d = Some e ->
    runs (evaluated sc env e) (supplied_at needs f d).

Lemma supplied_units : forall needs f sc env es code modes (k : list rv -> L.prog rv) Q,
  operands_at needs f sc env es ->
  (forall rs, List.length rs = List.length (call_arguments env es) ->
    Args.positions (supplied_at needs f) 0 rs -> runs (k rs) Q) ->
  runs (Text.parameter_units kernel_layout marks code modes (Text.roles_in (Text.drops_self env)
    (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
    (evaluated sc env) es) k) Q.
Proof.
  intros * Each Enter.
  eapply permitted_units; [exact Each| | |exact Enter].
  - intros d r Value. exact (proj1 Value).
  - intros d v Value. split; [exact Value|]. intros p At Need Ref q Bad. discriminate.
Qed.

Theorem application_binding : forall sc env j f es needs, kernel_function j = Some f ->
  W.transfers sc j es = false -> forallb (W.expression sc) es = true ->
  operands_at needs f sc env es ->
  (forall m, m < n -> forall rs, Forall gives rs -> required needs f rs ->
    bound_result i a m (Text.run_function kernel_names kernel_global kernel_layout
      kernel_tables marks 0%N f rs) (conforms f)) ->
  runs (evaluated sc env (ECall (EFunction j) es)) (returns (ECall (EFunction j) es)).
Proof.
  intros * Found Ordinary Plain Each Resume.
  rewrite (proj1 (result_of_call _ _ _ _ es Found)). unfold evaluated. cbn [Text.eval].
  rewrite (plain_code _ _ _ _ Plain). eapply supplied_units; [exact Each|].
  intros rs _ All. destruct (supply _ _ _ All) as [Values Targets].
  apply (shorter_entry z i a n _ _ _ _ Found). intros m Less.
  exact (Resume m Less rs Values Targets).
Qed.

Theorem free_application : forall sc env j f es needs, kernel_function j = Some f ->
  W.transfers sc j es = false -> forallb (W.expression sc) es = true ->
  no_receiver f = true \/ fn_body f = None ->
  operands_at needs f sc env es -> (forall m, m < n -> body_at z i a m needs f []) ->
  runs (evaluated sc env (ECall (EFunction j) es)) (returns (ECall (EFunction j) es)).
Proof.
  intros * Found Ordinary Plain Free Each Resume.
  pose proof Ordinary as PlainCall. unfold W.transfers in Ordinary.
  apply orb_false_iff in Ordinary as [Index _].
  destruct (ordinary_indices j (proj2 (negb_true_iff _) Index)) as [X Y].
  eapply application_binding; [exact Found|exact PlainCall|exact Plain|exact Each|].
  intros m Less rs Values Targets.
  destruct Free as [Free|Empty].
  - exact (free_entry z i a m _ _ _ _ Found X Y Free Values Targets (Resume m Less)).
  - exact (missing_body z i a m _ _ _ Found Empty Values).
Qed.

Lemma check_object : forall c j r args Q, gives r -> runs (Text.call j (r :: args)) Q ->
  runs (Text.call_member c j r args) Q.
Proof.
  intros * Good Run. unfold Text.call_member. eapply bind_result with (P:=results).
  - destruct r; [apply done_result|apply peek_result|apply peek_result, writable_read]; exact Good.
  - intros v _. destruct v; try apply fault_result.
    destruct (Pos.eqb _ _); [exact Run|apply fault_result].
Qed.

Definition method_object own r := gives r /\ (own = true -> claims r).
Definition object_program sc env obj (through : bool) :=
  L.sequel (evaluated sc env obj) (fun r =>
    if through then Text.arrow (arrows kernel_tables) r else L.done r).

Lemma object_borrow : forall sc env obj through, runs (evaluated sc env obj) gives ->
  runs (object_program sc env obj through) (method_object false).
Proof.
  intros * Get. unfold object_program. eapply bind_result; [exact Get|]. intros r Good.
  destruct through.
  - eapply widen_result; [apply arrow_reference; exact Good|].
    intros q Read. split; [now apply reference_gives|discriminate].
  - apply done_result. split; [exact Good|discriminate].
Qed.

Lemma this_object : forall sc env, (forall p, Text.this_place env = Some p -> writes p) ->
  runs (object_program sc env EThis true) (method_object true).
Proof.
  intros * Here. unfold object_program, evaluated. cbn [Text.eval].
  destruct (Text.this_place env) as [p|] eqn:At; [|apply fault_result].
  change (runs (L.done (RLoc p)) (method_object true)).
  apply done_result. split; [apply writable_read; now apply Here|].
  intros _ q Eq. injection Eq as <-. now apply Here.
Qed.

Theorem method_application : forall j f obj through c es k g sc env needs own,
  kernel_function j = Some f -> In (ECall (EMethod obj through c k) es) (function_expressions f) ->
  kernel_function k = Some g ->
  runs (object_program sc env obj through) (method_object own) -> operands_at needs g sc env es ->
  (forall m, m < n -> forall p, reads p -> (own = true -> writes p) ->
    body_at z i a m needs g (receiver_env p)) ->
  runs (evaluated sc env (ECall (EMethod obj through c k) es))
    (returns (ECall (EMethod obj through c k) es)).
Proof.
  intros * Found Here Called Object Each Resume.
  pose proof (captured_entry _ _ _ Found Here) as Form. cbn [expected_form] in Form.
  rewrite Called in Form. apply andb_prop in Form as [Number Member].
  destruct (ordinary_indices _ Number) as [X Y].
  apply negb_true_iff, orb_false_iff in Member as [Method Plain].
  rewrite (proj2 (result_of_call _ _ _ _ es Called) obj through c).
  enough (Call : runs (L.sequel (object_program sc env obj through)
    (fun r => Text.parameter_units kernel_layout marks None
       (modes_for (param_kinds kernel_tables) k (call_arguments env es))
       (Text.roles_in (Text.drops_self env)
         (Text.rests kernel_names kernel_global kernel_layout kernel_tables sc env)
         (evaluated sc env) es) (Text.call_member c k r))) (conforms g))
    by (destruct through; exact Call).
  eapply bind_result; [exact Object|]. intros r [Good Right].
  eapply supplied_units; [exact Each|]. intros rs _ All.
  destruct (supply _ _ _ All) as [Values Targets]. apply check_object; [exact Good|].
  apply (shorter_entry z i a n _ _ _ _ Called). intros m Less.
  exact (receiver_entry z i a m _ _ _ _ _ _ Called X Y Method Plain Good Right Values Targets (Resume m Less)).
Qed.
End Applications.
