(* Resolve the syntactic demands at calls using the real receiver,
   transfer plan and operand positions of the source execution. *)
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
  NativeUnrBufferAccessDefaults NativeUnrBufferAccessEntry NativeUnrBufferAccessFieldCalls
  NativeUnrBufferAccessApplications NativeUnrBufferAccessTest NativeUnrBufferAccessSyntax NativeUnrBufferAccessTargets
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda NativeUnrBufferAccessRoles NativeUnrBufferAccessSpecial NativeUnrBufferAccessMaps NativeUnrBufferAccessNamed NativeUnrBufferAccessVectorEntry NativeUnrBufferAccessPayloadParent NativeUnrBufferAccessPayloadData NativeUnrBufferCountOrigin.
From CppL Require NativeUnrOrder NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrBufferUpdateDeclaration NativeUnrBufferOperandOrigin NativeUnrCalls NativeUnrArgumentPositions NativeUnrBufferFuel NativeUnrRunWithin NativeUnrBufferSwap NativeCxxCallPoints.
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

Module Trace := NativeUnrBufferOperandOrigin.

(* The public entry and its validator take the goal from an identified
   operand. A receiver call cannot select either free function. *)
Definition goal_entry k := Pos.eqb k 320 || Pos.eqb k 323.

Lemma receiver_number : forall k f, kernel_function k = Some f ->
  no_receiver f = false -> goal_entry k = false.
Proof.
  intros * Found Method. destruct (goal_entry k) eqn:Test; [|reflexivity].
  unfold goal_entry in Test. apply orb_true_iff in Test as [Eq|Eq];
    apply Pos.eqb_eq in Eq; subst k.
  - assert (Free : match kernel_function 320 with
      | Some g => no_receiver g = true | None => False end) by (vm_compute; reflexivity).
    rewrite Found in Free. congruence.
  - assert (Free : match kernel_function 323 with
      | Some g => no_receiver g = true | None => False end) by (vm_compute; reflexivity).
    rewrite Found in Free. congruence.
Qed.

Section Invocations.

Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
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
Local Abbreviation target := (method_object i a true).
Local Abbreviation state_ok := (matches z path i a).
Local Abbreviation comparative := (comparisons i a n).

Local Abbreviation actual := (observed z path i a n).
Definition body_with m j f (P : links -> Prop) :=
  forall s kind ls, fn_body f = Some s -> declared_kind f = Some kind ->
    W.statement (scope_of f) s = true -> walk (scope_of f) (fn_names j f) s = true ->
    named (scope_of f) ls -> state_ok (fn_names j f) ls -> P ls ->
    bound_result i a m (Text.body_in kernel_names kernel_global kernel_layout
      kernel_tables marks (scope_of f) kind s ls) (kind_result i a kind).

Definition parent_input j ls := j = 321%positive -> input_reference i ls "proof".
Definition invoked_body m j f :=
  body_with m j f (fun ls => parent_input j ls /\
    (goal_entry j = true -> exists p t,
      (if Pos.eqb j 320 then validation_slot i a path p else argument_slot i p) /\
      assoc "proposition" ls = Some (LRef t p))).
Definition shorter_bodies := forall m, m < n -> forall j f, kernel_function j = Some f ->
  invoked_body m j f.
Definition target_calls j := forall m, m < n -> forall f, kernel_function j = Some f ->
  body_with m j f (parent_input j).

Lemma other_calls : shorter_bodies -> forall j, goal_entry j = false -> target_calls j.
Proof.
  intros Resume j Other m Lt f Found s kind ls Source Kind Valid Use Params State Parent.
  apply (Resume m Lt j f Found s kind ls Source Kind Valid Use Params State).
  split; [exact Parent|congruence].
Qed.

Lemma named_invocation : forall m j f, named_body z path i a m j f -> invoked_body m j f.
Proof.
  intros * Run s kind ls Source Kind Valid Use Params State _.
  exact (Run s kind ls Source Kind Valid Use Params State).
Qed.

Lemma ordinary_invocation : forall m j f, body_with m j f (parent_input j) ->
  j <> 321%positive -> named_body z path i a m j f.
Proof.
  intros * Run Other s kind ls Source Kind Valid Use Params State.
  apply (Run s kind ls Source Kind Valid Use Params State). unfold parent_input. contradiction.
Qed.

Lemma passing_arguments : forall ns sc env k g es,
  state_ok ns env -> kernel_function k = Some g -> W.transfers sc k es = false ->
  passing_at sc ns k es = true -> forallb (W.expression sc) es = true ->
  (forall e, In e es -> W.expression sc e = true -> actual ns sc env e) ->
  operands_at (track:=Via path) z i a n (write_param k g) g sc env es.
Proof.
  intros * State Called Ordinary Pass Plain Each.
  eapply supply_actuals; [exact Called|exact Ordinary|exact State|exact Pass|].
  intros e Here. exact (Each e Here (proj1 (forallb_forall _ _) Plain _ Here)).
Qed.

Theorem invoke_free : forall ns sc env k g es, target_calls k ->
  state_ok ns env -> kernel_function k = Some g ->
  no_receiver g = true \/ fn_body g = None -> W.transfers sc k es = false ->
  passing_at sc ns k es = true -> forallb (W.expression sc) es = true ->
  (forall e, In e es -> W.expression sc e = true -> actual ns sc env e) ->
  runs (evaluated sc env (ECall (EFunction k) es)) (returns (ECall (EFunction k) es)).
Proof.
  intros * Resume State Called Free Ordinary Pass Plain Each.
  pose proof (passing_arguments _ _ _ _ _ _ State Called Ordinary Pass Plain Each) as Supply.
  eapply application_binding; [exact Called|exact Ordinary|exact Plain|exact Supply|].
  intros m Less rs Values Targets. unfold W.transfers in Ordinary.
  apply orb_false_iff in Ordinary as [Index _].
  destruct (ordinary_indices k (proj2 (negb_true_iff _) Index)) as [X Y].
  exact (free_names z path i a m k g rs Called X Y Free Values Targets (ordinary_invocation m k g (Resume m Less g Called) Y)).
Qed.

Theorem invoke_shared : forall ns j f env k es, target_calls k ->
  kernel_function j = Some f -> In (ECall (EFunction k) es) (function_expressions f) ->
  state_ok ns env -> known (scope_of f) env ->
  W.expression (scope_of f) (ECall (EFunction k) es) = true ->
  W.transfers (scope_of f) k es = true -> passing_at (scope_of f) ns k es = true ->
  (forall e, In e es -> W.expression (scope_of f) e = true -> actual ns (scope_of f) env e) ->
  runs (evaluated (scope_of f) env (ECall (EFunction k) es)) (returns (ECall (EFunction k) es)).
Proof.
  intros * Resume Found Here State Env Check Transfer Pass Each.
  unfold passing_at in Pass. rewrite Transfer in Pass.
  eapply transfer_identified; [exact Found|exact Here|exact Env|exact (shared_rights z path i a _ _ State Pass)|
    exact Check|exact Transfer| |].
  - intros e InE Plain. exact (observed_result z path i a n _ _ _ _ (Each e InE Plain)).
  - intros code slots args Selected Len ret K st G sigma Try.
    intros m Less g s kind ls Called Free Source Kind Checked Names Bound Shared Actual.
    apply (Resume _ Less _ Called s kind ls Source Kind Checked
      (function_demands _ _ _ Called Source) Names).
    + exact (planned_environment z path i a k g ls code slots Selected Free Names Bound Shared).
    + intros ->. exact (proof_parent (track:=Via path) i a z n _ _ _ _ _ _ _ _ _ _ Selected Len Try Called Actual).
Qed.

Lemma observed_object : forall ns sc env k (through : bool) obj, state_ok ns env ->
  actual ns sc env obj ->
  (if changes_self k then
    if through then match obj with EThis => has_authority ns "this" | _ => false end
    else direct_target ns obj else true) = true ->
  runs (object_program sc env obj through) (method_object i a (changes_self k)).
Proof.
  intros ns sc env k through obj State Get. destruct (changes_self k).
  - destruct through.
    + destruct obj; try discriminate. intro Own. apply this_object.
      exact (this_write z path i a _ _ State Own).
    + intro Own. unfold object_program. eapply bind_result; [exact (proj2 Get Own)|].
      intros u Right. now apply done_result.
  - intros _. apply object_borrow. exact (observed_result z path i a n _ _ _ _ Get).
Qed.

Theorem invoke_method : forall ns j f env obj through c k es, shorter_bodies ->
  kernel_function j = Some f -> In (ECall (EMethod obj through c k) es) (function_expressions f) ->
  state_ok ns env -> W.expression (scope_of f) (ECall (EMethod obj through c k) es) = true ->
  site_use (scope_of f) ns (ECall (EMethod obj through c k) es) = true ->
  (W.expression (scope_of f) obj = true -> actual ns (scope_of f) env obj) ->
  (forall e, In e es -> W.expression (scope_of f) e = true -> actual ns (scope_of f) env e) ->
  runs (evaluated (scope_of f) env (ECall (EMethod obj through c k) es))
    (returns (ECall (EMethod obj through c k) es)).
Proof.
  intros * Resume Found Here State Check Use Get Each.
  pose proof (captured_entry _ _ _ Found Here) as Form. cbn [expected_form] in Form.
  destruct (kernel_function k) as [g|] eqn:Called; [|discriminate Form].
  apply andb_prop in Form as [Number Method].
  apply negb_true_iff, orb_false_iff in Method as [Member _].
  apply andb_prop in Check as [Test Plain]. apply andb_prop in Use as [Both Pass].
  apply andb_prop in Both as [No Want]. apply negb_true_iff in No.
  pose proof (passing_arguments _ _ _ _ _ _ State Called No Pass Plain Each) as Supply.
  eapply method_application; [exact Found|exact Here|exact Called|
    exact (observed_object _ _ _ _ _ _ State (Get Test) Want)|exact Supply|].
  intros m Less p Read Right. exact (method_names z path i a m _ _ _ Called Member Right
    (ordinary_invocation m k g (other_calls Resume k (receiver_number _ _ Called Member) m Less g Called)
      (proj2 (ordinary_indices _ Number)))).
Qed.
End Invocations.
