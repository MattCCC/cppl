(* Induction over source expressions. The only assignment through an
   iterator is checked together with the structured binding and update
   that keep its iterator live. All other destinations are named. *)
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
  NativeUnrBufferAccessContext NativeUnrBufferAccessLaunch NativeUnrBufferAccessLambda NativeUnrBufferAccessRoles NativeUnrBufferAccessSpecial NativeUnrBufferAccessMaps NativeUnrBufferAccessNamed NativeUnrBufferAccessVectorEntry NativeUnrBufferAccessInvocations NativeUnrBufferAccessConstruction
  NativeUnrBufferAccessStar NativeUnrBufferAccessSubscript NativeUnrBufferAccessProjection NativeUnrBufferAccessCaptured NativeUnrBufferAccessIdentifiers NativeCxxInduction.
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


Lemma client_function : forall j f, kernel_function j = Some f -> at_heap_level f = false.
Proof.
  intros * Found. unfold kernel_function in Found.
  destruct (table_lookup _ kernel_functions) as [g|]; [|discriminate].
  destruct (at_heap_level g) eqn:Test; [discriminate|]. injection Found as ->. exact Test.
Qed.

Lemma ordinary_destinations : forall j f es, kernel_function j = Some f -> is_accumulate j = false ->
  incl es (function_expressions f) -> Forall (fun e => In e (function_expressions f) /\ named_destination e = true) es.
Proof.
  intros * Found Away Sub. apply Forall_forall. intros e H.
  pose proof (Sub _ H) as Here. split; [exact Here|].
  unfold named_destination. destruct (destination e) as [obj|] eqn:Place; [|reflexivity].
  destruct (destination_name _ _ _ _ Found Here Place) as [(x & slot & Name)|[Eq _]].
  - destruct obj; first [reflexivity|discriminate Name].
  - congruence.
Qed.

(* The clients that may validate a goal are exactly the validator,
   the recursive checker and the public entry. All unselected expressions
   in these bodies still use the ordinary expression induction. *)
Definition goal_client j := goal_entry j || Pos.eqb j 321.
Lemma client_sites : forallb (fun jf => at_heap_level (snd jf) || goal_client (fst jf) ||
    forallb independent_term (function_expressions (snd jf))) kernel_functions = true.
Proof. vm_compute. reflexivity. Qed.

Lemma ordinary_source : forall j f es, kernel_function j = Some f -> is_accumulate j = false ->
  goal_client j = false -> incl es (function_expressions f) -> source_part f es.
Proof.
  intros * Found Away Others Sub.
  pose proof (proj1 (forallb_forall _ _) client_sites _
    (proj1 (W.function_uses _ _ Found))) as Check.
  cbn [snd fst] in Check. rewrite (client_function _ _ Found),Others in Check.
  pose proof (ordinary_destinations _ _ _ Found Away Sub) as Places.
  apply Forall_forall. intros e H.
  destruct (proj1 (Forall_forall _ _) Places e H) as [Here Plain].
  split; [exact Here|]. apply andb_true_iff. split; [exact Plain|].
  exact (proj1 (forallb_forall _ _) Check e Here).
Qed.

Lemma site_head : forall f e, source_term f e -> source_site f e.
Proof. intros f [] Part; exact (Forall_inv Part). Qed.

Fixpoint listed (es : list expr) :=
  match es with [] => [] | e::es => expressions e ++ listed es end.
Definition examined sc ns := fix all (es : list expr) :=
  match es with [] => true | e::es => examine sc ns e && all es end.

Lemma demand_write : forall sc ns e obj, named_destination e = true ->
  destination e = Some obj -> site_use sc ns e = true -> direct_target ns obj = true.
Proof.
  intros * Plain Target Use. destruct e; try discriminate Target.
  - destruct u; try discriminate Target; injection Target as <-; destruct e;
      first [discriminate Plain|exact Use].
  - injection Target as <-. destruct e1; first [discriminate Plain|exact Use].
  - injection Target as <-. destruct e1; first [discriminate Plain|exact Use].
Qed.

Section Evaluation.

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

Variable j : positive.
Variable f : func.
Variable ns : names_at.
Variable env : links.
Local Abbreviation sc := (scope_of f).
Local Abbreviation actual := (observed z path i a n ns sc env).
Local Abbreviation run := (evaluated sc env).
Hypothesis Found : kernel_function j = Some f.
Hypothesis Linear : Trace.linear i z path.
Hypothesis Calls : comparative.
Hypothesis NoMap : ~ prior_row_map z i a.
Hypothesis State : state_ok ns env.
Hypothesis Env : known sc env.
Hypothesis Functions : callbacks z path i a env.
Hypothesis Resume : shorter_bodies z path i a n.
Hypothesis Fields : shorter_initializers z path i a n.
Hypothesis Blocks : shorter_blocks z path i a n.

Definition traced e := source_term f e -> examine sc ns e = true ->
  W.expression sc e = true -> actual e.
Definition checked_expression e := traced e /\
  match e with EMember obj _ | EArrow obj _ | EMethod obj _ _ _ => traced obj | _ => True end.

Lemma complete_result : forall e, W.expression sc e = true ->
  dependencies z path i a n sc env e -> runs (run e) (returns e) -> actual e.
Proof.
  intros * Plain Parts Get. split; [exact Get|]. intro Want.
  exact (direct_result z path i a n _ _ _ _ Linear Calls State Env Plain Want Parts).
Qed.

Lemma children : forall es, Forall checked_expression es ->
  source_part f (listed es) -> examined sc ns es = true ->
  forall e, In e es -> source_term f e /\ examine sc ns e = true /\
    (W.expression sc e = true -> actual e).
Proof.
  intros es Good. induction Good as [|u us [Head _] Tail IH]; intros Part Test e Here; [contradiction|].
  apply andb_prop in Test as [First Rest]. apply Forall_app in Part as [One More].
  destruct Here as [<-|H].
  - exact (conj One (conj First (Head One First))).
  - exact (IH More Rest _ H).
Qed.

Lemma child_values : forall es, Forall checked_expression es ->
  source_part f (listed es) -> examined sc ns es = true ->
  forallb (W.expression sc) es = true ->
  forall e, In e es -> runs (run e) gives.
Proof.
  intros * Good Part Test Plain e Here.
  pose proof (proj2 (proj2 (children es Good Part Test e Here))) as Get.
  exact (observed_result z path i a n _ _ _ _ (Get (proj1 (forallb_forall _ _) Plain _ Here))).
Qed.

Lemma materialized_at : forall e,
  (direct_target ns e = true -> materialized e = true) -> runs (run e) (returns e) -> actual e.
Proof.
  intros * Temp Get. split; [exact Get|]. intro Want.
  apply materialized_target; [exact (Temp Want)|exact Get].
Qed.

Lemma call_result_at : forall fn es, checked_expression fn -> Forall checked_expression es ->
  traced (ECall fn es).
Proof.
  intros fn es [_ Base] Values Part Test Plain.
  destruct (site_head _ _ Part) as [Here Site].
  apply andb_prop in Site as [_ Unselected].
  apply Forall_inv_tail in Part. apply andb_prop in Test as [Use Check].
  destruct fn; try solve [split; [apply fault_result|discriminate]].
  - apply andb_prop in Plain as [Head All].
    pose proof (children es Values Part Check) as Child.
    assert (Each : forall e, In e es -> actual e).
    { intros e H. exact (proj2 (proj2 (Child e H)) (proj1 (forallb_forall _ _) All _ H)). }
    split.
    + eapply identifier_call; [exact Found|exact Here|exact State|exact Env|exact Functions|
        exact Blocks| |exact All|exact Use|exact Each].
      intros cap ps t body H. destruct (Child _ H) as [Sub [Lambda _]].
      split; [exact Sub|exact (proj2 (andb_prop _ _ Lambda))].
    + intros Want. eapply direct_result; [exact Linear|exact Calls|exact State|exact Env| |exact Want|].
      * exact (proj2 (andb_true_iff _ _) (conj Head All)).
      * exact (move_child z path i a n _ _ _ _ _ _ Use Each).
  - apply Forall_app in Part as [Obj Sub]. apply andb_prop in Check as [Seen More].
    pose proof (children es Values Sub More) as Child. split; [|discriminate].
    eapply member_dispatch; [exact Found|exact Here|exact Calls|exact Env|exact Plain|
      exact Use|exact (Base Obj Seen)|].
    intros e H. exact (proj2 (proj2 (Child e H))).
  - apply Forall_app in Part as [Obj Sub]. apply andb_prop in Check as [Seen More].
    apply andb_prop in Plain as [Object All]. split; [|discriminate].
    eapply arrow_method; [exact Found|exact Here|exact Calls|
      exact (observed_result z path i a n _ _ _ _ (Base Obj Seen Object))|
      exact (child_values _ Values Sub More All)].
  - pose proof (children es Values Part Check) as Child. apply materialized_at; [trivial|].
    apply negb_true_iff in Unselected.
    eapply invoke_function; [exact (other_calls z path i a n Resume _ Unselected)|
      exact Fields|exact Found|exact Here|exact State|
      exact Env|exact Plain|exact Use|].
    intros e H. exact (proj2 (proj2 (Child e H))).
  - apply Forall_app in Part as [Obj Sub]. apply andb_prop in Check as [Seen More].
    pose proof (children es Values Sub More) as Child. split; [|discriminate].
    eapply invoke_method; [exact Resume|exact Found|exact Here|exact State|exact Plain|
      exact Use|exact (Base Obj Seen)|].
    intros e H. exact (proj2 (proj2 (Child e H))).
Qed.

Lemma unary_result_at : forall op x, traced x -> traced (EUn op x).
Proof.
  intros op x Child Part Test Plain.
  destruct (site_head _ _ Part) as [Here Site]. apply andb_prop in Site as [Ordinary _].
  apply Forall_inv_tail in Part.
  apply andb_prop in Test as [Use Check]. pose proof (Child Part Check Plain) as Get.
  apply complete_result; [exact Plain|exact I|].
  destruct op.
  all: try solve [apply A.unary_expression_result; [discriminate|
    exact (observed_result z path i a n _ _ _ _ Get)]].
  1: { exact (star_dispatch_at z path i a n _ _ _ _ _ Found Here Calls NoMap Env Plain). }
  all: apply A.unary_expression_result; [discriminate|];
    eapply update_position; [exact Get|];
    eapply demand_write; [exact Ordinary|reflexivity|exact Use].
Qed.

Lemma pair_at : forall l r, traced l -> traced r ->
  source_part f (expressions l ++ expressions r) ->
  examine sc ns l && examine sc ns r = true ->
  W.expression sc l && W.expression sc r = true ->
  actual l /\ runs (run r) gives.
Proof.
  intros * Left Right Part Test Plain.
  apply Forall_app in Part as [P Q]. apply andb_prop in Test as [X Y].
  apply andb_prop in Plain as [A B]. split; [exact (Left P X A)|].
  exact (observed_result z path i a n _ _ _ _ (Right Q Y B)).
Qed.

Theorem expression_induction : forall e, checked_expression e.
Proof.
  apply (expr_cases checked_expression (fun _ => True) (fun _ => True) (fun _ => True)).
  all: try solve [intros; exact I].
  - intros z' suf. split; [|exact I]. intros _ _ _. split; [apply integer_expression|discriminate].
  - intro b. split; [|exact I]. intros _ _ _. split; [|discriminate].
    apply done_result, O.every_leaf; [reflexivity|exact I].
  - intro s. split; [|exact I]. intros _ _ _. split; [|discriminate].
    unfold evaluated. cbn [Text.eval]. eapply bind_result; [apply acquire_result|].
    intros _ _. apply done_result, O.every_leaf; [reflexivity|exact I].
  - intro c. split; [|exact I]. intros _ _ _. split; [|discriminate].
    apply done_result, O.every_leaf; [reflexivity|exact I].
  - split; [|exact I]. intros _ _ _. split; [|discriminate].
    apply done_result, O.every_leaf; [reflexivity|exact I].
  - split; [|exact I]. intros _ _ _. split; [apply this_result; exact Env|discriminate].
  - intros x ts. split; [|exact I]. intros _ _ Plain.
    apply complete_result; [exact Plain|exact I|].
    apply NativeUnrBufferAccessNames.identifier_result; [exact Env|now apply negb_true_iff].
  - intros obj name [Get _]. split; [|exact Get]. intros Part Test Plain.
    apply complete_result; [exact Plain|exact I|]. apply member_expression.
    exact (observed_result z path i a n _ _ _ _
      (Get (Forall_inv_tail Part) (proj2 (andb_prop _ _ Test)) Plain)).
  - intros obj name [Get _]. split; [|exact Get]. intros Part Test Plain.
    split; [|discriminate]. apply arrow_expression.
    exact (observed_result z path i a n _ _ _ _
      (Get (Forall_inv_tail Part) (proj2 (andb_prop _ _ Test)) Plain)).
  - intros obj key [Base _] [Key _]. split; [|exact I]. intros Part Test Plain.
    apply Forall_inv_tail, Forall_app in Part as [P Q].
    apply andb_prop in Test as [_ Both]. apply andb_prop in Both as [X Y].
    apply complete_result; [exact Plain| |].
    + exact (observed_result z path i a n _ _ _ _ (Key Q Y (proj2 (andb_prop _ _ Plain)))).
    + exact (subscript_dispatch z path i a n _ _ _ _ _ Calls NoMap Env Plain (Base P X) (Key Q Y)).
  - intros fn es Call Values. split; [exact (call_result_at _ _ Call Values)|exact I].
  - intros t es Values. split; [|exact I]. intros Part Test Plain. apply materialized_at; [trivial|].
    apply braced_prvalue. exact (child_values es Values (Forall_inv_tail Part)
      (proj2 (andb_prop _ _ Test)) Plain).
  - intros es Values. split; [|exact I]. intros Part Test Plain. split; [|discriminate].
    apply list_result. exact (child_values es Values (Forall_inv_tail Part)
      (proj2 (andb_prop _ _ Test)) Plain).
  - intros op x [Get _]. split; [exact (unary_result_at _ _ Get)|exact I].
  - intros op l r [Left _] [Right _]. split; [|exact I]. intros Part Test Plain.
    destruct (pair_at _ _ Left Right (Forall_inv_tail Part) (proj2 (andb_prop _ _ Test)) Plain)
      as [Get Arg]. split; [|discriminate]. apply A.binary_expression_result;
      [exact (observed_result z path i a n _ _ _ _ Get)|exact Arg].
  - intros l r [Left _] [Right _]. split; [|exact I]. intros Part Test Plain.
    apply andb_prop in Test as [Use Check].
    destruct (pair_at _ _ Left Right (Forall_inv_tail Part) Check Plain) as [Get Arg].
    split; [|discriminate]. apply assignment_expression; [|exact Arg].
    eapply update_position; [exact Get|].
    exact (demand_write sc ns _ _ (proj1 (andb_prop _ _ (proj2 (site_head _ _ Part)))) eq_refl Use).
  - intros op l r [Left _] [Right _]. split; [|exact I]. intros Part Test Plain.
    apply andb_prop in Test as [Use Check].
    destruct (pair_at _ _ Left Right (Forall_inv_tail Part) Check Plain) as [Get Arg].
    split; [|discriminate]. apply A.compound_expression_result; [|exact Arg].
    eapply update_position; [exact Get|].
    exact (demand_write sc ns _ _ (proj1 (andb_prop _ _ (proj2 (site_head _ _ Part)))) eq_refl Use).
  - intros c l r [Cond _] [Left _] [Right _]. split; [|exact I]. intros Part Test Plain.
    apply Forall_inv_tail, Forall_app in Part as [C Rest]. apply Forall_app in Rest as [P Q].
    apply andb_prop in Test as [_ Test]. apply andb_prop in Test as [D Y]. apply andb_prop in D as [E X].
    apply andb_prop in Plain as [G H]. apply andb_prop in G as [J L].
    split; [|discriminate]. apply conditional_result.
    + exact (observed_result z path i a n _ _ _ _ (Cond C E J)).
    + exact (observed_result z path i a n _ _ _ _ (Left P X L)).
    + exact (observed_result z path i a n _ _ _ _ (Right Q Y H)).
  - intros t x [Get _]. split; [|exact I]. intros Part Test Plain.
    split; [|discriminate]. apply A.cast_expression_result.
    exact (observed_result z path i a n _ _ _ _
      (Get (Forall_inv_tail Part) (proj2 (andb_prop _ _ Test)) Plain)).
  - intros x _. split; [intros _ _ _; split; [apply fault_result|discriminate]|exact I].
  - intros cap ps r body _. split; [intros _ _ _; split; [apply fault_result|discriminate]|exact I].
  - intros k. split; [intros _ _ _; split; [apply fault_result|discriminate]|exact I].
  - intros obj through c k [Get _]. split; [|exact Get].
    intros _ _ _. split; [apply fault_result|discriminate].
Qed.

Theorem expression_permissions : forall e, source_term f e -> examine sc ns e = true ->
  W.expression sc e = true -> actual e.
Proof. intro e. exact (proj1 (expression_induction e)). Qed.
End Evaluation.
