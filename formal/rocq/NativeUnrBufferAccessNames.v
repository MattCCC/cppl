(* The permission for an identifier comes from its actual binding,
   the implicit object, an enumerator, or the captured global value.
   A named, marked receiver is handled separately by AccessPlans. *)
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
  NativeUnrBufferAccessPlans NativeUnrBufferAccessOperands NativeUnrBufferElementLink NativeUnrBufferPremiseText.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeCxxLogic NativeUnrBufferWholeUses NativeUnrMarksSurvey NativeUnrBufferAccessArithmetic
  NativeUnrCalls NativeUnrArgumentPositions NativeCxxProgramTokens NativeKernelArithmeticReads.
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

Definition without_links m :=
  forallb (fun row => forallb plain_node (O.nodes (snd row))) (PM.elements m).
Lemma static_values : without_links kernel_constants = true /\
  without_links (nm_enumerators kernel_names) = true.
Proof. vm_compute. now split. Qed.

Section Handles.
Context {refs : reference_policy}.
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
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation good := (locals z i a).

Lemma constant_result : forall m sc x v, without_links m = true ->
  scoped_lookup (look m) sc x = Some v -> results v.
Proof.
  intros * Test. unfold scoped_lookup.
  apply (NativeCxxProgramTokens.first_some_forall _ _ _ results).
  intros key u Get. apply linkfree_permitted. intros l Here. apply plain_node_spec.
  pose proof (proj1 (forallb_forall _ _) Test _ (table_case _ _ _ _ Get)) as All.
  exact (proj1 (forallb_forall _ _) All _ Here).
Qed.

Lemma this_right : forall sc env p, good sc env -> Text.this_place env = Some p -> reads p.
Proof.
  intros * [_ Rights]. unfold Text.this_place.
  destruct (assoc "this" env) as [[|t q| | |]|] eqn:Bound; try discriminate.
  intro Eq. injection Eq as <-. specialize (Rights _ _ Bound). cbn [local_right] in Rights.
  destruct (W.named sc "this") eqn:M; [|exact Rights].
  destruct (W.direct_name sc (EId "this" []) M) as (x & Eq & _ & Names & _).
  injection Eq as <-. destruct Names as [Eq|[Eq|[Eq|[]]]]; discriminate.
Qed.

Lemma variable_result : forall sc env x, good sc env -> W.named sc x = false ->
  runs (Text.variable_named kernel_names kernel_global kernel_tables sc env x) gives.
Proof.
  intros * Env Ordinary. unfold Text.variable_named.
  destruct (assoc x env) as [[t p|t p| | |]|] eqn:Bound; try apply fault_result.
  - apply done_result. pose proof (proj2 Env _ _ Bound) as Local.
    cbn [local_right] in Local. rewrite Ordinary in Local. exact (writable_read i a _ Local).
  - apply done_result. pose proof (proj2 Env _ _ Bound) as Local.
    cbn [local_right] in Local. now rewrite Ordinary in Local.
  - destruct (existsb _ _).
    + destruct (Text.this_place env) as [p|] eqn:This; [|apply fault_result].
      destruct (intern _ _); [|apply fault_result].
      apply field_result. exact (this_right _ _ _ Env This).
    + destruct (enumerator _ _ _) as [v|] eqn:E.
      * apply done_result. exact (constant_result _ _ _ _ (proj2 static_values) E).
      * destruct (scoped_lookup _ _ _) as [v|] eqn:G; [|apply fault_result].
        apply done_result. exact (constant_result _ _ _ _ (proj1 static_values) G).
Qed.

Lemma identifier_result : forall sc env x ts, good sc env -> W.named sc x = false ->
  runs (evaluated sc env (EId x ts)) gives.
Proof.
  intros * Env Ordinary. unfold evaluated. cbn [Text.eval].
  destruct (String.eqb x "std::is_same_v"); [|now apply variable_result].
  destruct ts as [|t ts]; [apply fault_result|].
  destruct t; try apply fault_result.
  destruct l; [|apply fault_result].
  destruct ts as [|u [|b rest]]; try apply fault_result.
  destruct (assoc s env) as [[| | | |p]|] eqn:Bound; try apply fault_result.
  destruct (resolved kernel_names sc u); [|apply fault_result].
  eapply bind_result; [apply peek_result; exact (proj2 Env _ _ Bound)|].
  intros. apply done_result, O.every_leaf; [reflexivity|exact I].
Qed.

Lemma this_result : forall sc env, good sc env -> runs (evaluated sc env EThis) gives.
Proof.
  intros * Env. unfold evaluated. cbn [Text.eval].
  destruct (Text.this_place env) as [p|] eqn:This; [|apply fault_result].
  apply done_result, O.every_leaf; [reflexivity|exact (this_right _ _ _ Env This)].
Qed.

Lemma member_expression : forall sc env obj name, runs (evaluated sc env obj) gives ->
  runs (evaluated sc env (EMember obj name)) gives.
Proof.
  intros * Object. unfold evaluated. cbn [Text.eval]. eapply bind_result; [exact Object|].
  intros r R. destruct (intern _ _); [now apply field_result|apply fault_result].
Qed.

Lemma integer_expression : forall sc env x suf, runs (evaluated sc env (EInt x suf)) gives.
Proof.
  intros. unfold evaluated. cbn [Text.eval]. destruct (literal_value _ _) as [v|] eqn:Literal;
    [|apply fault_result].
  destruct (NativeKernelArithmeticReads.literal_integer _ _ _ Literal) as [k ->].
  apply done_result, O.every_leaf; [reflexivity|exact I].
Qed.

Lemma named_write : forall sc env e x slot p,
  named_slot e = Some (x,slot) -> binding_at env x p -> writes p ->
  runs (evaluated sc env e) (fun r => gives r /\ A.write_target i a r).
Proof.
  intros * Slot Bound Right. unfold evaluated. rewrite (eval_named_slot _ _ _ _ _ _ Slot Bound).
  assert (W : writes (NativeUnrBufferDirect.selected p slot)).
  { destruct slot as [f|]; [|exact Right]. eapply write_projection; [exact Right|].
    split; [reflexivity|now exists [PField f]]. }
  apply done_result. split; [exact (writable_read i a _ W)|].
  intros q Eq. injection Eq as <-. exact W.
Qed.
End Handles.
