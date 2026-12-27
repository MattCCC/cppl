(* Bind fact to the actual input row selected by the captured range. *)
From Stdlib Require Import List String Bool Arith ZArith.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxSemantics NativeCxxTyping NativeKernelProgram NativeKernelEncoding NativeKernelSourceDispatch
  NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope NativeUnrMarks
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferStack NativeUnrBufferReview NativeUnrBufferDirect
  NativeUnrBufferLinks NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDecl
  NativeUnrBufferPrograms NativeUnrBufferBindings NativeUnrBufferControl NativeUnrBufferDispatch
  NativeUnrBufferStatements NativeUnrBufferAccessPrograms NativeUnrBufferAccessBinding
  NativeUnrBufferAccessFlow NativeUnrBufferAccessDispatch NativeUnrBufferAccessOperands
  NativeUnrBufferAccessLibrary NativeUnrBufferAccessRange NativeUnrBufferAccessPlans
  NativeUnrBufferAccessSteps NativeUnrBufferOperandOrigin NativeUnrBufferCountOrigin NativeUnrBufferLexical
  NativeUnrBufferRecovery NativeUnrBufferAccessPayloadSites NativeUnrBufferAccessPayloadAssembly.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Local Abbreviation marks := NativeUnrRun.kernel_marks.
Local Abbreviation evaluate := (Text.eval kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation execute := (Text.exec_stmt kernel_names kernel_global kernel_layout kernel_tables marks).
Local Abbreviation regular := (@respects stack_only unobserved _).


Section Rows.
Context {refs : reference_policy}.
Variable z : O.ghost * drawing.
Variable path : path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation runs := (delivers i a n).
Local Abbreviation checked := (bound_result i a n).
Local Abbreviation input := (slot i a).

Lemma selected_rows : forall p, argument_slot i p ->
  runs (L.elements (RLoc (NativeCxxValue.member p F_facts))) (Forall input).
Proof.
  intros p Part. pose proof (slot_field i a p F_facts Part) as Field.
  assert (Rows : runs (L.load (NativeCxxValue.member p F_facts)) (fun v => facts_kind v = true)).
  { apply checked_load; [exact (proj1 Field)|]. intros * (Check & Ow & _ & _ & Run & _) Get.
    exact (slot_facts _ _ _ _ _ _ _ _ Check Ow Run Part Get). }
  cbn [L.elements]. eapply bind_result; [exact Rows|]. intros v Good.
  destruct v; try discriminate Good.
  intros K k Catch Return. apply protect_part. intro g. apply Return.
  apply Forall_forall. intros q InQ. apply in_map_iff in InQ as (j & <- & _).
  exact (slot_step i a _ g (PIdx j) Field).
Qed.

Definition fact_type := TyRef (TyConst (TyName "ArithmeticFact" [])).
Definition rows_term := EArrow (EId "arithmetic" []) "facts".

Lemma forward_rows : forall r body,
  Text.range_from marks check_scope rows_term r body = Text.range_over r body.
Proof. reflexivity. Qed.

Theorem selected_range : forall kind current env s k P proof,
  linear i z path -> locals z i a check_scope env -> argument_slot i proof ->
  pointer_local (on_path path) proof env "arithmetic" ->
  (forall ls, binds_names ["fact"] env ls -> regular (inner check_scope kind current ls s)) ->
  (forall p ls, input p -> range_binding i a fact_type ["fact"] p env ls ->
    checked (inner check_scope kind current ls s) (accepts P)) ->
  regular (k env) -> checked (k env) (accepts P) ->
  checked (execute check_scope kind current env (SForRange fact_type ["fact"] rows_term s) k) (accepts P).
Proof.
  intros * Whole Known Arg Local Scope Body TailScope Tail.
  cbn [Text.exec_stmt]. apply then_flow; [|exact TailScope|exact Tail].
  eapply open_bind.
  - exact (arrow_field z path i a n env proof "arithmetic" "facts" F_facts Whole Known Arg Local
      eq_refl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))).
  - intros r (p & -> & Part). rewrite forward_rows. cbn [Text.range_over].
    eapply open_bind; [exact (selected_rows _ Part)|]. intros ps Rows.
    apply each_at with (right:=input); [| |exact Rows].
    + intro b. apply declared_links. exact Scope.
    + intros b Row. apply ordinary_parameter; [reflexivity|exact (proj1 Row)| |].
      * intros l Obj. apply Scope. econstructor; [exact Obj|constructor].
      * intros l Right. apply (Body b _ Row). now exists l.
Qed.
End Rows.
