From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxLogic
  NativeCxxOperands NativeCxxParser NativeCxxTyping NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferVisible NativeUnrBufferLinks
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDirect
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms
  NativeUnrBufferAccessPlans NativeUnrBufferAccessPayloadBranch
  NativeUnrBufferAccessPayloadParent NativeUnrBufferAccessScopes NativeUnrBufferAccessSyntax
  NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferCountOrigin.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses NativeUnrBufferAccessRoles.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

#[local] Instance policy : reference_policy := SeparateMembers.

Section Binding.
Variable z : O.ghost * drawing.
Variable path : path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation known := (scoped_names z path i a check_scope).
Local Abbreviation safe := (protects i a n).
Local Abbreviation seen := (on_path path).
Local Abbreviation catch := (NativeUnrBufferDistance.catches i a n).

Lemma locally_free : forall ns env x, known ns env -> assoc x ns = None -> assoc x env = None.
Proof.
  intros * [_ [Names _]] Fresh. specialize (Names x). rewrite Fresh in Names. exact Names.
Qed.

(* The checking functions select their top-level input references before
   any other declaration in the branch can shadow the source names. *)
Lemma reference_condition : forall (P : place -> Prop) K ns env name source x t
    (k : links -> bool -> L.prog control) (ret : control -> command), known ns env -> catch K ->
  assoc "std::get_if" ns = None -> assoc name ns = None ->
  (exists p t, P p /\ assoc source env = Some (LRef t p)) ->
  (forall p, P p -> visible i p) ->
  selector_source source -> resolved kernel_names check_scope (TyName name []) = Some t ->
  W.named check_scope x = false ->
  (forall p b, let ls := selector_binding env x b in
    P p -> known (tested_names (selected_test name source x) ns) ls ->
    pointer_local seen p ls x -> forall bit,
    safe (Automatic b::K) (k ls bit (fun u => Leave (ret u)))) ->
  safe K (Text.test kernel_names kernel_global kernel_layout kernel_tables marks check_scope env
    (selected_test name source x) k ret).
Proof.
  intros * Scope Catch Fun Tag (p & u & Part & At) Visible Source Resolved Ordinary Next.
  assert (Names : selector_names env source name p).
  { split; [exact (locally_free _ _ _ Scope Fun)|].
    split; [exact (locally_free _ _ _ Scope Tag)|]. now exists u. }
  apply (selected_condition z path i a n K env p name source x t k ret
    (proj1 Scope) Catch Names (Visible p Part) Source Resolved Ordinary).
  intros b ls Right Known Local bit. apply (Next p b Part); [|exact Local].
  exact (fresh_object z path i a check_scope ns env x RPtr (at_cell b) Scope Known Right).
Qed.

Theorem input_condition : forall K ns env name source x t
    (k : links -> bool -> L.prog control) (ret : control -> command), known ns env -> catch K ->
  assoc "std::get_if" ns = None -> assoc name ns = None -> input_reference i env source ->
  selector_source source -> resolved kernel_names check_scope (TyName name []) = Some t ->
  W.named check_scope x = false ->
  (forall p b, let ls := selector_binding env x b in
    argument_slot i p -> known (tested_names (selected_test name source x) ns) ls ->
    pointer_local seen p ls x -> forall bit,
    safe (Automatic b::K) (k ls bit (fun u => Leave (ret u)))) ->
  safe K (Text.test kernel_names kernel_global kernel_layout kernel_tables marks check_scope env
    (selected_test name source x) k ret).
Proof.
  intros * Scope Catch Fun Tag Parent.
  refine (reference_condition (argument_slot i) _ _ _ _ _ _ _ _ _ Scope Catch Fun Tag Parent _).
  intros p [Borrowed|[New _]]; [now right|now left].
Qed.
End Binding.
