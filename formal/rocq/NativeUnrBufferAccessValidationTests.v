(* A freshly manufactured proposition reaches the next selector with
   the same heap after either read-only test. Neither test assumes the
   corresponding C++ value is well formed. *)
From Stdlib Require Import List String Bool Arith ZArith Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxLogic
  NativeCxxInteger NativeCxxOperands NativeCxxParser NativeCxxTyping NativeCxxSemantics NativeKernelProgram NativeKernelEncoding
  NativeKernelSourceDispatch NativeUnrTarget NativeUnrMachine NativeUnrHost NativeUnrMarks
  NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferReview NativeUnrBufferStack
  NativeUnrBufferDefinitions NativeUnrBufferActive NativeUnrBufferVisible NativeUnrBufferLinks
  NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferDirect
  NativeUnrBufferAccessSteps NativeUnrBufferAccessControl NativeUnrBufferAccessPrograms
  NativeUnrBufferAccessRoute NativeUnrBufferAccessPlans NativeUnrBufferAccessPayloadSnapshot
  NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferCountOrigin.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses NativeUnrBufferAccessArithmetic
  NativeUnrBufferAccessSpecial.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.

Definition depth_guard := EBin BGt (EId "depth" []) (EMember (EId "limits" []) "max_term_depth").
Definition false_guard := ECall (EId "std::holds_alternative" [TyName "Falsity" []])
  [EMember (EId "proposition" []) "node"].

Lemma depth_program : forall env k, evaluated check_scope env depth_guard k =
  evaluated check_scope env (EId "depth" []) (fun r => L.read r (fun x =>
    evaluated check_scope env (EMember (EId "limits" []) "max_term_depth")
      (fun q => L.read q (fun y => L.binary BGt x y (fun v => k (RVal v)))))).
Proof. reflexivity. Qed.

Lemma false_program : forall env p t k,
  assoc "std::holds_alternative" env = None -> assoc "Falsity" env = None ->
  assoc "proposition" env = Some (LRef t p) ->
  evaluated check_scope env false_guard k =
  L.holds (RClass C_Falsity) (RLoc (NativeCxxValue.member p F_node))
    (fun b => k (RVal (VBool b))).
Proof.
  intros * Fun Name Bound. unfold evaluated,false_guard. cbn [Text.eval]. rewrite Fun.
  change (Text.type_arguments kernel_names check_scope env [TyName "Falsity" []]
    (fun us => L.operands false
      (Text.roles_in (Text.drops_self env)
        (Text.rests kernel_names kernel_global kernel_layout kernel_tables check_scope env)
        (evaluated check_scope env)
        [EMember (EId "proposition" []) "node"])
      (Text.library_function kernel_layout "std::holds_alternative" us)) k =
    L.holds (RClass C_Falsity) (RLoc (NativeCxxValue.member p F_node))
      (fun b => k (RVal (VBool b)))).
  cbn [Text.type_arguments]. rewrite Name.
  unfold evaluated,L.operands.
  cbn [Text.roles_in Text.drops_self L.in_turn L.act Text.operand_of Text.eval].
  unfold L.sequel,Text.variable_named. rewrite Bound. reflexivity.
Qed.

Section Tests.
Context {refs : reference_policy} {focus : prefix_kind}.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation reads := (read_place i a).
Local Abbreviation at_heap := (on_heap i a n).
Local Abbreviation check := (Text.truth (casts kernel_tables)).

Lemma greater_truth : forall M K x y k, (forall bit, at_heap M K (k bit)) ->
  at_heap M K (L.binary BGt x y (fun v => check (RVal v) k)).
Proof.
  intros * Next. cbn [L.binary].
  destruct x; try apply heap_fault; destruct y; try apply heap_fault.
  - unfold L.integer. destruct (NativeCxxInteger.arith _ _ _ _ _) as [[w v]|];
      [apply heap_truthy; exact Next|apply heap_fault].
  - destruct (Pos.eqb _ _); [apply Next|apply heap_fault].
Qed.

Variable z : O.ghost * drawing.

Theorem depth_heap : forall M K env k, locals z i a check_scope env ->
  (forall bit, at_heap M K (k bit)) ->
  at_heap M K (evaluated check_scope env depth_guard (fun r => check r k)).
Proof.
  intros * [_ Rights] Next. rewrite depth_program.
  assert (Field : forall x, at_heap M K
    (evaluated check_scope env (EMember (EId "limits" []) "max_term_depth")
      (fun q => L.read q (fun y => L.binary BGt x y (fun v => check (RVal v) k))))).
  { intro x. unfold evaluated. cbn [Text.eval]. unfold L.sequel,Text.variable_named.
    destruct (assoc "limits" env) as [[t p|t p| | |]|] eqn:Bound; try apply heap_fault.
    all: assert (Read : reads p) by
      (pose proof (Rights _ _ Bound) as Local; first [exact Local|exact (writable_read _ _ _ Local)]).
    all: eapply heap_load; [exact (part_read i a p 0 (PField F_max_term_depth) (proj1 Read))|].
    all: intros y _ _; apply greater_truth; exact Next. }
  unfold evaluated. cbn [Text.eval]. unfold Text.variable_named.
  destruct (assoc "depth" env) as [[t p|t p| | |]|] eqn:Bound; try apply heap_fault.
  all: assert (Read : reads p) by
    (pose proof (Rights _ _ Bound) as Local; first [exact Local|exact (writable_read _ _ _ Local)]).
  all: eapply heap_load; [exact Read|intros; apply Field].
Qed.

Theorem falsity_heap : forall M K env p t k,
  assoc "std::holds_alternative" env = None -> assoc "Falsity" env = None ->
  assoc "proposition" env = Some (LRef t p) -> visible i p ->
  (forall bit, at_heap M K (k bit)) ->
  at_heap M K (evaluated check_scope env false_guard (fun r => check r k)).
Proof.
  intros * Fun Name Bound Read Next. rewrite (false_program _ _ _ _ Fun Name Bound).
  eapply heap_load; [exact (part_read i a p 0 (PField F_node) Read)|].
  intros v _ _. destruct v; first [apply heap_fault|apply Next].
Qed.
End Tests.
