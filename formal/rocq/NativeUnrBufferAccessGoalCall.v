(* Keep the original goal generation for every evaluation order of the
   actual operands of validate_proposition. The name of the goal varies
   between equality transport and existential introduction. *)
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
  NativeUnrBufferLexical NativeUnrBufferOperandOrigin NativeUnrBufferCountOrigin NativeUnrBufferAccessRoles NativeUnrBufferAccessScopes
  NativeUnrBufferAccessPayloadFresh NativeUnrBufferAccessValidation NativeUnrBufferAccessSelfReturn
  NativeUnrBufferAccessSyntax NativeUnrBufferAccessReceive.
From CppL Require NativeUnrLibrary NativeUnrSource NativeUnrRun NativeUnrBufferWholeUses NativeUnrBufferAccessArithmetic
  NativeUnrBufferAccessSpecial NativeUnrBufferAccessPayloadGuards NativeUnrBufferSelector NativeUnrArgumentPositions.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module L := NativeUnrLibrary.
Module Text := NativeUnrSource.
Module W := NativeUnrBufferWholeUses.
Module Trace := NativeUnrBufferOperandOrigin.
Module Args := NativeUnrArgumentPositions.
#[local] Instance policy : reference_policy := SeparateMembers.

Definition next_depth := EBin BAdd (EId "depth" []) (EInt 1 SufNone).
Definition generated_args x := [EId "context" []; EId "locals" []; EId x [];
  EId "limits" []; next_depth].
Definition generated_name (deep:bool) := if deep then "existential" else "equality".

Section GoalCall.
Variable z : O.ghost * drawing.
Variable path : Trace.path_edge.
#[local] Instance this_prefix : prefix_kind := FirstOn (Via path) z.
Variable i : invocation.
Variable a n : nat.
Local Abbreviation at_heap := (on_heap i a n).
Local Abbreviation writes := (write_place i a).
Local Abbreviation reads := (NativeUnrBufferPermissions.read_place i a).
Local Abbreviation ready := (scoped_names z path i a check_scope).
Local Abbreviation result := NativeUnrBufferSelector.AtSelection.source_kind.
Local Abbreviation gives := (kind_result i a result).
Local Abbreviation runs := (evaluated check_scope).
Local Abbreviation caught := (NativeUnrBufferDistance.catches i a n).

Definition placed b d r :=
  match d with
  | 0 | 3 => exists p, r = RLoc p /\ writes p
  | 2 => r = RLoc (at_cell b)
  | 4 => exists k u, r = RVal (VInt k u)
  | _ => True
  end.

Lemma with_authority : forall M K ns env x h, ready ns env ->
  has_authority ns x = true ->
  (forall p, writes p -> at_heap M K (h (RLoc p))) ->
  at_heap M K (runs env (EId x []) h).
Proof.
  intros * Env Auth Next.
  destruct (assigned z path i a ns env x (proj1 (proj2 Env)) Auth)
    as (p & [t [Bound|Bound]] & Right);
    unfold evaluated; cbn [Text.eval]; unfold Text.variable_named; rewrite Bound;
    destruct (String.eqb x "std::is_same_v"); first [exact (Next p Right)|apply heap_fault].
Qed.

Lemma add_one : forall M K x h, (forall k u, at_heap M K (h (RVal (VInt k u)))) ->
  at_heap M K (L.binary BAdd x (VInt (KI 32) 1) (fun v => h (RVal v))).
Proof.
  intros * Next. cbn [L.binary]. destruct x; try apply heap_fault.
  unfold L.integer. destruct (NativeCxxInteger.arith _ _ _ _ _) as [[w u]|];
    [apply Next|apply heap_fault].
Qed.

Lemma depth_operand : forall M K env h, locals z i a check_scope env ->
  (forall k u, at_heap M K (h (RVal (VInt k u)))) ->
  at_heap M K (runs env next_depth h).
Proof.
  intros * [_ Rights] Next. unfold evaluated, next_depth.
  cbn [Text.eval]. unfold L.sequel, Text.variable_named.
  destruct (assoc "depth" env) as [[t p|t p| | |]|] eqn:Bound; try apply heap_fault.
  all: pose proof (Rights _ _ Bound) as Local; cbn [local_right] in Local;
    assert (Plain : W.named check_scope "depth" = false) by (vm_compute; reflexivity);
    rewrite Plain in Local.
  - eapply heap_load; [exact (writable_read _ _ _ Local)|intros v _ _; exact (add_one M K v h Next)].
  - eapply heap_load; [exact Local|intros v _ _; exact (add_one M K v h Next)].
Qed.

Lemma generated_operand : forall M K ns env deep b t d e,
  ready ns env -> assoc (generated_name deep) env = Some (LObj t (at_cell b)) ->
  has_authority ns "context" = true -> has_authority ns "limits" = true ->
  nth_error (generated_args (generated_name deep)) d = Some e ->
  W.expression check_scope e = true ->
  forall h, (forall v, placed b d v -> at_heap M K (h v)) ->
    at_heap M K (runs env e h).
Proof.
  intros * Env Local Context Limits At Good h Next.
  destruct d as [|[|[|[|[|d]]]]]; [| | | | |destruct d; discriminate At]; injection At as <-.
  - eapply with_authority; [exact Env|exact Context|].
    intros p Right. exact (Next _ (ex_intro _ p (conj eq_refl Right))).
  - vm_compute in Good. discriminate Good.
  - unfold evaluated. cbn [Text.eval]. unfold Text.variable_named. rewrite Local.
    destruct deep; apply Next; reflexivity.
  - eapply with_authority; [exact Env|exact Limits|].
    intros p Right. exact (Next _ (ex_intro _ p (conj eq_refl Right))).
  - eapply depth_operand; [exact (proj1 Env)|].
    intros k u. exact (Next _ (ex_intro _ k (ex_intro _ u eq_refl))).
Qed.

Lemma delivered_slot : forall env es slots R d v mode,
  nth_error slots d = Some mode ->
  W.delivered check_scope env es slots R d v -> W.result R env d mode v.
Proof.
  intros * Slot (e & use & _ & Actual & _ & Value).
  rewrite Slot in Actual. now injection Actual as <-.
Qed.

Theorem generated_call : forall M K ns env deep b t k,
  fresh_body z path i a n -> ready ns env ->
  assoc (generated_name deep) env = Some (LObj t (at_cell b)) ->
  generated_at i a path b M ->
  has_authority ns "context" = true -> has_authority ns "limits" = true ->
  caught K -> (forall r, gives r -> protects i a n K (k r)) ->
  at_heap M K (runs env (validator (generated_args (generated_name deep))) k).
Proof.
  intros * Fresh Env Local Goal Context Limits Catch Next.
  assert (Uses : W.expression check_scope (validator (generated_args (generated_name deep))) = true)
    by (destruct deep; vm_compute; reflexivity).
  apply (W.numbered_call (at_heap M K) (placed b) check_scope env (heap_fault _ _ _ _ _ Control)
    320 (generated_args (generated_name deep)) k
    (fun slots => W.delivered check_scope env (generated_args (generated_name deep)) slots (placed b))
    (proj1 (proj1 Env)) Uses eq_refl).
  - exact (NativeUnrBufferAccessPayloadGuards.heap_choose i a n M K).
  - intros h Each s Mem. apply NativeUnrBufferAccessSpecial.same_arrange. intros v. exact (Each v s Mem).
  - intros d e At Good;
      exact (generated_operand M K ns env deep b t d e Env Local Context Limits At Good).
  - intros code slots d slot r Plan Aligned At Match Source h Finish. injection Plan as <- <-.
    destruct d as [|[|[|[|[|d]]]]]; [| | | | |destruct d; discriminate At];
      try exact (Finish _ Source).
    destruct Source as (e & use & Pos & Mode & Seen & Value).
    injection Mode as <-. cbn [W.result placed] in Value. destruct Value as (ty & u & ->).
    change (at_heap M K (h (RVal (VInt (KU 32) (convert (KU 32) u))))).
    apply Finish. exists e,W.Ordinary. refine (conj Pos (conj eq_refl (conj Seen _))).
    now exists (KU 32),(convert (KU 32) u).
  - intros code slots rs Plan Size Values. injection Plan as <- <-.
    destruct rs as [|c [|l [|p [|m [|u [|r rs]]]]]]; try discriminate Size.
    destruct Values as (C & L & P & Lim & U & _).
    apply delivered_slot with (mode:=W.Ordinary) in C,P,Lim,U; [|reflexivity..].
    apply delivered_slot with (mode:=W.Reference "locals" C_Type) in L; [|reflexivity].
    cbn [W.result placed] in C,L,P,Lim,U.
    destruct C as (ctx & -> & C). destruct L as (loc & At & ->). subst p.
    destruct Lim as (lim & -> & Lim). destruct U as (ty & depth & ->).
    assert (Named : W.named check_scope "locals" = true) by (vm_compute; reflexivity).
    exact (receive_generated z path i a n M K ctx loc b lim ty depth k Fresh C
      (local_handle z i a check_scope env "locals" loc (proj1 Env) Named At) Goal Lim Catch Next).
Qed.

End GoalCall.
