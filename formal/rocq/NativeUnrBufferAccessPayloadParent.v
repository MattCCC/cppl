(* Retain the identity of the input reference through actual parameter
   binding, before entering the checking body. *)
From Stdlib Require Import List Bool Arith ZArith String Lia.
From CppL Require Import NativeExecution NativeCxxValue NativeCxxMachine NativeCxxSyntax NativeCxxParser
  NativeCxxTyping NativeCxxSemantics NativeKernelProgram NativeKernelSourceDispatch NativeUnrTarget
  NativeUnrMachine NativeUnrHost NativeUnrMarks NativeUnrPlatforms NativeUnrEveryPlatform NativeUnrScope
  NativeUnrBufferJoin NativeUnrBufferEndpoint NativeUnrBufferDefinitions NativeUnrBufferActive
  NativeUnrBufferBindings NativeUnrBufferReview NativeUnrBufferPermissions NativeUnrBufferDistance NativeUnrBufferAccessBinding
  NativeUnrBufferAccessPlans NativeUnrBufferCountOrigin NativeUnrBufferOperandOrigin NativeUnrBufferAccessPayloadOrigin.
From CppL Require NativeUnrBufferAccessRoles NativeUnrBufferWholeUses NativeUnrRun.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.
Module W := NativeUnrBufferWholeUses.
Local Abbreviation marks := NativeUnrRun.kernel_marks.

Definition input_reference i env x :=
  exists p t, argument_slot i p /\ assoc x env = Some (LRef t p).

Definition ordinary_formal ps d x :=
  exists p, nth_error ps d = Some p /\ par_name p = x /\ is_reference (par_type p) = true /\
    ~ In x (map par_name (skipn (S d) ps)).

Section Identity.
Context {refs : reference_policy}.
Variable i : invocation.
Variable a : nat.

Lemma bound_position : forall (P : place -> Prop) slots ps args env d x,
  ordinary_formal ps d x -> nth_error slots d = Some W.Ordinary ->
  ordinary_bindings i a slots ps args env ->
  (exists r, nth_error args d = Some r /\ (exists q, r = RLoc q /\ P q)) ->
  exists q t, P q /\ assoc x env = Some (LRef t q).
Proof.
  intros * (p & At & <- & Ref & Fresh) Mode Bind (r & Arg & q & -> & Part).
  destruct (Bind d p _ At Arg Mode) as (l & mid & Right & Later).
  rewrite (NativeUnrBufferAccessRoles.untouched _ _ _ _ Later Fresh).
  cbn [assoc]. rewrite String.eqb_refl. destruct l as [t b|t b| | |]; try contradiction.
  - rewrite (proj1 Right) in Ref. discriminate.
  - destruct Right as [_ [_ [_ Eq]]]. subst b. now exists q,t.
Qed.

Lemma bound_reference : forall slots ps args env d x,
  ordinary_formal ps d x -> nth_error slots d = Some W.Ordinary ->
  ordinary_bindings i a slots ps args env ->
  (exists r, nth_error args d = Some r /\ passed_slot i r) -> input_reference i env x.
Proof. exact (bound_position (argument_slot i)). Qed.

Lemma proof_formal : forall f, kernel_function 321 = Some f ->
  ordinary_formal (fn_params f) 4 "proof".
Proof.
  intros f Found.
  replace (fn_params f) with
    (match kernel_function 321 with Some g => fn_params g | None => [] end) by now rewrite Found.
  vm_compute. eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. intros [H|[H|[]]]; discriminate H.
Qed.
Lemma goal_formal : forall f, kernel_function 320 = Some f ->
  ordinary_formal (fn_params f) 2 "proposition".
Proof.
  intros f Found.
  replace (fn_params f) with
    (match kernel_function 320 with Some g => fn_params g | None => [] end) by now rewrite Found.
  vm_compute. eexists. split; [reflexivity|].
  split; [reflexivity|]. split; [reflexivity|]. intros [H|[H|[]]]; discriminate H.
Qed.

Variable z : O.ghost * drawing.
Context {track : route}.
#[local] Instance this_prefix : prefix_kind := FirstPrefix z.
Variable n : nat.

Theorem proof_parent : forall code slots args k K s G sigma f env,
  W.plan 321 = Some (code,slots) -> List.length args = List.length slots ->
  NativeUnrBufferDistance.pending i a n G sigma
    (Running (Invoke (variant (mk_limit marks) 321 code) args k) K s) ->
  kernel_function 321 = Some f -> ordinary_bindings i a slots (fn_params f) args env ->
  input_reference i env "proof".
Proof.
  intros * Plan Len (Check & Ow & _ & _ & Run & _) Found Bind.
  injection Plan as <- <-.
  refine (bound_reference _ _ _ _ _ _ (proof_formal _ Found) _ Bind _); [reflexivity|].
  destruct (nth_error args 4) as [r|] eqn:At.
  - exists r. split; [reflexivity|].
    exact (proof_intact _ _ _ _ Check Ow Run _ _ _ _ _ eq_refl eq_refl Len r At).
  - apply nth_error_None in At. rewrite Len in At. cbn [List.length] in At. lia.
Qed.

Theorem proposition_parent : forall code slots args f env,
  W.plan 320 = Some (code,slots) -> kernel_function 320 = Some f ->
  ordinary_bindings i a slots (fn_params f) args env ->
  (exists r, nth_error args 2 = Some r /\ passed_slot i r) ->
  input_reference i env "proposition".
Proof.
  intros * Plan Found Bind Arg. injection Plan as <- <-.
  refine (bound_reference _ _ _ _ _ _ (goal_formal _ Found) _ Bind Arg). reflexivity.
Qed.
End Identity.
