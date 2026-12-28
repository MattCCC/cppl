(* Returning from either selected definition in Builder::variable.  The
   primitive pointer must be released before the remaining local objects.
   A failed error copy releases both automatic slots on the same throw. *)
From Stdlib Require Import List String Bool ZArith Arith Lia.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxParser NativeCxxSemantics
  NativeCxxValue NativeCxxPlatform NativeCxxMachine NativeKernelProgram NativeKernelObjects
  NativeKernelEncoding NativeKernelInterface NativeKernelLinearState NativeKernelOrderedTable
  NativeUnrTarget NativeUnrMachine NativeUnrLibrary NativeUnrHost NativeUnrAdaptive NativeUnrEveryPlatform
  NativeUnrKernelMembers NativeUnrPlatforms NativeUnrBufferMachine NativeUnrTableStored
  NativeUnrTableLogic NativeUnrTableSearch NativeUnrTableCompared NativeUnrTableArguments NativeUnrTableRegistrationInput
  NativeUnrTableRegistrationBound NativeUnrTableRegistrationClient NativeUnrTableRegistrationConstrain
  NativeUnrTableClientPath NativeUnrTablePathStep NativeUnrTablePathRecurse NativeUnrTablePathFind
  NativeUnrTablePathMove NativeUnrTablePathBorrow NativeUnrTablePathConversion.
From CppL Require NativeCxxLogic NativeCxxHeapLogic NativeUnrRun NativeUnrSource NativeUnrMarks NativeCxxInteger.
Import ListNotations BodySteps.
Local Open Scope string_scope.
Local Open Scope list_scope.
Local Open Scope nat_scope.

Definition definition_resume nested a ty q finish n f c b sf d :=
  let arg := ArgumentsAt ty q finish in
  let cont := after_selected a arg n f final_index c in
  define_after nested a (at_cell c) (at_cell f) (at_cell (S n)) (RClass 9%positive) ty q
    (at_cell b) (at_cell sf) variable_kind None definition_test definition_error SSkip
    (fun env => run_statement variable_kind None env SSkip cont)
    (fun v => Leave (Leave (index_exit finish n v))) d.

Definition return_index finish n v := Leave (Leave (index_exit finish n (CReturn v))).

Lemma defined_success : forall E nested a ty q finish n f c b sf d ptr H clock K ix,
  let k := definition_resume nested a ty q finish n f c b sf d in
  fetch H (at_cell c) = Some (V_index ix) ->
  passage E [] (Running (k (accepted VUnit)) (Automatic d :: K) (State ((d,ptr) :: H) clock))
    (Running (return_index finish n (as_index ix)) K (State H (S clock))).
Proof.
  intros * Read. unfold k, definition_resume, define_after.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  assert (Plain : NativeUnrMarks.given_here marks division_scope "index" = false)
    by (subst; vm_compute; reflexivity).
  destruct nested; expose_source; apply pass_begin; expose_source.
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  all: expose_source; apply pass_leave; expose_source; apply pass_leave.
  all: unfold after_selected, run_statement; try rewrite <- Marks.
  all: expose_source; rewrite Plain; subst marks.
  all: expose_source; eapply pass_load; [exact Read|reflexivity|reflexivity|apply resting].
Qed.

Definition definition_refused E clock err : ending rv :=
  match refusal E err (S clock) with
  | Some e => Thrown e
  | None => Normal (RVal (VExp (RInt (KU 32)) (RClass C_CoreError) false err))
  end.

Lemma defined_failure : forall E nested a ty q finish n f c b sf d ptr H clock K err,
  let k := definition_resume nested a ty q finish n f c b sf d in
  core_error err ->
  passage E (copy_request err (S clock))
    (Running (k (rejected err)) (Automatic d :: K) (State ((d,ptr) :: H) clock))
    (ends (return_index finish n) K (State H (after err (S clock))) (definition_refused E clock err)).
Proof.
  intros * (tag & detail & Bounds & ->).
  set (err := VObj C_CoreError [(F_kind,VEnum E_CoreErrorKind tag); (F_detail,VStr detail)]).
  unfold k, definition_resume, define_after, run_statement.
  remember NativeUnrRun.kernel_marks as marks eqn:Marks.
  destruct nested; expose_source; apply pass_begin; expose_source.
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|].
  all: assert (Plain : NativeUnrMarks.declared_class marks division_scope "defined" = None)
    by (subst; vm_compute; reflexivity).
  all: assert (Outside : NativeUnrMarks.table_here marks division_scope (EId "defined" []) = false)
    by (subst; vm_compute; reflexivity).
  all: expose_source.
  all: lazymatch goal with |- context [NativeUnrSource.object_class ?m ?sc ?env ?e] =>
    change (NativeUnrSource.object_class m sc env e)
      with (NativeUnrMarks.declared_class m sc "defined")
  end.
  all: rewrite Plain; expose_source; rewrite Outside; subst marks.
  all: eapply pass_load; [exact (NativeCxxLogic.fetch_here _ _ _ [] _)|reflexivity|reflexivity|expose_source].
  all: eapply pass_part; [exact (NativeCxxHeapLogic.lookup_cons_eq _ _ _)|reflexivity|expose_source].
  all: eapply pass_load with (v:=err);
    [unfold fetch; cbn [tick born memory next root extend at_cell];
      rewrite NativeCxxHeapLogic.lookup_cons_eq; reflexivity|reflexivity|reflexivity|].
  all: unfold copy_request, after, definition_refused, refusal; destruct detail; expose_source; cbn [err owns_storage orb].
  1,3: apply pass_leave; apply pass_leave; apply resting.
  all: apply pass_acquire; cbn [born memory next].
  all: lazymatch goal with |- (match serve ?platform ?stamp 0 ?needs with _ => _ end) =>
      destruct (serve platform stamp 0 needs)
    end.
  1,3: apply pass_drop; apply pass_drop; apply resting.
  all: expose_source; apply pass_leave; apply pass_leave; apply resting.
Qed.
