From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelReferenceActivation NativeKernelTransferCheck NativeKernelReferenceGather NativeKernelReferenceAdmission NativeKernelReferenceEntry
  NativeKernelNamedSites NativeKernelMemberOperands NativeKernelMemberSites NativeKernelExpressionAdmission NativeKernelFixedAdmission.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.

Definition preflight env i es s :=
  match kernel_function i with
  | Some f => entry_at_store env f es s
  | None => None
  end.

Local Opaque ordinary_expression local_expression kernel_function actual_body guard_exit.

Section Calls.
Variable i : positive.
Variable es : list expr.
Variable env : environment.
Hypothesis site_ok : In (i,es) field_sites.
Hypothesis named : forallb (path_name (object_name env)) es = true.

(* A single admission result covers every positive depth. The actual
   body and its nested calls may still depend on the platform. *)
Theorem field_entry : exists f body ty,
  kernel_function i = Some f /\ fn_body f = Some body /\
  kind_of kernel_names (scope_of f) (fn_return f) = Some ty /\
  forall E sc pick j s, local_expression E sc env pick i es (S j) s =
    match preflight env i es s with
    | None => Some Undefined
    | Some plan => guard_exit (fn_noexcept f) (actual_body E f body ty j plan) (S j) s
    end.
Proof.
  pose proof site_ok as Inside. unfold field_sites in Inside.
  assert (Test : field_site (i,es) = true).
  { clear site_ok. revert Inside. generalize direct_calls. intros sites Inside.
    apply filter_In in Inside. exact (proj2 Inside). }
  destruct (field_applicable _ _ _ Test named) as (f & body & ty & Ready).
  pose proof (Ready plain_platform (scope_of f) 0 (State [] 0)) as H.
  destruct H as [Def Body Ty _ Len _ _ _].
  exists f,body,ty. split; [assumption|]. split; [assumption|]. split; [assumption|].
  intros E sc pick j s. rewrite (field_permutation _ _ site_ok _ named).
  rewrite (enter_expression _ _ _ _ _ _ _ _ _ _ (Ready E sc (S j) s)).
  rewrite (proj1 (checked_paths _ _ _ _ named)) in Len.
  unfold preflight. now rewrite Def, (fixed_plan env f es Len named).
Qed.

Theorem field_decline : forall s, preflight env i es s = None ->
  forall E sc pick j, local_expression E sc env pick i es (S j) s = Some Undefined.
Proof.
  intros * Miss E sc pick j. destruct field_entry as (f & b & ty & _ & _ & _ & Entry).
  pose proof (Entry E sc pick j s) as H. rewrite Miss in H. exact H.
Qed.

Theorem decline_terminal : forall s, preflight env i es s = None ->
  forall E sc, ends (ordinary_expression E sc env i es) s Undefined.
Proof.
  intros * Miss E sc. exists 1. intros [|j] Le; [lia|].
  rewrite <- (field_permutation _ _ site_ok _ named E sc left_to_right).
  exact (field_decline s Miss E sc left_to_right j).
Qed.

Theorem field_enters : forall E sc j s,
  ordinary_expression E sc env i es (S j) s <> Some Undefined ->
  exists plan, preflight env i es s = Some plan /\ live_plan s plan.
Proof.
  intros * Safe. destruct (preflight env i es s) as [plan|] eqn:Test.
  - exists plan. split; [reflexivity|]. unfold preflight in Test.
    destruct (kernel_function i) as [f|]; [|discriminate].
    unfold entry_at_store, actual_plan in Test. apply admission_exact in Test as (rs & _ & _ & Live). exact Live.
  - exfalso. apply Safe. rewrite <- (field_permutation _ _ site_ok _ named E sc left_to_right).
    exact (field_decline s Test E sc left_to_right j).
Qed.

Theorem field_completion : forall E sc s o,
  ends (ordinary_expression E sc env i es) s o -> o <> Undefined ->
  exists plan, preflight env i es s = Some plan /\ live_plan s plan.
Proof.
  intros * [d End] Good. apply (field_enters E sc d s).
  rewrite (End (S d) ltac:(lia)). intros Eq. injection Eq as Eq. exact (Good Eq).
Qed.
End Calls.
