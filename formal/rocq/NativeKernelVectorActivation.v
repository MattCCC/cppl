From Stdlib Require Import String List ZArith Bool Arith Lia Sorting.Permutation.
From CppL Require Import NativeExecution NativeCxxSyntax NativeCxxValue NativeCxxInteger NativeCxxPlatform
  NativeCxxMachine NativeCxxLogic NativeCxxOperands NativeCxxOrder NativeCxxPermutations NativeCxxArgumentOrder NativeCxxOperandSelection
  NativeCxxBindingOrders NativeCxxParameterCell NativeCxxParameterOrder NativeCxxSemantics NativeCxxReadOrder
  NativeKernelProgram NativeKernelInterface NativeKernelLogic NativeKernelGuardParameters NativeKernelReferenceOrder NativeKernelReferencePlan NativeKernelFunctionBindings
  NativeCxxDepth NativeCxxProgramDepth NativeKernelDepth NativeKernelRecursiveBindings NativeKernelReferenceCensus NativeKernelBindingContinuations NativeKernelReferenceSegments NativeCxxParser NativeKernelReferenceEvaluation NativeKernelReferenceInstall NativeKernelInterleavedReferences NativeCxxEquations NativeCxxSimpleCalls NativeKernelImmediateCall NativeKernelImmediateExpression NativeKernelNamedOperands NativeKernelCallSites NativeKernelNamedSites NativeKernelMemberOperands.
From CppL Require Import NativeKernelParameterTasks NativeKernelSerialTasks NativeKernelTaskEvaluation NativeKernelMemberSites.
From CppL Require Import NativeKernelReferenceTasks.
From CppL Require Import NativeKernelTaskSlots NativeKernelTaskSchedule NativeKernelTaskRoutes NativeKernelTaskCardinality NativeKernelStagedCall.
From CppL Require Import NativeKernelFieldScheduleCounts NativeKernelTaskDispatch NativeKernelTaskReplay NativeKernelTaskRealization NativeKernelOrderBallots NativeKernelScriptedOrder.
From CppL Require Import NativeKernelTaskVector.
From CppL Require Import NativeKernelReferenceVector NativeKernelDirectDepths.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope exec_scope.
Local Open Scope nat_scope.
Local Open Scope list_scope.


Local Opaque resolved.

Section Activation.
Variables (N : names) (sc : scope).

Fixpoint ref_environment (ps : list param) (vs : list rv) (env : environment) : option environment :=
  match ps,vs with
  | [],[] => Some env
  | p::rest,RLoc q::values =>
    match resolved N sc (par_type p) with
    | Some ty => ref_environment rest values ((par_name p,BRef ty q)::env)
    | None => None
    end
  | _,_ => None
  end.

Theorem activation_exact : forall ps vs env k,
  install_checked N sc ps vs env k =
  match ref_environment ps vs env with Some active => k active | None => undefined end.
Proof.
  induction ps as [|p ps IH];intros [|v vs] env k;try reflexivity.
  cbn [install_checked]. unfold install_ref.
  destruct (resolved N sc (par_type p)) as [ty|] eqn:Ty;destruct v;cbn [ref_environment];
    try rewrite Ty;try reflexivity;apply IH.
Qed.

Theorem activation_iff : forall ps vs env,
  (exists active, ref_environment ps vs env = Some active) <->
  Forall2 (binding_value N sc) ps vs.
Proof.
  intros ps vs env. split.
  - revert vs env. induction ps as [|p ps IH];intros vs env [active Run].
    + destruct vs;[constructor|discriminate].
    + destruct vs as [|v vs];[discriminate|].
      destruct v as [v|q|q];[discriminate| |discriminate].
      cbn [ref_environment] in Run.
      destruct (resolved N sc (par_type p)) as [ty|] eqn:Ty;[|discriminate].
      constructor.
      * exists ty,q. exact (conj Ty eq_refl).
      * exact (IH vs ((par_name p,BRef ty q)::env) (ex_intro _ active Run)).
  - intros Both. revert env.
    induction Both as [|p v ps vs First _ IH];intros env.
    + exists env. reflexivity.
    + destruct First as (ty & q & Ty & ->).
      cbn [ref_environment]. rewrite Ty. exact (IH _).
Qed.

Theorem activation_names : forall ps vs env active,
  ref_environment ps vs env = Some active ->
  map fst active = rev (map par_name ps) ++ map fst env.
Proof.
  induction ps as [|p ps IH];intros vs env active Run.
  - destruct vs;[injection Run as <-;reflexivity|discriminate].
  - destruct vs as [|v vs];[discriminate|]. destruct v;[discriminate| |discriminate].
    cbn [ref_environment] in Run.
    destruct (resolved N sc (par_type p)) as [ty|];[|discriminate].
    rewrite (IH _ _ _ Run). cbn [map rev]. now rewrite <- app_assoc.
Qed.

Theorem activation_depths : forall E ps vs env active, valid_environment E env ->
  ref_environment ps vs env = Some active -> valid_environment E active.
Proof.
  intros E ps. induction ps as [|p ps IH];intros vs env active Good Run.
  - destruct vs;[injection Run as <-;assumption|discriminate].
  - destruct vs as [|v vs];[discriminate|]. destruct v;[discriminate| |discriminate].
    cbn [ref_environment] in Run. destruct (resolved N sc (par_type p)) as [ty|];[|discriminate].
    eapply IH;[|exact Run]. now apply valid_reference.
Qed.

Theorem activation_extension : forall ps vs env active,
  ref_environment ps vs env = Some active ->
  exists locals, active = locals ++ env /\ length locals = length ps /\
    Forall (fun pair => exists ty q, snd pair = BRef ty q) locals.
Proof.
  induction ps as [|p ps IH];intros vs env active Run.
  - destruct vs;[|discriminate]. injection Run as <-.
    exists []. split;[reflexivity|split;[reflexivity|constructor]].
  - destruct vs as [|v vs];[discriminate|]. destruct v as [w|q|q];[discriminate| |discriminate].
    cbn [ref_environment] in Run.
    destruct (resolved N sc (par_type p)) as [ty|];[|discriminate].
    destruct (IH _ _ _ Run) as (locals & Eq & Size & Refs).
    exists (locals ++ [(par_name p,BRef ty q)]). split.
    + rewrite <- app_assoc. exact Eq.
    + split.
      * rewrite length_app,Size. cbn. lia.
      * apply Forall_app. split;[assumption|]. constructor;[now exists ty,q|constructor].
Qed.
End Activation.
